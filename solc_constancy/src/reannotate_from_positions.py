"""
Re-derives every T/m/c/s occurrence's annotated constancy result for a prior full_combined_trace.py
run, WITHOUT recompiling anything: reuses that run's own already-compiled <contract>/positions/
pos_NNN_disabled.json files (solc's output depends only on source + optimizer sequence, neither of
which changed -- only the Python-side matching/annotation logic in constancy/ did) and re-runs just
compare_constancy.annotate_constancy_between() for each occurrence. Orders of magnitude cheaper
than a real recompile sweep: no solc subprocess at all, pure Python over already-serialized JSON.

Mirrors full_constancy_trace.py's own occurrence pairing: occurrence at position P pairs the
sweep's own position (P-1)'s compile (baseline) with position P's own compile (probe) -- exactly
what dump_steps.enumerate_occurrences's seq_before/seq_after represent, confirmed identical by
full_combined_trace.py's own TestReuseCorrectness test.

Besides results.csv (one row per contract), writes <new_dir>/<contract>/occurrences.csv: one row per
occurrence with the seconds it took (loading both position files, comparing them and writing the
annotated file, if any), so every annotated file gets its own analysis time.

Usage:
    python3 reannotate_from_positions.py <prior_output_dir> --output-dir <new_dir> [-cpus N]
"""
import argparse
import csv
import json
import logging
import multiprocessing as mp
import os
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

from constancy import compare_constancy, dump_steps
from constancy.seed_extraction import iter_block_scopes
from execution.sol_compilation import DEFAULT_OPTIMIZER_SEQUENCE
from full_constancy_trace import _count_constancy_facts, _wrap_in_original_structure, RESULTS_CSV_FIELDS
from full_liveness_trace import _step_positions
from global_params.types import Yul_CFG_T

OCCURRENCES = dump_steps.enumerate_occurrences(DEFAULT_OPTIMIZER_SEQUENCE, dump_steps.PROPAGATION_STEPS_TO_TRACE)
POSITIONS = _step_positions(DEFAULT_OPTIMIZER_SEQUENCE)
POSITION_TO_SWEEP_INDEX = {p: i for i, p in enumerate(POSITIONS)}
OCCURRENCE_CSV_FIELDS = ["occurrence", "step", "annotated_file", "seconds"]


def _load_flat(positions_dir: str, raw_position: int) -> Tuple[Dict[str, Yul_CFG_T], Dict[str, List[str]]]:
    path = os.path.join(positions_dir, f"pos_{raw_position:03d}_disabled.json")
    with open(path) as f:
        wrapped = json.load(f)
    flat: Dict[str, Yul_CFG_T] = {}
    structure: Dict[str, List[str]] = {}
    for fname, objs in wrapped["contracts"].items():
        structure[fname] = list(objs.keys())
        for cname, cobj in objs.items():
            flat[cname] = cobj["yulCFGJson"]
    return flat, structure


def reannotate_one_contract(contract_dir: str, output_dir: str) -> Dict[str, Any]:
    start = time.perf_counter()
    positions_dir = os.path.join(contract_dir, "positions")
    results_dir = os.path.join(output_dir, "results")
    os.makedirs(results_dir, exist_ok=True)

    manifest_entry_count = 0
    occurrence_rows = []
    try:
        for occurrence in OCCURRENCES:
            position = occurrence["position"]
            index = POSITION_TO_SWEEP_INDEX[position]
            if index == 0:
                continue  # no preceding position to use as baseline (none of T/m/c/s occur here)
            occurrence_start = time.perf_counter()
            row = {"occurrence": occurrence["index"], "step": f"{occurrence['step']}{occurrence['step_index']}",
                   "annotated_file": ""}
            occurrence_rows.append(row)
            before, structure = _load_flat(positions_dir, POSITIONS[index - 1])
            after, _ = _load_flat(positions_dir, position)

            annotated, restructuring_warning_count = compare_constancy.annotate_constancy_between(before, after)
            fact_count = _count_constancy_facts(annotated)
            if fact_count == 0 and restructuring_warning_count == 0:
                row["seconds"] = time.perf_counter() - occurrence_start
                continue

            manifest_entry_count += 1
            annotated_file = f"occ_{occurrence['index']:03d}_{occurrence['step']}{occurrence['step_index']}_annotated.json"
            with open(os.path.join(results_dir, annotated_file), "w") as f:
                json.dump(_wrap_in_original_structure(annotated, structure), f)
            row.update(annotated_file=annotated_file, seconds=time.perf_counter() - occurrence_start)

        with open(os.path.join(output_dir, "occurrences.csv"), "w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=OCCURRENCE_CSV_FIELDS)
            writer.writeheader()
            writer.writerows(occurrence_rows)

        return {
            "input_file": contract_dir, "output_dir": output_dir, "occurrence_count": len(OCCURRENCES),
            "manifest_entry_count": manifest_entry_count, "compile_seconds": 0.0, "fact_analysis_seconds": 0.0,
            "annotation_seconds": time.perf_counter() - start, "dump_seconds": 0.0,
            "total_seconds": time.perf_counter() - start, "error": "",
        }
    except Exception as e:
        logging.error(f"Failed to reannotate {contract_dir}: {e}")
        return {
            "input_file": contract_dir, "output_dir": output_dir, "occurrence_count": 0,
            "manifest_entry_count": 0, "compile_seconds": 0.0, "fact_analysis_seconds": 0.0,
            "annotation_seconds": 0.0, "dump_seconds": 0.0,
            "total_seconds": time.perf_counter() - start, "error": str(e),
        }


def _process(args: Tuple[str, str]) -> Dict[str, Any]:
    contract_dir, output_root = args
    name = os.path.basename(contract_dir.rstrip("/"))
    print("Reannotating", name, flush=True)
    return reannotate_one_contract(contract_dir, os.path.join(output_root, name))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("prior_output_dir", help="A directory previously written by full_combined_trace.py "
                                                 "(contains one <contract>/positions/ per analyzed input)")
    parser.add_argument("--output-dir", required=True, help="Directory to write the new results/ trees to")
    parser.add_argument("-cpus", "--num-cpus", default=max(os.cpu_count() // 4 - 1, 1), type=int, dest="num_cpus")
    args = parser.parse_args()

    contract_dirs = sorted(
        str(p.parent) for p in Path(args.prior_output_dir).glob("*/positions") if p.is_dir()
    )
    if not contract_dirs:
        raise SystemExit(f"No */positions/ directories found under {args.prior_output_dir}")

    with mp.Pool(args.num_cpus) as pool:
        rows = pool.map(_process, [(d, args.output_dir) for d in contract_dirs])

    os.makedirs(args.output_dir, exist_ok=True)
    csv_path = os.path.join(args.output_dir, "results.csv")
    with open(csv_path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=RESULTS_CSV_FIELDS)
        writer.writeheader()
        writer.writerows(rows)
    print(f"Wrote timing results for {len(rows)} contract(s) to {csv_path}")


if __name__ == "__main__":
    main()
