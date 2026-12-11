"""
A single combined sweep producing BOTH liveness (at every optimizer-sequence position) and
constancy (at the T/m/c/s occurrences only) from one shared set of compilations per contract --
replacing the need to run full_liveness_trace.py and full_constancy_trace.py separately.

Every position is compiled once with disable_stack_allocation=True (seed_extraction.
with_stack_allocation_disabled), matching full_constancy_trace.py's own methodology, so a T/m/c/s
occurrence's baseline/probe pair can be read directly off two already-computed, adjacent
positions instead of being recompiled from scratch: for an occurrence at position P, the baseline
is exactly the compile already produced at the alphabetic position immediately preceding P in the
sweep (confirmed byte-identical to dump_steps.enumerate_occurrences's own "seq_before", modulo an
inert trailing-whitespace difference solc itself ignores -- see TASKS.md/PROGRESS.md), and the
probe is the compile already produced at P itself. This is what "for constancy, only the steps
that are needed" means: constancy is checked only at those occurrence positions (a subset of the
full sweep), reusing its compiles rather than adding separate ones.

The very last position (the complete, untruncated default sequence) is additionally compiled a
second time with disable_stack_allocation left at its real, enabled default -- the actual final
program a real deployment would produce, not the probe-style variant used everywhere else. Both
variants of that last position get their own liveness check; only the disabled variant
participates in constancy (which needs every baseline/probe pair on the same, comparable footing).

Unlike full_liveness_trace.py (which deliberately discards every intermediate compile), this
script writes every compiled yulCFGJson to disk under --output-dir/<contract>/positions/, plus
every revealing constancy occurrence's annotated result under --output-dir/<contract>/results/ --
intended for --output-dir to be on a disk with plenty of space (tens of GB for a large benchmark
set), not /tmp.

Usage (run from src/, or with src/ on PYTHONPATH):
    python3 full_combined_trace.py contract.standard-json.json --output-dir <out_dir>
    python3 full_combined_trace.py path/to/many_contracts/ --output-dir <out_dir> -cpus 4

With --compile-only, every position is only compiled and written (positions/ and liveness.csv with
its compile_seconds): no liveness check and no constancy annotation. The paper's experiments use
it, since check_liveness.py and reannotate_from_positions.py + check_constancy.py do both afterwards.
"""
import argparse
import copy
import csv
import json
import logging
import os
import sys
import time
import multiprocessing as mp
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from constancy import compare_constancy
from constancy.dump_steps import enumerate_occurrences, truncate_sequence, PROPAGATION_STEPS_TO_TRACE
from constancy.seed_extraction import isolate_cleanup_sequence, with_stack_allocation_disabled
from execution.sol_compilation import DEFAULT_OPTIMIZER_SEQUENCE, SolidityCompilation
from full_constancy_trace import _count_constancy_facts, _find_standard_json_inputs, _wrap_in_original_structure
from full_liveness_trace import DEFAULT_STATIC_FORYU, _run_static_foryu_liveness, _step_positions
from global_params.types import Yul_CFG_T

LIVENESS_CSV_FIELDS = [
    "input_file", "position", "step", "variant", "sequence", "compile_seconds", "json_status",
    "nblocks", "ninstrs", "preprocess_ns", "liveness_extract_ns", "liveness_check_ns",
    "liveness_result", "error",
]

RESULTS_CSV_FIELDS = [
    "input_file", "output_dir", "position_count", "occurrence_count", "manifest_entry_count",
    "compile_seconds", "fact_analysis_seconds", "annotation_seconds", "dump_seconds",
    "total_seconds", "error",
]


def _compile_one(json_input: Dict[str, Any], sequence: str, solc_executable: str,
                 disable_stack_allocation: bool, compile_timeout: Optional[float]) -> \
        Tuple[Optional[Dict[str, Yul_CFG_T]], Optional[Dict[str, List[str]]], str]:
    """
    Compiles json_input with sequence forced as the Yul optimizer steps. Returns
    (yul_cfg_dict, structure, error) -- yul_cfg_dict/structure are None on failure, with error
    describing why (compile exception, including a timeout).
    """
    prepared_input = with_stack_allocation_disabled(json_input) if disable_stack_allocation else json_input
    try:
        compilation = SolidityCompilation(None, solc_executable)
        compilation.flags = "--standard-json"
        compilation.set_optimizer_steps(sequence)
        cfg = compilation.compile_json_input(copy.deepcopy(prepared_input), timeout=compile_timeout)
        return cfg, compilation.last_contract_structure, ""
    except Exception as e:
        return None, None, str(e)


def trace_combined_for_input(json_input: Dict[str, Any], output_dir: str,
                             base_sequence: str = DEFAULT_OPTIMIZER_SEQUENCE,
                             solc_executable: str = "solc",
                             static_foryu: str = DEFAULT_STATIC_FORYU,
                             compile_timeout: Optional[float] = None,
                             input_label: str = "", compile_only: bool = False) -> Dict[str, Any]:
    """
    Runs the full combined sweep for one contract: every position's compile + liveness check
    (written to <output_dir>/liveness.csv and <output_dir>/positions/*.json, incrementally), then
    every T/m/c/s occurrence's constancy annotation (written to <output_dir>/results/*.json and
    <output_dir>/intermediate/manifest.json), reusing the disable_stack_allocation=True compiles
    already produced by the positional sweep rather than recompiling baseline/probe pairs.

    Returns a dict of summary stats (RESULTS_CSV_FIELDS, minus input_file/output_dir/error, which
    the caller fills in).
    """
    positions_dir = os.path.join(output_dir, "positions")
    results_dir = os.path.join(output_dir, "results")
    intermediate_dir = os.path.join(output_dir, "intermediate")
    os.makedirs(positions_dir, exist_ok=True)
    os.makedirs(results_dir, exist_ok=True)
    os.makedirs(intermediate_dir, exist_ok=True)

    positions = _step_positions(base_sequence)
    position_to_index = {position: i for i, position in enumerate(positions)}

    stats = {"compile_seconds": 0.0, "fact_analysis_seconds": 0.0, "annotation_seconds": 0.0,
            "dump_seconds": 0.0}
    # disable_stack_allocation=True compile per position, kept only long enough to pair adjacent
    # occurrences against them -- not the whole contract's worth needed at once in principle, but
    # kept simple (CLAUDE.md) since a single contract's full set is what one worker holds anyway.
    compiled_disabled: Dict[int, Tuple[Dict[str, Yul_CFG_T], Dict[str, List[str]]]] = {}

    liveness_csv_path = os.path.join(output_dir, "liveness.csv")
    with open(liveness_csv_path, "w", newline="") as csv_file:
        writer = csv.DictWriter(csv_file, fieldnames=LIVENESS_CSV_FIELDS)
        writer.writeheader()

        for i, position in enumerate(positions):
            step = base_sequence[position]
            sequence = isolate_cleanup_sequence(truncate_sequence(base_sequence, position, include_cut=True))
            is_last_position = (i == len(positions) - 1)
            variants = [("disabled", True)] + ([("enabled", False)] if is_last_position else [])

            for variant, disable_stack_allocation in variants:
                row: Dict[str, Any] = {field: "" for field in LIVENESS_CSV_FIELDS}
                row.update({"input_file": input_label, "position": position, "step": step,
                           "variant": variant, "sequence": sequence})

                start = time.perf_counter()
                cfg, structure, error = _compile_one(json_input, sequence, solc_executable,
                                                     disable_stack_allocation, compile_timeout)
                row["compile_seconds"] = time.perf_counter() - start
                stats["compile_seconds"] += row["compile_seconds"]

                if cfg is None:
                    row["error"] = error
                else:
                    wrapped = _wrap_in_original_structure(cfg, structure)
                    dump_start = time.perf_counter()
                    json_path = os.path.join(positions_dir, f"pos_{position:03d}_{variant}.json")
                    with open(json_path, "w") as f:
                        json.dump(wrapped, f)
                    stats["dump_seconds"] += time.perf_counter() - dump_start

                    if not compile_only:
                        row.update(_run_static_foryu_liveness(wrapped, static_foryu))
                    if disable_stack_allocation:
                        compiled_disabled[position] = (cfg, structure)

                writer.writerow(row)
                csv_file.flush()

    manifest = []
    for occurrence in ([] if compile_only else enumerate_occurrences(base_sequence, PROPAGATION_STEPS_TO_TRACE)):
        position = occurrence["position"]
        index = position_to_index[position]

        if index == 0:
            # No preceding sweep position to reuse (never hit by DEFAULT_OPTIMIZER_SEQUENCE's own
            # T/m/c/s occurrences, but handled for robustness against a different base_sequence).
            compile_start = time.perf_counter()
            baseline_cfg, baseline_structure, error = _compile_one(
                json_input, occurrence["seq_before"], solc_executable, True, compile_timeout)
            stats["compile_seconds"] += time.perf_counter() - compile_start
            if baseline_cfg is None:
                logging.warning(f"Occurrence {occurrence['step']}#{occurrence['step_index']} baseline "
                                f"failed to compile: {error}")
                continue
        else:
            previous = compiled_disabled.get(positions[index - 1])
            if previous is None:
                continue  # the preceding position's own compile failed; nothing to pair against
            baseline_cfg, baseline_structure = previous

        probe = compiled_disabled.get(position)
        if probe is None:
            continue  # this occurrence's own compile failed
        probe_cfg, probe_structure = probe

        annotated, restructuring_warning_count = compare_constancy.annotate_constancy_between(
            baseline_cfg, probe_cfg, stats_out=stats)
        fact_count = _count_constancy_facts(annotated)
        if fact_count == 0 and restructuring_warning_count == 0:
            continue

        annotated_file = f"occ_{occurrence['index']:03d}_{occurrence['step']}{occurrence['step_index']}_annotated.json"
        dump_start = time.perf_counter()
        with open(os.path.join(results_dir, annotated_file), "w") as f:
            json.dump(_wrap_in_original_structure(annotated, baseline_structure), f)
        stats["dump_seconds"] += time.perf_counter() - dump_start

        manifest.append({
            "index": occurrence["index"], "step": occurrence["step"], "step_index": occurrence["step_index"],
            "position": occurrence["position"], "fact_count": fact_count,
            "restructuring_warning_count": restructuring_warning_count, "annotated_file": annotated_file,
        })

    manifest_start = time.perf_counter()
    with open(os.path.join(intermediate_dir, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=2)
    stats["dump_seconds"] += time.perf_counter() - manifest_start

    stats["position_count"] = len(positions)
    stats["occurrence_count"] = len(enumerate_occurrences(base_sequence, PROPAGATION_STEPS_TO_TRACE))
    stats["manifest_entry_count"] = len(manifest)
    return stats


def process_json_input(json_path: str, args: argparse.Namespace) -> Dict[str, Any]:
    """
    Processes one input file, writing its own output tree under a subdirectory (mirroring
    full_constancy_trace.py's own folder-batch layout for a directory input_path; written
    directly to --output-dir for a single-file one). Any exception is caught and recorded
    rather than left to propagate, so one bad input in a folder-batch run doesn't take down the
    whole mp.Pool.starmap batch.
    """
    start = time.perf_counter()
    subdir = None
    try:
        if os.path.isdir(args.input_path):
            relative_dir = os.path.relpath(os.path.dirname(json_path), args.input_path)
            subdir = os.path.join(args.output_dir, relative_dir) if relative_dir != "." \
                else os.path.join(args.output_dir, Path(json_path).stem)
        else:
            subdir = args.output_dir

        with open(json_path) as f:
            json_input = json.load(f)

        print("Executing", json_path)
        stats = trace_combined_for_input(json_input, subdir, base_sequence=args.base_sequence,
                                         solc_executable=args.solc, static_foryu=args.static_foryu,
                                         compile_timeout=args.compile_timeout, input_label=json_path,
                                         compile_only=args.compile_only)
        print(f"{json_path}: {stats['position_count']} position(s), "
             f"{stats['manifest_entry_count']}/{stats['occurrence_count']} occurrence(s) with facts, "
             f"wrote results to {subdir}")

        return {
            "input_file": json_path, "output_dir": subdir,
            "position_count": stats["position_count"], "occurrence_count": stats["occurrence_count"],
            "manifest_entry_count": stats["manifest_entry_count"],
            "compile_seconds": stats["compile_seconds"], "fact_analysis_seconds": stats["fact_analysis_seconds"],
            "annotation_seconds": stats["annotation_seconds"], "dump_seconds": stats["dump_seconds"],
            "total_seconds": time.perf_counter() - start, "error": "",
        }
    except Exception as e:
        logging.error(f"Failed to process {json_path}: {e}")
        return {
            "input_file": json_path, "output_dir": subdir or "",
            "position_count": 0, "occurrence_count": 0, "manifest_entry_count": 0,
            "compile_seconds": 0.0, "fact_analysis_seconds": 0.0, "annotation_seconds": 0.0,
            "dump_seconds": 0.0, "total_seconds": time.perf_counter() - start, "error": str(e),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input_path", help="A solc standard-json input file, or a directory "
                                           "containing one or more (searched recursively for *_standard_input.json)")
    parser.add_argument("--output-dir", default="full_combined_trace_output",
                        help="Directory to write results to -- intended to be on a disk with plenty of "
                             "space, since unlike full_liveness_trace.py this keeps "
                             "every compiled JSON")
    parser.add_argument("--base-sequence", default=DEFAULT_OPTIMIZER_SEQUENCE,
                        help="Yul optimizer step sequence to sweep")
    parser.add_argument("--solc", default="solc", help="Path to solc binary (default: solc on PATH)")
    parser.add_argument("--static-foryu", default=DEFAULT_STATIC_FORYU,
                        help="Path to the static_foryu checker binary")
    parser.add_argument("--compile-timeout", default=300, type=float, dest="compile_timeout",
                        help="Seconds to allow each solc compile before treating it as a failed "
                             "position/occurrence (default: 300); pass 0 or a negative value for no timeout")
    parser.add_argument("--compile-only", action="store_true",
                        help="Only compile and write every position: no liveness check, no constancy annotation")
    parser.add_argument("-cpus", "--num-cpus", default=max(os.cpu_count() // 4 - 1, 1), type=int,
                        help="Determines how many CPUS are executed in parallel (one per input "
                             "file; default: max(cpu_count // 4 - 1, 1))", dest="num_cpus")
    args = parser.parse_args()
    if args.compile_timeout is not None and args.compile_timeout <= 0:
        args.compile_timeout = None

    inputs = _find_standard_json_inputs(args.input_path)
    if not inputs:
        logging.error(f"No standard-json input found at {args.input_path}")
        sys.exit(1)

    with mp.Pool(args.num_cpus) as pool:
        rows = pool.starmap(process_json_input, [(json_path, args) for json_path in inputs])

    os.makedirs(args.output_dir, exist_ok=True)
    csv_path = os.path.join(args.output_dir, "results.csv")
    with open(csv_path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=RESULTS_CSV_FIELDS)
        writer.writeheader()
        writer.writerows(rows)
    print(f"Wrote timing results for {len(rows)} file(s) to {csv_path}")


if __name__ == "__main__":
    main()
