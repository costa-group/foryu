"""
Given a solc standard-json input, checks liveness at *every* step of the optimizer sequence --
not just the T/m/c/s occurrences dump_steps.py/full_constancy_trace.py trace for constancy.
Unlike constancy, liveness needs no baseline/probe diff at all: it is dumped natively in any
single compiled yulCFGJson, so each position only needs one compilation, and there's no reason to
restrict which steps get checked -- a step that transiently breaks liveness/SSA (e.g.
ConditionalSimplifier, which solc's own optimizer docs say "Destroys SSA form", ahead of a later
SSATransform that rebuilds it -- confirmed to actually happen in DEFAULT_OPTIMIZER_SEQUENCE
itself, "C" at position 49 immediately followed by "a" at position 53) is still recorded, not
skipped.

For each alphabetic character position in the sequence (brackets/spaces/the cleanup colon are
not steps and are skipped), compiles once with the sequence truncated at that position
(dump_steps.truncate_sequence/seed_extraction.isolate_cleanup_sequence -- both already
position-agnostic), writes the result to a throwaway temp file, runs
`static_foryu --liveness subset --csv -i <tmp>` against it, and deletes the temp file immediately
-- intermediate yulCFGJson files are not kept. Records compile_seconds plus static_foryu's own
liveness_extract_ns/liveness_check_ns for every position, so "how long it takes to measure it" is
covered on both sides (compiling, and checking).

Writes <output_dir>/liveness.csv (one row per (input_file, position), flushed after every row --
see LIVENESS_CSV_FIELDS) and <output_dir>/manifest.json (one {input_file, position, step, status}
entry per position, rewritten after every position) -- the manifest gives visible, resumable
progress without needing to keep the (much larger number of) intermediate yulCFGJson files
themselves. If input_path is a directory, it's searched recursively for "*_standard_input.json"
files, each getting its own subdirectory of --output-dir (mirroring full_constancy_trace.py's own
folder-batch layout).

Usage (run from src/, or with src/ on PYTHONPATH):
    python3 full_liveness_trace.py contract.standard-json.json --output-dir out/ \
        --solc /path/to/solc --static-foryu /path/to/static_foryu
    python3 full_liveness_trace.py path/to/many_contracts/ --output-dir out/ -cpus 4
"""
import argparse
import copy
import csv
import json
import logging
import os
import subprocess
import sys
import tempfile
import time
import multiprocessing as mp
from pathlib import Path
from typing import Any, Dict, List

from constancy.dump_steps import truncate_sequence
from constancy.seed_extraction import isolate_cleanup_sequence
from execution.sol_compilation import DEFAULT_OPTIMIZER_SEQUENCE, SolidityCompilation
from full_constancy_trace import _find_standard_json_inputs, _wrap_in_original_structure

# .../foryu/benchmark/solc_constancy/src/full_liveness_trace.py -> .../foryu/bin/static_foryu
DEFAULT_STATIC_FORYU = str(Path(__file__).resolve().parents[3] / "bin" / "static_foryu")

LIVENESS_CSV_FIELDS = [
    "input_file", "position", "step", "sequence", "compile_seconds", "json_status",
    "nblocks", "ninstrs", "preprocess_ns", "liveness_extract_ns", "liveness_check_ns",
    "liveness_result", "error",
]


def _step_positions(base_sequence: str) -> List[int]:
    """Every position in base_sequence that is an actual optimizer-step letter -- brackets,
    spaces, and the cleanup colon are structural, not steps, and are skipped."""
    return [i for i, ch in enumerate(base_sequence) if ch.isalpha()]


def _run_static_foryu_liveness(data: Dict[str, Any], static_foryu: str) -> Dict[str, str]:
    """
    Writes data to a temp file, runs static_foryu --liveness subset --csv against it, and deletes
    the temp file before returning -- never persisted. Parses just the liveness columns (no
    --constancy: there's no constancy annotation on raw compiler output to check here). Never
    trusts the exit code for pass/fail (confirmed unreliable elsewhere in this project -- see
    validate_with_static_foryu.py); empty stdout is recorded as a crash.
    """
    row = {"json_status": "", "nblocks": "", "ninstrs": "", "preprocess_ns": "",
          "liveness_extract_ns": "", "liveness_check_ns": "", "liveness_result": "", "error": ""}
    with tempfile.NamedTemporaryFile(mode="w", suffix=".json", delete=False) as f:
        json.dump(data, f)
        tmp_path = f.name
    try:
        result = subprocess.run(
            [static_foryu, "--liveness", "subset", "--csv", "-i", tmp_path],
            capture_output=True, text=True, timeout=300,
        )
    except Exception as e:
        row["error"] = str(e)
        return row
    finally:
        Path(tmp_path).unlink(missing_ok=True)

    line = result.stdout.strip()
    if not line:
        row["error"] = f"CRASH (stderr: {result.stderr.strip()[:500]})"
        return row

    fields = line.split(",")
    if len(fields) < 8:
        row["error"] = f"unexpected --csv output shape: {line!r}"
        return row

    row["json_status"] = fields[1]
    row["nblocks"] = fields[2]
    row["ninstrs"] = fields[3]
    row["preprocess_ns"] = fields[4]
    row["liveness_extract_ns"] = fields[5]
    row["liveness_check_ns"] = fields[6]
    row["liveness_result"] = fields[7]
    return row


def trace_liveness_for_input(json_input: Dict[str, Any], output_dir: str,
                             base_sequence: str = DEFAULT_OPTIMIZER_SEQUENCE,
                             solc_executable: str = "solc",
                             static_foryu: str = DEFAULT_STATIC_FORYU,
                             input_label: str = "") -> List[Dict[str, Any]]:
    """
    Checks liveness at every step position of base_sequence for json_input, writing
    <output_dir>/liveness.csv and <output_dir>/manifest.json incrementally (flushed/rewritten
    after every position) as it goes. Returns the list of rows written (LIVENESS_CSV_FIELDS).
    """
    os.makedirs(output_dir, exist_ok=True)
    csv_path = os.path.join(output_dir, "liveness.csv")
    manifest_path = os.path.join(output_dir, "manifest.json")

    rows: List[Dict[str, Any]] = []
    manifest: List[Dict[str, Any]] = []

    with open(csv_path, "w", newline="") as csv_file:
        writer = csv.DictWriter(csv_file, fieldnames=LIVENESS_CSV_FIELDS)
        writer.writeheader()
        csv_file.flush()

        for position in _step_positions(base_sequence):
            step = base_sequence[position]
            sequence = isolate_cleanup_sequence(truncate_sequence(base_sequence, position, include_cut=True))

            row: Dict[str, Any] = {field: "" for field in LIVENESS_CSV_FIELDS}
            row["input_file"] = input_label
            row["position"] = position
            row["step"] = step
            row["sequence"] = sequence

            compile_start = time.perf_counter()
            try:
                compilation = SolidityCompilation(None, solc_executable)
                compilation.flags = "--standard-json"
                compilation.set_optimizer_steps(sequence)
                cfg = compilation.compile_json_input(copy.deepcopy(json_input))
                compile_error = ""
            except Exception as e:
                cfg = None
                compile_error = str(e)
            row["compile_seconds"] = time.perf_counter() - compile_start

            if cfg is None:
                row["error"] = compile_error
            else:
                wrapped = _wrap_in_original_structure(cfg, compilation.last_contract_structure)
                row.update(_run_static_foryu_liveness(wrapped, static_foryu))

            rows.append(row)
            writer.writerow(row)
            csv_file.flush()

            manifest.append({"input_file": input_label, "position": position, "step": step,
                             "status": "error" if row["error"] else "done"})
            with open(manifest_path, "w") as manifest_file:
                json.dump(manifest, manifest_file, indent=2)

    return rows


def process_json_input(json_path: str, args: argparse.Namespace) -> Dict[str, Any]:
    """
    Processes one input file's full per-step liveness sweep, writing its own liveness.csv/
    manifest.json under a subdirectory (mirroring full_constancy_trace.py's own folder-batch
    layout for a directory input_path; written directly to --output-dir for a single-file one).
    Any exception is caught and recorded rather than left to propagate, so one bad input in a
    folder-batch run doesn't take down the whole mp.Pool.starmap batch.
    """
    start = time.perf_counter()
    try:
        if os.path.isdir(args.input_path):
            relative_dir = os.path.relpath(os.path.dirname(json_path), args.input_path)
            subdir = os.path.join(args.output_dir, relative_dir) if relative_dir != "." \
                else os.path.join(args.output_dir, Path(json_path).stem)
        else:
            subdir = args.output_dir

        with open(json_path) as f:
            json_input = json.load(f)

        print("Tracing liveness for", json_path)
        rows = trace_liveness_for_input(json_input, subdir, base_sequence=args.base_sequence,
                                        solc_executable=args.solc, static_foryu=args.static_foryu,
                                        input_label=json_path)
        print(f"{json_path}: checked {len(rows)} step(s), wrote results to {subdir}")
        return {"input_file": json_path, "output_dir": subdir, "position_count": len(rows),
               "total_seconds": time.perf_counter() - start, "error": ""}
    except Exception as e:
        logging.error(f"Failed to process {json_path}: {e}")
        return {"input_file": json_path, "output_dir": "", "position_count": 0,
               "total_seconds": time.perf_counter() - start, "error": str(e)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input_path", help="A solc standard-json input file, or a directory "
                                           "containing one or more (searched recursively for *_standard_input.json)")
    parser.add_argument("--output-dir", default="full_liveness_trace_output",
                        help="Directory to write results to")
    parser.add_argument("--base-sequence", default=DEFAULT_OPTIMIZER_SEQUENCE,
                        help="Yul optimizer step sequence to check every step position of")
    parser.add_argument("--solc", default="solc", help="Path to solc binary (default: solc on PATH)")
    parser.add_argument("--static-foryu", default=DEFAULT_STATIC_FORYU,
                        help="Path to the static_foryu checker binary")
    parser.add_argument("-cpus", "--num-cpus", default=max(os.cpu_count() // 4 - 1, 1), type=int,
                        help="Determines how many CPUS are executed in parallel (one per input "
                             "file; default: max(cpu_count // 4 - 1, 1))", dest="num_cpus")
    args = parser.parse_args()

    inputs = _find_standard_json_inputs(args.input_path)
    if not inputs:
        logging.error(f"No standard-json input found at {args.input_path}")
        sys.exit(1)

    with mp.Pool(args.num_cpus) as pool:
        summaries = pool.starmap(process_json_input, [(json_path, args) for json_path in inputs])

    total_positions = sum(s["position_count"] for s in summaries)
    errors = [s for s in summaries if s["error"]]
    print(f"Processed {len(summaries)} input file(s), {total_positions} step position(s) total"
         f"{f', {len(errors)} file(s) failed' if errors else ''}")


if __name__ == "__main__":
    main()
