"""
Constancy step of the paper's experiments: for every annotated JSON of a
reannotate_from_positions.py run (Const_solc, <run_dir>/<contract>/results/occ_*_annotated.json),
one worker
  1. runs Const_Fixpoint, foryu's own <foryu>/analysis/constancy.py, on it (wall time of the
     analysis process: analysis_ns),
  2. checks both annotations with static_foryu --constancy, back to back and alternating which goes
     first, so both checking times are measured under the same load. Both are written to temp files
     the same way, with the 300 s limit,
  3. checks Const_solc once more without its "constancy_unverified" facts (the derivable-only
     verdict, constancy_result_verified; not timed). Const_Fixpoint has no unverified facts, so its
     derivable-only verdict is its full one.

Appends one row per annotated file, as it goes (a stopped run resumes where it stopped), to
  <solc_out_dir>/validation.csv      Const_solc (VALIDATION_CSV_FIELDS + check_order)
  <fixpoint_out_dir>/validation.csv  Const_Fixpoint (VALIDATION_CSV_FIELDS + analysis_ns + check_order)
In both, annotated_file is the Const_solc file. Const_solc rows have no analysis_ns column: its
analysis time is in <contract>/occurrences.csv (reannotate_from_positions.py).

Usage (run from src/, or with src/ on PYTHONPATH):
    python3 check_constancy.py <run_dir> <solc_out_dir> <fixpoint_out_dir> [-cpus N]
"""
import argparse
import csv
import json
import multiprocessing as mp
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from validate_with_static_foryu import (DEFAULT_STATIC_FORYU, VALIDATION_CSV_FIELDS, _check_verified_subset,
                                        _find_annotated_files)

ANALYSIS = str(Path(__file__).resolve().parents[2] / "analysis" / "constancy.py")
FIELDS = {"solc": VALIDATION_CSV_FIELDS + ["check_order"],
          "fixpoint": VALIDATION_CSV_FIELDS + ["analysis_ns", "check_order"]}


def _check(annotated_file, static_foryu):
    """static_foryu --constancy on one file, parsed like validate_with_static_foryu.py (full check only)"""
    row = {}
    start = time.perf_counter()
    try:
        result = subprocess.run([static_foryu, "--constancy", "--csv", "-i", annotated_file],
                                capture_output=True, text=True, timeout=300)
    except Exception as e:
        row.update(wall_seconds=time.perf_counter() - start, error=str(e))
        return row
    row.update(wall_seconds=time.perf_counter() - start, returncode=result.returncode)
    fields = result.stdout.strip().split(",")
    if len(fields) < 8:
        row["error"] = f"CRASH or unexpected output: {result.stdout.strip()[:200]!r}"
        return row
    row.update(json_status=fields[1], nblocks=fields[2], ninstrs=fields[3], preprocess_ns=fields[4],
               constancy_extract_ns=fields[5], constancy_check_ns=fields[6], constancy_result=fields[7])
    return row


def _rewritten(data, directory):
    """data written to a temp JSON file (json.dump, as for both annotations)"""
    fd, path = tempfile.mkstemp(suffix=".json", dir=directory)
    with os.fdopen(fd, "w") as f:
        json.dump(data, f)
    return path


def check_pair(task):
    index, path, static_foryu = task
    rows = {name: {field: "" for field in FIELDS[name]} for name in FIELDS}
    with tempfile.TemporaryDirectory() as tmp:
        try:
            analyzed = os.path.join(tmp, "fixpoint_raw.json")
            start = time.perf_counter_ns()
            result = subprocess.run([sys.executable, ANALYSIS, "-i", path, "-o", analyzed],
                                    capture_output=True, text=True)
            rows["fixpoint"]["analysis_ns"] = time.perf_counter_ns() - start
            files = {"solc": _rewritten(json.load(open(path)), tmp)}
            if result.returncode != 0:
                rows["fixpoint"].update(constancy_result="ANALYSIS_ERROR", error="analysis failed")
            else:
                files["fixpoint"] = _rewritten(json.load(open(analyzed)), tmp)
            order = ("solc", "fixpoint") if index % 2 == 0 else ("fixpoint", "solc")
            for rank, name in enumerate(order, 1):
                if name in files:
                    rows[name].update(_check(files[name], static_foryu), check_order=rank)
            _check_verified_subset(path, static_foryu, rows["solc"])
        except Exception as e:
            for row in rows.values():
                row["error"] = row["error"] or f"{type(e).__name__}: {e}"
    rows["fixpoint"].update(unverified_fact_count=0, constancy_result_verified=rows["fixpoint"]["constancy_result"])
    for row in rows.values():
        row["annotated_file"] = path
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("run_dir")
    parser.add_argument("solc_out_dir")
    parser.add_argument("fixpoint_out_dir")
    parser.add_argument("-cpus", "--num-cpus", default=16, type=int, dest="num_cpus")
    parser.add_argument("--static-foryu", default=DEFAULT_STATIC_FORYU)
    args = parser.parse_args()

    files = _find_annotated_files(args.run_dir)

    writers, done = {}, None
    for name, out_dir in (("solc", args.solc_out_dir), ("fixpoint", args.fixpoint_out_dir)):
        csv_path = os.path.join(out_dir, "validation.csv")
        os.makedirs(out_dir, exist_ok=True)
        checked = set()
        if os.path.exists(csv_path):
            with open(csv_path) as f:
                checked = {row["annotated_file"] for row in csv.DictReader(f)}
        done = checked if done is None else done & checked
        out = open(csv_path, "a", newline="")
        writers[name] = (out, csv.DictWriter(out, fieldnames=FIELDS[name]))
        if not checked:
            writers[name][1].writeheader()
    tasks = [(i, path, args.static_foryu) for i, path in enumerate(files) if path not in done]
    print(f"{len(files)} annotated file(s), {len(files) - len(tasks)} already checked", flush=True)

    start = time.perf_counter()
    with mp.Pool(args.num_cpus) as pool:
        for count, rows in enumerate(pool.imap_unordered(check_pair, tasks, chunksize=1), 1):
            for name, (out, writer) in writers.items():
                writer.writerow(rows[name])
                out.flush()
            if count % 200 == 0 or count == len(tasks):
                print(f"{count}/{len(tasks)} file(s) ({time.perf_counter() - start:.0f}s)", flush=True)
    for out, _ in writers.values():
        out.close()
    print(f"Checked {len(tasks)} annotated file(s) twice")


if __name__ == "__main__":
    main()
