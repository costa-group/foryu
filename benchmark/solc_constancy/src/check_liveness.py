"""
Liveness step of the paper's experiments: for every position file of a full_combined_trace.py run
(<sweep_dir>/<contract>/positions/pos_NNN_<variant>.json), one worker
  1. computes Live_Fixpoint, foryu's own <foryu>/analysis/liveness.py, on a copy of the file (timed:
     analysis_seconds; blocks/blocks_changed count the blocks and those whose sets differ from solc's),
  2. checks solc's own liveness (Live_solc) and Live_Fixpoint with static_foryu --liveness subset,
     back to back and alternating which goes first, so both checking times are measured under the
     same load. Both are written to a temp file the same way (_run_static_foryu_liveness, 300 s limit).

Writes, one row per position file:
  <solc_out_dir>/<contract>/liveness.csv      Live_solc (LIVENESS_CSV_FIELDS + check_order)
  <fixpoint_out_dir>/<contract>/liveness.csv  Live_Fixpoint (LIVENESS_RECHECK_FIELDS + check_order)
Live_solc rows have no analysis_seconds column: solc computes that liveness while compiling.

Usage (run from src/, or with src/ on PYTHONPATH):
    python3 check_liveness.py <sweep_dir> <solc_out_dir> <fixpoint_out_dir> [-cpus N]
"""
import argparse
import copy
import csv
import importlib.util
import json
import multiprocessing as mp
import os
import re
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict

from execution.sol_compilation import DEFAULT_OPTIMIZER_SEQUENCE
from full_combined_trace import LIVENESS_CSV_FIELDS
from full_liveness_trace import DEFAULT_STATIC_FORYU, _run_static_foryu_liveness


def _load_foryu_liveness():
    """
    Loads <foryu>/analysis/liveness.py by path: this directory's own constancy package
    would shadow it and the constancy.py it imports
    """
    # .../foryu/benchmark/solc_constancy/src/check_liveness.py -> .../foryu/analysis
    analysis_dir = Path(__file__).resolve().parents[3] / "analysis"
    modules = {}
    for name in ("constancy", "liveness"):
        spec = importlib.util.spec_from_file_location(f"foryu_{name}", analysis_dir / f"{name}.py")
        modules[name] = importlib.util.module_from_spec(spec)
        # liveness.py does "from constancy import ...": point that name at foryu's module meanwhile
        previous = sys.modules.get("constancy")
        sys.modules["constancy"] = modules["constancy"]
        try:
            spec.loader.exec_module(modules[name])
        finally:
            if previous is None:
                del sys.modules["constancy"]
            else:
                sys.modules["constancy"] = previous
    return modules["liveness"]


foryu_liveness = _load_foryu_liveness()

_POSITION_FILE = re.compile(r"pos_(\d+)_(\w+)\.json$")

LIVENESS_RECHECK_FIELDS = [
    "input_file", "position", "variant", "step", "analysis_seconds", "blocks", "blocks_changed",
    "blocks_unreached", "json_status", "nblocks", "ninstrs", "preprocess_ns", "liveness_extract_ns",
    "liveness_check_ns", "liveness_result", "error",
]
FIELDS = {"solc": LIVENESS_CSV_FIELDS + ["check_order"], "fixpoint": LIVENESS_RECHECK_FIELDS + ["check_order"]}


def _foryu_liveness_in_file_data(data: Dict[str, Any]) -> Dict[str, int]:
    """
    Replaces every block's liveness with the one computed by foryu's analysis/liveness.py, returning
    the block counts (blocks, blocks_changed)
    """
    blocks = [block for yul_cfg in foryu_liveness._find_yul_cfg_jsons(data)
              for function_blocks, _ in foryu_liveness.discover_functions_in_yul_cfg_json(yul_cfg)
              for block in function_blocks]
    before = [{k: set(v) for k, v in block.get("liveness", {}).items()} for block in blocks]
    foryu_liveness.annotate_file(data)
    changed = sum(old != {k: set(v) for k, v in block["liveness"].items()} for old, block in zip(before, blocks))
    return {"blocks": len(blocks), "blocks_changed": changed}


def check_pair(task):
    index, path, static_foryu = task
    position, variant = _POSITION_FILE.search(path).groups()
    rows = {}
    for name in ("solc", "fixpoint"):
        rows[name] = {field: "" for field in FIELDS[name]}
        rows[name].update(input_file=path, position=int(position), variant=variant,
                          step=DEFAULT_OPTIMIZER_SEQUENCE[int(position)])
    try:
        with open(path) as f:
            solc_data = json.load(f)
        fixpoint_data = copy.deepcopy(solc_data)
        start = time.perf_counter()
        rows["fixpoint"].update(_foryu_liveness_in_file_data(fixpoint_data))
        rows["fixpoint"]["analysis_seconds"] = time.perf_counter() - start
        order = ("solc", "fixpoint") if index % 2 == 0 else ("fixpoint", "solc")
        for rank, name in enumerate(order, 1):
            rows[name]["check_order"] = rank
            rows[name].update(_run_static_foryu_liveness(solc_data if name == "solc" else fixpoint_data, static_foryu))
    except Exception as e:
        for row in rows.values():
            row["error"] = row["error"] or f"{type(e).__name__}: {e}"
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("sweep_dir")
    parser.add_argument("solc_out_dir")
    parser.add_argument("fixpoint_out_dir")
    parser.add_argument("-cpus", "--num-cpus", default=16, type=int, dest="num_cpus")
    parser.add_argument("--static-foryu", default=DEFAULT_STATIC_FORYU)
    args = parser.parse_args()

    files = sorted(str(p) for p in Path(args.sweep_dir).glob("*/positions/pos_*.json")
                   if _POSITION_FILE.search(p.name))
    if not files:
        raise SystemExit(f"No */positions/pos_*.json files found under {args.sweep_dir}")
    tasks = [(i, path, args.static_foryu) for i, path in enumerate(files)]

    start = time.perf_counter()
    rows = {"solc": defaultdict(list), "fixpoint": defaultdict(list)}
    with mp.Pool(args.num_cpus) as pool:
        for done, (task, pair) in enumerate(zip(tasks, pool.imap(check_pair, tasks, chunksize=1)), 1):
            contract = Path(task[1]).parent.parent.name
            for name, row in pair.items():
                rows[name][contract].append(row)
            if done % 500 == 0 or done == len(tasks):
                print(f"{done}/{len(tasks)} position file(s) ({time.perf_counter() - start:.0f}s)", flush=True)

    for name, out_dir in (("solc", args.solc_out_dir), ("fixpoint", args.fixpoint_out_dir)):
        for contract, contract_rows in rows[name].items():
            os.makedirs(os.path.join(out_dir, contract), exist_ok=True)
            with open(os.path.join(out_dir, contract, "liveness.csv"), "w", newline="") as f:
                writer = csv.DictWriter(f, fieldnames=FIELDS[name])
                writer.writeheader()
                writer.writerows(sorted(contract_rows, key=lambda r: (r["position"], r["variant"])))
    print(f"Checked {len(tasks)} position file(s) twice")


if __name__ == "__main__":
    main()
