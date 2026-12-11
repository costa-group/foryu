"""
Size statistics of every yulCFGJson kept by a prior full_combined_trace.py run, read directly from
its <contract>/positions/pos_NNN_<variant>.json files (static_foryu's own nblocks/ninstrs in
liveness.csv are empty whenever it could not process a file). Each row also carries the
compile_seconds of that position from the run's own <contract>/liveness.csv.

Counts every block of every object, function and subObject of every contract in the file:
nblocks, ninstrs (all instructions, PhiFunctions included) and nphis.

Usage (run from src/, or with src/ on PYTHONPATH):
    python3 yul_cfg_stats.py <prior_output_dir> -o <stats.csv> [-cpus N]
"""
import argparse
import csv
import json
import multiprocessing as mp
import os
from collections import Counter
from pathlib import Path
from typing import Any, Dict, Tuple

from execution.sol_compilation import DEFAULT_OPTIMIZER_SEQUENCE
from check_liveness import _POSITION_FILE

STATS_FIELDS = ["contract", "position", "variant", "step", "nblocks", "ninstrs", "nphis",
                "compile_seconds", "error"]


def _count_blocks(blocks, counts: Counter) -> None:
    for block in blocks:
        counts["nblocks"] += 1
        counts["ninstrs"] += len(block["instructions"])
        counts["nphis"] += sum(instr["op"] == "PhiFunction" for instr in block["instructions"])


def count_yul_cfg(json_dict: Dict[str, Any], counts: Counter) -> None:
    # Same traversal as parser.parser_CFG_from_JSON
    for object_name, json_object in json_dict.items():
        if object_name in ["type", "subObjects"]:
            continue
        _count_blocks(json_object.get("blocks", []), counts)
        for json_function in json_object.get("functions", {}).values():
            _count_blocks(json_function.get("blocks", []), counts)
        sub_objects = json_object.get("subObjects", {})
        if sub_objects:
            count_yul_cfg(sub_objects, counts)


def _compile_seconds(contract_dir: str) -> Dict[Tuple[int, str], str]:
    path = os.path.join(contract_dir, "liveness.csv")
    if not os.path.exists(path):
        return {}
    with open(path) as f:
        return {(int(r["position"]), r["variant"]): r["compile_seconds"] for r in csv.DictReader(f)}


def stats_position(task: Tuple[str, str]) -> Dict[str, Any]:
    path, compile_seconds = task
    position, variant = _POSITION_FILE.search(path).groups()
    row: Dict[str, Any] = {field: "" for field in STATS_FIELDS}
    row.update(contract=Path(path).parent.parent.name, position=int(position), variant=variant,
               step=DEFAULT_OPTIMIZER_SEQUENCE[int(position)], compile_seconds=compile_seconds)
    try:
        with open(path) as f:
            data = json.load(f)
        counts = Counter(nblocks=0, ninstrs=0, nphis=0)
        for contracts in data["contracts"].values():
            for contract in contracts.values():
                if contract.get("yulCFGJson"):
                    count_yul_cfg(contract["yulCFGJson"], counts)
        row.update(counts)
    except Exception as e:
        row["error"] = f"{type(e).__name__}: {e}"
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("prior_output_dir", help="A directory previously written by full_combined_trace.py")
    parser.add_argument("-o", "--output", required=True, help="CSV file to write")
    parser.add_argument("-cpus", "--num-cpus", default=max(os.cpu_count() // 4 - 1, 1), type=int, dest="num_cpus")
    args = parser.parse_args()

    tasks = []
    for contract_dir in sorted(Path(args.prior_output_dir).glob("*/positions")):
        compile_seconds = _compile_seconds(str(contract_dir.parent))
        for path in sorted(contract_dir.glob("pos_*.json")):
            match = _POSITION_FILE.search(path.name)
            if match:
                key = (int(match.group(1)), match.group(2))
                tasks.append((str(path), compile_seconds.get(key, "")))
    if not tasks:
        raise SystemExit(f"No */positions/pos_*.json files found under {args.prior_output_dir}")

    with mp.Pool(args.num_cpus) as pool, open(args.output, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=STATS_FIELDS)
        writer.writeheader()
        for done, row in enumerate(pool.imap(stats_position, tasks, chunksize=1), 1):
            writer.writerow(row)
            if done % 5000 == 0 or done == len(tasks):
                print(f"{done}/{len(tasks)} position file(s)", flush=True)
    print(f"Wrote {args.output}")


if __name__ == "__main__":
    main()
