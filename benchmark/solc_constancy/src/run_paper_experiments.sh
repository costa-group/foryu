#!/bin/bash
# Runs the paper's experiments for one benchmark set and one solc in a single pass, writing everything
# into <out_root>/solc_<version>/<set>/ (the layout benchmarks.ipynb reads):
#
#   sweep/             compile: full_combined_trace.py --compile-only, one compile per optimizer
#                      position (positions/, compile times in <contract>/liveness.csv; stays here)
#   const_solc/        annotate: reannotate_from_positions.py, Const_solc's annotated JSONs and per-file
#                      analysis times (<contract>/occurrences.csv);
#                      liveness: Live_solc's checks at every position (<contract>/liveness.csv);
#                      constancy: Const_solc's checks, full and derivable-only (validation.csv)
#   live_rulebased/    liveness: Live_Fixpoint (foryu's analysis/liveness.py) and its checks
#   const_rulebased/   constancy: Const_Fixpoint (foryu's analysis/constancy.py) and its checks
#   yul_cfg_stats.csv  sizes and compile times of every position (yul_cfg_stats.py)
#
# The liveness step (check_liveness.py) and the constancy step (check_constancy.py) check both
# analyses of each JSON in the same worker, back to back, so their checking times are measured under
# the same load. Steps run one after another (so their times don't compete). A step is skipped when
# its .done marker exists, so a stopped run resumes where it stopped. The checker (bin/static_foryu) and
# analyses (analysis/*.py) are those of the foryu checkout holding this script.
#
# Usage (from benchmark/solc_constancy/src):
#   ./run_paper_experiments.sh <solc_binary> <set_name> <input_dir> <out_root> [cpus]
#   e.g. ./run_paper_experiments.sh <solc-0.8.37> S2_1k ../../../inputs/1k_most_called <out_root> 50
# Copying the results (everything but sweep/ and the JSONs) next to benchmarks.ipynb, which reads
# them from solc_<version>/ (from the repository root; prefix the source with <host>: if the
# experiments ran on another machine):
#   rsync -a --prune-empty-dirs --exclude='sweep/' --include='*/' --include='*.csv' --include='*.txt' \
#     --include='*.log' --exclude='*' <out_root>/solc_<version>/ benchmark/paper_results/solc_<version>/
set -u
SOLC=$(realpath "${1:?solc binary}")
SET=${2:?set name}
INPUT=$(realpath "${3:?input dir}")
OUT_ROOT=${4:?output root}
CPUS=${5:-50}

SRC=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
FORYU=$(cd "$SRC/../../.." && pwd)
VERSION=$("$SOLC" --version | sed -n 's/^Version: \([0-9.]*\).*/\1/p')
OUT=$OUT_ROOT/solc_$VERSION/$SET
mkdir -p "$OUT"
cd "$SRC"

log() { echo "$(date -u '+%F %T') [$SET] $*" | tee -a "$OUT/run.log"; }

# run_step <name> <dir> <command...>: runs the command unless <dir>/.<name>.done exists, then records
# the tool versions in <dir>/VERSION.txt
run_step() {
    local name=$1 dir=$2; shift 2
    if [ -f "$dir/.$name.done" ]; then log "skip $name (done)"; return; fi
    mkdir -p "$dir"
    log "start $name"
    local start=$(date +%s)
    "$@" >> "$dir/$name.log" 2>&1; local rc=$?
    if [ $rc -ne 0 ]; then log "FAILED $name (exit $rc), see $dir/$name.log"; exit 1; fi
    {
        echo "== $name: $(date -u) ($(( $(date +%s) - start )) s, $CPUS cpus)"
        echo "solc: $("$SOLC" --version | tail -1)"
        echo "foryu: $(git -C "$FORYU" rev-parse HEAD) $(git -C "$FORYU" status --short | grep -v '^??' | tr '\n' ' ')"
        md5sum "$FORYU/bin/static_foryu" "$FORYU"/analysis/*.py constancy/*.py parser/cfg_instruction.py \
            execution/sol_compilation.py | sed "s|$FORYU/||"
        echo "input: $INPUT"
    } >> "$dir/VERSION.txt"
    touch "$dir/.$name.done"
    log "end $name"
}

log "solc $VERSION, input $INPUT, $CPUS cpus"
run_step compile "$OUT/sweep" \
    python3 -W ignore full_combined_trace.py "$INPUT" --output-dir "$OUT/sweep" --solc "$SOLC" --compile-only -cpus "$CPUS"
run_step annotate "$OUT/const_solc" \
    python3 -W ignore reannotate_from_positions.py "$OUT/sweep" --output-dir "$OUT/const_solc" -cpus "$CPUS"
run_step liveness "$OUT/live_rulebased" \
    python3 -W ignore check_liveness.py "$OUT/sweep" "$OUT/const_solc" "$OUT/live_rulebased" -cpus "$CPUS"
run_step constancy "$OUT/const_rulebased" \
    python3 -W ignore check_constancy.py "$OUT/const_solc" "$OUT/const_solc" "$OUT/const_rulebased" -cpus "$CPUS"
run_step yul_cfg_stats "$OUT" \
    python3 yul_cfg_stats.py "$OUT/sweep" -o "$OUT/yul_cfg_stats.csv" -cpus "$CPUS"
log "ALL_DONE"
