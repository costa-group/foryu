# Experimental evaluation

This folder holds the data behind the paper's experimental evaluation and the notebook that turns it
into the paper's tables. The scripts that generate the data are in `benchmark/solc_constancy/src/`.

| Set | Input | Contracts |
|---|---|---|
| S1 (`S1_semantic_tests`) | `benchmark/semanticTests.zip` | 1553 |
| S2 (`S2_1k`) | `benchmark/1k_most_called.zip` | 1000 |

## Using the included data

- `solc_0.8.37.zip`: the results of both sets: the CSVs, logs and `VERSION.txt` files the
  experiments wrote, except those inside `sweep/` (the per-position compile times, which are also
  in `yul_cfg_stats.csv`). `solc_0.8.37/tables/` holds the four tables the paper includes. The `SUMMARY.txt` files are
  quick-look text summaries of each configuration; the paper does not use them.
- `benchmarks.ipynb`: reads `solc_0.8.37/` and writes the tables (`sizes`, `liveness_times`,
  `verified`, `constancy_times`) to `tables/` and `solc_0.8.37/tables/`. Its first cell describes
  the main folders.

To regenerate the tables from the included data (a few minutes):

    unzip solc_0.8.37.zip
    jupyter nbconvert --to notebook --execute --inplace benchmarks.ipynb   # needs pandas, matplotlib

This reproduces the four tables in `solc_0.8.37/tables/`. Running the notebook overwrites them,
so to compare, save a copy first and diff it afterwards:

    cp -r solc_0.8.37/tables tables_included
    jupyter nbconvert --to notebook --execute --inplace benchmarks.ipynb
    diff -r tables_included solc_0.8.37/tables

The zip does **not** include any JSONs: neither the compiled yulCFGJson of every optimizer position
(`sweep/`) nor the contracts annotated with constancy information (`const_solc/`,
`const_rulebased/`). Together they take about 70 GB. To inspect them, regenerate the data from
scratch as described below.

## Generating the data from scratch

The inputs are the two benchmark zips in `benchmark/`. Unzip them first, for example from the
repository root:

    unzip -q benchmark/semanticTests.zip -d inputs    # inputs/semanticTests/   (1553 contracts)
    unzip -q benchmark/1k_most_called.zip -d inputs   # inputs/1k_most_called/  (1000 contracts)

Each contract is a solc standard-JSON input in its own folder, named `*_standard_input.json`
(`semanticTests/<category>_<test>/<test>_standard_input.json`,
`1k_most_called/<address>/<address>_standard_input.json`).
The scripts search the given folder recursively for these files and ignore everything else (the
`.sol` sources and other files in `semanticTests/`). The unzipped files are the exact inputs used
for the paper.

Then run `benchmark/solc_constancy/src/run_paper_experiments.sh` once per set, from `benchmark/solc_constancy/src`,
with solc 0.8.37:

    ./run_paper_experiments.sh <solc-0.8.37> S1_semantic_tests ../../../inputs/semanticTests <out_root> 50
    ./run_paper_experiments.sh <solc-0.8.37> S2_1k ../../../inputs/1k_most_called <out_root> 50

The set names must be these two, as the notebook looks for them. The last argument is the number of parallel workers. The results go to
`<out_root>/solc_0.8.37/<set>/`. To run the notebook on them, copy that folder (without the JSONs)
next to `benchmarks.ipynb`:

    rsync -a --prune-empty-dirs --exclude='sweep/' --include='*/' --include='*.csv' --include='*.txt' \
      --include='*.log' --exclude='*' <out_root>/solc_0.8.37/ solc_0.8.37/

The script runs these steps, in this order:

| Step | Script | Output |
|---|---|---|
| compile | `full_combined_trace.py --compile-only` | every truncation of the optimizer sequence, compiled (`sweep/`) |
| annotate | `reannotate_from_positions.py` | Const_solc: annotated JSONs and analysis times (`const_solc/`) |
| liveness | `check_liveness.py` | Live_Fixpoint (`analysis/liveness.py`, `live_rulebased/`) and the checks of both liveness analyses (`live_rulebased/`, `const_solc/<contract>/liveness.csv`) |
| constancy | `check_constancy.py` | Const_Fixpoint (`analysis/constancy.py`, `const_rulebased/`) and the checks of both constancy analyses (`const_rulebased/validation.csv`, `const_solc/validation.csv`) |
| yul_cfg_stats | `yul_cfg_stats.py` | `yul_cfg_stats.csv` (sizes and compile times) |

The liveness and constancy steps check both analyses of each JSON in the same worker, back to back,
alternating which goes first, so their checking times are measured under the same load.

When a step finishes, the script writes a `.<step>.done` marker and appends the solc version, the
foryu commit and the md5 of the checker and analyses to that folder's `VERSION.txt`. A stopped run
resumes after the last completed step.

### Time and disk estimates

Measured with 50 workers on a shared 128-core machine:

| Step | S1 | S2 |
|---|---|---|
| compile | 5 min | 9 h 50 min |
| annotate | 2.5 min | 1 h 25 min |
| liveness | 2 min | 1 h 30 min |
| constancy | 25 s | 18 min |
| yul_cfg_stats | 10 s | 1 min |
| **total** | **about 11 min** | **about 13 h** |
| disk | 6 GB | 67 GB |

With fewer workers, expect the times to grow roughly in proportion.
