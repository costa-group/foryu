# `benchmark/`: experimental evaluation

This folder contains everything needed to reproduce the experimental evaluation: the benchmark
sets, the scripts that run the experiments, and their results.

| Path | Contents |
|---|---|
| `semanticTests.zip` | **S1**: 1,553 contracts from the Solidity compiler's semantic tests. |
| `1k_most_called.zip` | **S2**: the 1,000 most called contracts deployed on Ethereum. |
| [`paper_results/`](paper_results/) | The results reported in the paper, the notebook that turns them into its tables, and step-by-step reproduction instructions. **Start here.** |
| `solc_constancy/` | The experiment pipeline: compiles every contract, extracts and checks the analysis information. |
| `example/` | A small sample program: its Yul source (`example.yul`), the standard-JSON input for `solc` and `solc` 0.8.37's output (`example_cfg.json`). |

Each contract is a `solc` standard-JSON input, `<name>_standard_input.json`, in its own folder.

## What the experiments measure

`solc` optimizes a contract by applying a long sequence of optimizer steps. The pipeline compiles
each contract once per **position** of that sequence, i.e. with the sequence truncated after each
step, so that every intermediate program is available. On them it compares two sources of
analysis information, and `foryu` checks both:

| | Liveness | Constancy |
|---|---|---|
| **From `solc`** | *Live_solc*: the liveness sets `solc` attaches to every block, at every position. | *Const_solc*: the constants used by the constant-related optimizer steps (LiteralRematerialiser `T`, Rematerialiser `m`, CommonSubexpressionEliminator `c`, ExpressionSimplifier `s`), recovered by comparing the program before and after each occurrence of those steps. |
| **From FORYU** | *Live_Fixpoint*: [`analysis/liveness.py`](../analysis/). | *Const_Fixpoint*: [`analysis/constancy.py`](../analysis/). |

The paper's tables report the sizes of the programs, the checking times compared with the
compilation times, and the number of results `foryu` verifies.

## Reproducing the results

[`paper_results/README.md`](paper_results/README.md) explains how to regenerate the paper's tables
from the included data (a few minutes), and how to run the whole pipeline from scratch, with
time and disk estimates.

### Requirements

- `solc` **0.8.37** ([releases](https://github.com/ethereum/solidity/releases)).
- `bin/static_foryu` and `analysis/*.py` from this repository: the scripts find them by their
  position in the repository.
- Python 3 with `networkx` for the pipeline, and `pandas`, `matplotlib` and `jupyter` for the
  notebook:

      pip install networkx pandas matplotlib jupyter

## The pipeline (`solc_constancy/`)

`src/run_paper_experiments.sh` runs the pipeline for one benchmark set. Each of its steps is a
script in `src/`; [`paper_results/README.md`](paper_results/README.md) lists them.

Besides those scripts, `src/` holds what they use:

- libraries: a parser for `yulCFGJson` (`parser/`), solc invocation (`execution/`), the recovery
  of constants from optimizer steps (`constancy/`), shared constants and types
  (`global_params/`) and graph algorithms (`graphs/`);
- standalone scripts that the steps import helpers from, and that can also be run on their own:
  `full_liveness_trace.py` (liveness at every position), `full_constancy_trace.py` (constants
  recovered at every T/m/c/s occurrence) and `validate_with_static_foryu.py` (checks annotated
  files with `bin/static_foryu`);
- `next_step_constancy.py`, a standalone script, not used by the pipeline, that reports the
  constants revealed by applying given optimizer steps on top of a given sequence.

### Tests

```sh
cd benchmark/solc_constancy
PYTHONPATH=src python3 -m pytest tests
```

It needs `pytest` and `networkx`. Some tests compile contracts with the first `solc` on your
`PATH`, or run `bin/static_foryu`. When one of them is not available, its tests are reported
as skipped rather than failed.
