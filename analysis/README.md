# `analysis/`: reference implementations of the analyses

Two standalone Python scripts that compute the analysis information `foryu` checks, and write it
into a copy of the input JSON. They are *not* verified: their results are trusted only after
`foryu` accepts them. They need only Python 3 and its standard library.

| Script | Computes | Writes into every block | Checked with |
|---|---|---|---|
| `liveness.py` | Live variables | `"liveness": {"in": [...], "out": [...]}` (replacing solc's) | `foryu --liveness optimal` (or `subset`) |
| `constancy.py` | Constant variables | `"constancy": [{"vN": "0x..."}, ...]`, one map per program point | `foryu --constancy` |

## Usage

For example, on the sample program in [`benchmark/example/`](../benchmark/example/), from the
repository root:

```sh
python3 analysis/liveness.py  -i benchmark/example/example_cfg.json -o /tmp/example_live.json
python3 analysis/constancy.py -i benchmark/example/example_cfg.json -o /tmp/example_const.json
bin/foryu --liveness optimal -i /tmp/example_live.json    # LIVENESS_VALID
bin/foryu --constancy -i /tmp/example_const.json          # CONSTANCY_VALID
```

In this program, `constancy.py` finds that the variable holding `add(0x0200, 0x02)` is the
constant `0x202` from its definition on, and nothing else: the result of the call to `f` is
unknown, since the analysis is intra-procedural.

The input is the output of `solc --standard-json` (every contract's `yulCFGJson` is processed)
or a bare `yulCFGJson` object. The input file is never modified. Note that `foryu` itself only
accepts the full `--standard-json` form, so give the scripts that form if their output is going
to be checked.

## The analyses

Both are intra-procedural dataflow fixpoints over the same equations the checkers in `theories/`
validate:

- **`liveness.py`**: a backward analysis. A block's live-out set is the union of the live-in sets
  of its successors, mapped back through their phi functions; at a function return it is the set
  of returned variables. The live-in set propagates the live-out set backwards through the
  block's instructions. It starts from empty sets, so it computes the *least* solution of the equations, which
  `--liveness optimal` (and therefore also `subset`) accepts.
- **`constancy.py`**: a forward analysis. It evaluates the EVM opcodes whose result does not
  depend on memory, storage or the environment (arithmetic, bitwise and comparison operations)
  when all their inputs are known constants. Any other opcode, or a function call, produces
  unknown values. Where several edges reach a block, only the facts that agree on all of them are
  kept. Function entries start with no known constants.

`constancy.py` does not implement the partial rules the checker accepts (`x - x = 0`,
`x * 0 = 0`; see `theories/evm_constancy.v`), so the checker may accept slightly more facts than
it finds. Its results are still accepted by `foryu`, since the checker only requires that every
claimed fact be derivable.

In the experiments these scripts are the *Fixpoint* analyses (Live_Fixpoint and Const_Fixpoint).
