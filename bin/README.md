# `bin/`: prebuilt binaries

| Binary | Description |
|---|---|
| `foryu` | Dynamically linked; needs the GMP shared library at run time. |
| `static_foryu` | Statically linked; runs on any Linux x86-64 machine. Used by the experiments. |

Both are built from this repository by `make -C ocaml_interface/` (see the
[root README](../README.md#building-from-source)). They are the verified checkers extracted from
`theories/`, together with the JSON front end in `ocaml_interface/main.ml`.

## Usage

```
foryu [--liveness no|subset|optimal] [--constancy] [-v] [-size] [--csv] -i file.json
```

The input must be the full output of `solc --standard-json` with `yulCFGJson` selected, i.e. a
JSON object with a top-level `"contracts"` key (see
[Obtaining the input](../README.md#obtaining-the-input)). A bare `yulCFGJson` object is
rejected with `JSON_PROCESSING_ERROR`. All the contracts in the file are checked together.

| Option | Effect |
|---|---|
| `-i file.json` | Input file (required). |
| `--liveness subset` | Checks that each block's `"liveness"` sets satisfy the liveness *inclusions*, i.e. they are a sound over-approximation of the live variables. This is the check used in the experiments. |
| `--liveness optimal` | Checks that the sets satisfy the liveness *equations* exactly, i.e. with equalities instead of inclusions. Any solution of the equations is accepted, not only the least one. |
| `--liveness no` | No liveness check (the same as omitting the option). |
| `--constancy` | Checks each block's `"constancy"` annotations. A block without them claims no constants. A `"constancy"` list with the wrong number of entries is an error (`CONSTANCY_ERROR`). |
| `-v` | Prints the program as the checker sees it, and the requested analysis information, instead of checking. For debugging. |
| `-size` | Prints `<number of blocks> <number of instructions>` and exits. |
| `--csv` | Prints one CSV line with sizes, timings and verdicts instead of the normal output (see below). Cannot be combined with `-v` or `-size`; if `-v` and `-size` are given together, `-size` wins. |

**No check runs unless requested**: with neither `--liveness` nor `--constancy`, `foryu` prints
nothing. Both can be given at once, and each prints its own verdict.

## Output

One line per requested analysis. For example, on the sample program in
[`benchmark/example/`](../benchmark/example/), annotated with constancy information by
`analysis/constancy.py`:

```
$ python3 analysis/constancy.py -i benchmark/example/example_cfg.json -o /tmp/example_const.json
$ bin/foryu --liveness subset --constancy -i /tmp/example_const.json
LIVENESS_VALID
CONSTANCY_VALID
```

The verdicts are `LIVENESS_VALID`/`LIVENESS_INVALID` and `CONSTANCY_VALID`/`CONSTANCY_INVALID`.
By the soundness theorems in `theories/`, a `VALID` verdict guarantees that the annotations are
correct for every execution of the program. The theorems assume a well-formed program
(`valid_program`: no two functions with the same name, and no two blocks with the same ID in a
function). `foryu` checks this with a verified function before running any checker, and rejects
a program that fails it with `JSON_PROCESSING_ERROR`.

Errors:

- If the input cannot be read or translated, `foryu` prints `JSON_PROCESSING_ERROR`, writes the
  reason to standard error, and exits with status 1.
- If the annotations of one analysis are malformed (for example, a block without `"liveness"`, or
  a `"constancy"` list of the wrong length), that analysis prints `LIVENESS_ERROR` or
  `CONSTANCY_ERROR` and the reason goes to standard error. The other analysis still runs and
  prints its verdict, and `foryu` exits with status 1.

### CSV mode

`--csv` prints one line without a header, convenient for running over many files:

```
file,JSON_PROCESSING_OK,nblocks,ninstrs,preprocess_ns[,extract_ns,check_ns,verdict]...
```

- After the common columns, each requested analysis adds three columns, in the order of the
  options on the command line.
- If the input cannot be processed, the second column is `JSON_PROCESSING_ERROR` and the
  others are empty. The number of columns does not change, so the rows still load as a table.
- If only one analysis fails (for example, malformed `"constancy"` annotations), its time
  columns are empty and its verdict is `LIVENESS_ERROR` or `CONSTANCY_ERROR`. The other
  analysis is not affected.
- Times are wall-clock nanoseconds, with microsecond precision in practice.

```
$ bin/foryu --liveness subset --constancy --csv -i /tmp/example_const.json
/tmp/example_const.json,JSON_PROCESSING_OK,5,6,120163,5960,10014,LIVENESS_VALID,5007,7868,CONSTANCY_VALID
```
