# FORYU

**A FORmal semantics for Yul**, mechanized in the [Rocq Prover](https://rocq-prover.org/), and
formally verified checkers for the static analyses the Solidity compiler performs on it.

FORYU formalizes the control-flow-graph (CFG) form of Yul, the intermediate representation used
by the Solidity compiler (`solc`), for the EVM dialect. On top of this semantics it defines
**checkers**: decision procedures that validate the result of a static analysis against the
semantics. Each checker comes with a Rocq proof that it is *sound*: if it accepts an analysis
result, that result is correct for every execution of the program. Two analyses are covered:

- **Liveness**: which variables are live at the entry and exit of every block.
- **Constancy** (constant propagation): which variables hold a known constant value at every
  program point.

The checkers are extracted to OCaml and compiled into `foryu`, a standalone tool that reads the
`yulCFGJson` output of `solc` and checks the analysis results attached to it. In this way, the
results of an unverified compiler can be validated by a verified checker every time it runs
(*translation validation*).

## What is verified and what is trusted

The checkers' soundness is proved in Rocq, with no axioms or admitted proofs. These parts are
trusted:

- **The semantics**, in particular the EVM model in `evm_dialect.v`, as a faithful model of Yul
  and the EVM.
- **The translation** of solc's JSON into a program, in `ocaml_interface/main.ml`, including an
  `Obj.magic` cast between two identical copies of the program type.
- **The toolchain**: the Rocq kernel and extraction, the OCaml compiler, and the libraries
  `zarith` and `yojson`.

`solc` and the analyses in `analysis/` need not be trusted: `foryu` checks their results.

## Repository layout

| Folder | Contents |
|---|---|
| [`theories/`](theories/) | The Rocq development: semantics, analyses, checkers and soundness proofs. |
| [`ocaml_interface/`](ocaml_interface/) | Source of the `foryu` tool: the checkers extracted from `theories/` to OCaml, and the program that reads solc's output and runs them. |
| [`bin/`](bin/) | Prebuilt `foryu` binaries (Linux x86-64). |
| [`analysis/`](analysis/) | Reference implementations, in Python, of the two analyses, whose results `foryu` can check. |
| [`benchmark/`](benchmark/) | Benchmark sets, scripts and data of the experimental evaluation. |

Each folder has its own README with the details.

## Quick start

The prebuilt binaries in `bin/` are for Linux x86-64: `bin/static_foryu` has no dependencies, and
`bin/foryu` needs the GMP shared library (`libgmp`). [`benchmark/example/`](benchmark/example/) contains a small program already
compiled by `solc`, `example_cfg.json`. From the repository root:

```sh
# check the liveness annotations solc attached to the program
bin/foryu --liveness subset -i benchmark/example/example_cfg.json

# compute constancy information, and check it
python3 analysis/constancy.py -i benchmark/example/example_cfg.json -o /tmp/example_const.json
bin/foryu --constancy -i /tmp/example_const.json
```

Each check prints its verdict: `LIVENESS_VALID`/`LIVENESS_INVALID` or
`CONSTANCY_VALID`/`CONSTANCY_INVALID`. Here, both are valid. To check your own contracts,
compile them with `solc` 0.8.36 or later, as described next (the experiments use 0.8.37).

See [`bin/README.md`](bin/README.md) for every option.

### Obtaining the input

`foryu` reads the output of `solc --standard-json`, which must include `yulCFGJson`. In the
standard-JSON input, request it in `outputSelection`, enable the IR pipeline and, from solc
0.8.35 on, enable experimental outputs:

```json
"settings": {
  "viaIR": true,
  "experimental": true,
  "outputSelection": { "*": { "*": ["yulCFGJson"] } }
}
```

```sh
solc --standard-json input.json > cfg.json
```

For a complete input, see `benchmark/example/example_standard_input.json`, which compiles the
Yul program `example.yul` (a Yul input needs no `viaIR`).

Liveness annotations are included by `solc` in every block of the `yulCFGJson`. Constancy
annotations are not: they can be added with `analysis/constancy.py`.

## Building from source

### Requirements

- **Rocq 9.0.1** (the Rocq Platform with the preview package pick from July 2025). See [Installing the Rocq Platform](#installing-the-rocq-platform) below.
- **OCaml** with `ocamlfind` and the libraries `yojson`, `zarith`, `unix` and `str`:

      opam install ocamlfind yojson zarith

  (`unix` and `str` come with OCaml.)
- **Python 3** for the scripts in `analysis/` (standard library only).

### Compilation

```sh
coq_makefile -f _CoqProject -o Makefile   # generate the Makefile (again whenever _CoqProject changes)
make                                      # check the proofs and extract the checkers to OCaml
make -C ocaml_interface/                  # compile bin/foryu and bin/static_foryu
```

The first `make` also extracts the checkers into `ocaml_interface/checker.ml`, so it must be
run again before the second whenever a `.v` file changes.

### Installing the Rocq Platform

The recommended way to install Rocq for FORYU is the **Rocq Platform**, following
[its Linux instructions](https://github.com/rocq-prover/platform/blob/main/doc/README_Linux.md#installation-by-compiling-from-sources-using-scripts--opam).

> **Important:** use the installation scripts from the repository
> (`git clone --branch main https://github.com/coq/platform.git`) instead of the ZIP file
> mentioned in the instructions, whose scripts have problems with package versions
> ([details](https://rocq-prover.zulipchat.com/#narrow/channel/237977-Rocq-users/topic/Install.20.20Ubuntu.2024.2E04.20fails.20.3B.20dune.2Econfigurator.2C.20elpi/near/528321610)).

Answer the installer's questions as follows:

- **Version:** Rocq 9.0.1 (released March 2025) with the preview package pick from July 2025.
- **Just Coq or complete platform:** full (`f`).
- **CompCert:** do not install (`n`).
- **Large packages:** exclude (`e`).

## Reproducing the experiments

The data of the experimental evaluation, and the instructions to regenerate it from scratch, are
in [`benchmark/paper_results/`](benchmark/paper_results/). In short, the included results turn
into the paper's tables with a single notebook run, and the full pipeline runs the
compilation, analyses and checks on the two benchmark sets with one script per set.

## Publications

- E. Albert, S. Genaim and E. Martin-Martin. *Towards Formally Verified Smart Contracts
  Compilation*. FM 2026.
  [doi:10.1007/978-3-032-26220-2_13](https://doi.org/10.1007/978-3-032-26220-2_13).
  The development as presented there is archived at
  [doi:10.5281/zenodo.18612372](https://doi.org/10.5281/zenodo.18612372) and in the
  [`fm26` branch](https://github.com/costa-group/foryu/tree/fm26).

## License

FORYU is free software, released under the [GNU General Public License v3](LICENSE).
