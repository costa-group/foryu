# `theories/`: the Rocq development

This folder contains the formal semantics of CFG-Yul, the liveness and constancy checkers, and
their soundness proofs. Everything is mapped to the logical path `FORYU` (see `_CoqProject` in
the repository root).

## Building

From the repository root:

```sh
coq_makefile -f _CoqProject -o Makefile
make                         # every file in _CoqProject, in order
make -C ocaml_interface      # build the binaries bin/foryu and bin/static_foryu
```

Requires Rocq 9.0.1 and `coq-stdpp`. Building
`extract_ocaml.v` writes the extracted checker to `../ocaml_interface/checker.ml{,i}`.

## Design

Almost every module is a **functor over a dialect**, `Module Foo (D: DIALECT)`. The
`DIALECT` interface (`dialect.v`) is what a target language must provide: values, opcodes, their
execution and a dialect state. The semantics, the analyses, the checkers and their proofs are
generic; `evm_dialect.v` provides the EVM instance, which is the one extracted to OCaml.

The EVM dialect is itself parameterized by a module `BC: BLOCK_CHAIN`, which stands for the
operations that interact with the blockchain or are too complex to implement here (such as
hashing). Every result proven for `EVMDialect BC` holds for any implementation of `BC`. The
checkers never execute those operations, so the extracted checker uses a placeholder,
`DefaultBlockChain`.

## Files

Listed in the order of `_CoqProject`, which `make` compiles. The only exception is `fm26.v`,
which contains just a comment and is not compiled.

### Foundations

| File | Contents |
|---|---|
| `misc.v` | Generic lemmas and tactics, e.g. deriving Leibniz equality from a boolean equality. |
| `list_functions.v` | Small list utilities. |
| `dialect.v` | The `DIALECT` module type, and `DialectFacts`, lemmas valid for any dialect. |
| `evm_dialect.v` | The EVM dialect: 256-bit words, EVM opcodes and their execution, memory and storage as dialect state, the `BLOCK_CHAIN` interface. |
| `program.v` | Static syntax of CFG-Yul: block, variable and function identifiers, instructions, phi functions, block exits (jump, conditional jump, return, terminate), blocks, functions and programs, the well-formedness predicate `valid_program`, and its boolean check `valid_programb` (`valid_programb_snd` proves it implies `valid_program`; `foryu` runs it on every input). |
| `state.v` | Dynamic state: local variables, stack frames, call stack, status and dialect state. |
| `semantics.v` | The small-step operational semantics (`step`/`eval`), including function calls and phi functions on jumps. |

### Liveness

| File | Contents |
|---|---|
| `liveness_info.v` | The representation of liveness information: live-in and live-out sets (`VarSet`) per block. Independent of the dialect. |
| `liveness.v` | The liveness equations and two boolean checkers: `check_program` (the claimed sets must be *exactly* the solution, `--liveness optimal`) and `check_program_subset` (they must satisfy the inclusions, `--liveness subset`). |
| `liveness_snd.v` | The semantic property (variables not in a live-in set are *dead*: changing their value is not observable) and its proof from coinductive live-in/live-out sets (~4,500 lines). |
| `liveness_checker_snd.v` | Soundness and completeness of both checkers with respect to the liveness conditions, linked to `liveness_snd.v`. |

### Constancy

| File | Contents |
|---|---|
| `constancy_info.v` | The representation of constancy information (a map `VarMap` from variables to values at every program point), and `CONST_SYMB`, the interface for the abstract execution of opcodes. |
| `evm_constancy.v` | The EVM instance of `CONST_SYMB`: folds the opcodes whose result does not depend on the dialect state, plus the partial rules `x - x = 0` and `x * 0 = 0`. |
| `constancy.v` | The constancy checker `check_const_program`: symbolic execution of every instruction, and consistency across edges through phi functions. |
| `constancy_snd.v` | The specification of valid constancy information and its soundness with respect to execution: every claimed constant holds there. |
| `constancy_checker_snd.v` | Soundness and completeness of the checker with respect to that specification. |

### Extraction, paper statements and examples

| File | Contents |
|---|---|
| `checker.v` | Instantiates the analyses with the EVM dialect and gathers everything OCaml needs under `Module Checker`. Anything not re-exported here is invisible to OCaml. |
| `extract_ocaml.v` | Extraction directives that generate `ocaml_interface/checker.ml` and `checker.mli`. |
| `jlamp.v` | Simplified statements of the main results, as presented in the journal version: liveness (Section 4) and constancy (Section 5). The best entry point for a reader. |
| `fm26.v` | A pointer to the FM'26 development ([doi:10.5281/zenodo.18612372](https://doi.org/10.5281/zenodo.18612372), branch `fm26`). |
| `examples.v` | A small program, run with the semantics and checked with both checkers, which accept correct analysis results and reject wrong ones. Every example is proved by computation, so it doubles as a regression test. |

## Main results

`jlamp.v` states them in their simplest form. For a well-formed program `p` (`valid_program p`)
and analysis information `r`:

- **Liveness** (`liveness_chk_snd_cmp`, `liveness_chk_eq_snd_cmp`): each checker returns `true`
  if and only if `r` satisfies the corresponding liveness conditions (inclusions or equations).
  **`liveness_info_snd_dead`**: if `r` satisfies the inclusions, every variable not in the
  live-in set of a block is dead at the entry of that block.
- **Constancy** (`const_chk_snd_cmp`): the checker returns `true` if and only if `r` is valid
  constancy information. **`const_info_snd_constant_var`**: if `r` is valid, every constant it
  claims at a program point holds there in every execution.
- **End to end** (`liveness_chk_dead`, `liveness_chk_eq_dead`, `constancy_chk_constant_var`):
  combine the above with `valid_programb_snd` (`program.v`). If a program passes the boolean
  check `valid_programb` and a checker returns `true`, the information is correct: variables
  outside a live-in set are dead, and claimed constants hold. This is exactly what `foryu` runs,
  so these lemmas state what its `VALID` verdicts guarantee.

## Adding a new analysis

Follow the existing pattern:

1. Define the analysis information and a boolean checker over a generic `D: DIALECT` (like
   `liveness.v`).
2. Prove it sound with respect to `semantics.v` in companion `*_snd.v` files.
3. Instantiate it with the EVM dialect in `checker.v`, so it is extracted to OCaml, and call it
   from `ocaml_interface/main.ml`.
