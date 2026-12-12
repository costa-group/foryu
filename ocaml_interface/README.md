# `ocaml_interface/`: the `foryu` command-line tool

This folder builds `foryu`, the executable that connects `solc`'s JSON output to the checkers
extracted from the Rocq development.

| File | Contents |
|---|---|
| `main.ml` | The hand-written driver: JSON parsing, translation into the extracted datatypes, command-line interface. |
| `Makefile` | Builds `foryu` and `static_foryu` and moves them to `../bin/`. |
| `checker.ml`, `checker.mli` | **Generated** by extraction from `theories/checker.v`; not under version control. Do not edit them: change the `.v` files and rebuild. |

## Building

From the repository root:

```sh
make                       # check the Rocq development and extract checker.ml/.mli here
make -C ocaml_interface/   # compile ../bin/foryu (dynamic) and ../bin/static_foryu (static)
```

It needs `ocamlfind` and the OCaml libraries `yojson`, `zarith` and `unix`
(`opam install yojson zarith`). `make clean` removes the compiled objects; `make clean_all`
also removes the extracted `checker.ml`/`.mli`.

Linking `static_foryu` prints harmless `ld` warnings such as *"Using 'dlopen' in statically linked
applications requires at runtime the shared libraries..."*. They come from the `unix` library,
which `foryu` only uses to measure time; the functions they refer to are never called.

## What `main.ml` does

1. **Reads the JSON**: the full output of `solc --standard-json`, taking the `yulCFGJson` of
   every contract under its top-level `"contracts"` key. A bare `yulCFGJson` object is rejected.
2. **Flattens** nested Yul objects and their functions into a single namespace, and renames
   function calls accordingly. Names are prefixed with the source file and contract, so all the
   contracts in the file become a single program, whose `main` is the first contract's entry
   function.
3. **Translates** it into the extracted `EVMCFGProg.t`:
   - opcode names (`"mstore"`, `"add"`, ...) become `EVM_opcode.t`;
   - block IDs `BlockN` become `N`;
   - variables `vN` become `N`, and phi variables `phiN` become `10^18 + N`, so they never
     collide;
   - literals are read as hexadecimal (`"0x40"`);
   - `PhiFunction` instructions are taken out of the block and turned into per-predecessor
     renamings at the block's entry.

   The program is then checked with the extracted `EVMCFGProg.valid_programb`, which is proved
   to imply the `valid_program` hypothesis of the soundness theorems; a program that fails it
   is rejected (`JSON_PROCESSING_ERROR`).
4. **Extracts the analysis information** requested on the command line:
   - liveness from each block's `"liveness": {"in": [...], "out": [...]}` key, which `solc`
     emits;
   - constancy from each block's `"constancy"` key: a list of `{"vN": "0x..."}` maps, one per
     program point, i.e. one more than the block's number of instructions. A block without the
     key claims no constants; a list of the wrong length is an error.
5. **Runs the extracted checkers**, `EVMLiveness.check_program_subset`/`check_program` and
   `EVMConstancy.check_const_program`, and prints their verdicts.

For the command-line options and the output formats, see [`../bin/README.md`](../bin/README.md).

### Implementation note

`checker.v` builds the liveness and constancy modules from two separate applications of the
same functors, so extraction produces two distinct OCaml types for the same program datatype
(`EVMCFGProg.t` and `EVMConstancy.SmallStepD.CFGProgD.t`). `prog_for_constancy` in `main.ml`
converts between them with `Obj.magic`, which is safe because both are extracted from the same
Rocq record and have the same runtime representation.
