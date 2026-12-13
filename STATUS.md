# Status of CFrontend

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, pinned external preprocessor, header smoke
  test, `docs/INTERFACE.md`)
- 3 (target, types, declarations, linkage, inline semantics and layout;
  the layout proofs; the layout and enum cross-checks)

## Available

- `lean-cfront --print-cpp-command FILE` and `--print-cpp-env`: the exact
  external preprocessor command line and environment
  (`docs/PREPROCESSING.md`). First on `main` in the milestone-1 merge.
- `lean-cfront --emit=parse FILE` and `--emit=parse-roundtrip FILE`: the
  lexer and parser for C11/C17, the C23 subset and the GNU extensions, with
  source positions, the concrete syntax tree printer and the parser-level
  round trip (milestone 2, apart from its integration gate). These emits
  check syntax only: rules applied during elaboration, such as the
  rejection of inline `asm` statements before milestone 13, are not.
- Milestone 3: the elaborator for types, declarations, scopes, linkage,
  inline semantics, enums, integer constant expressions and layout.
  `lean-cfront --emit=summary FILE` lists the declarations and
  `--emit=layout FILE` the composite layouts and enum types. The type and
  program AST (`CFrontend.Ast`) is documented in `docs/AST.md`; it is
  not yet stable, and expressions and statements arrive in milestones 4
  and 5.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.

## Waiting on

- `kim-em/lean-x86-float`: literal conversion with its correctness
  theorems, and the C view (its milestones 6 and 7), needed by milestone 4
  (request: kim-em/lean-x86-float#3). A temporary stand-in module is
  allowed until it is ready.
- `kim-em/lean-verified-c-compiler`: the compiler core's skeleton (its
  milestone 1), needed for the milestone-2 integration gate (request:
  kim-em/lean-verified-c-compiler#4). Milestone 2 is otherwise done; it is
  listed as complete once the gate passes.

## Notes for consumers

- The elaborated AST covers types, composites, enums, globals and function
  declarations (`docs/AST.md`); expressions, statements and initialisers
  are still to come. `docs/INTERFACE.md` states who supplies what across
  the frontend/core interface.
- Bit-fields promote by width (C11 6.3.1.1p2), as GCC does for widths up
  to 32. A `long` or `unsigned long` bit-field wider than 32 bits still
  promotes to its declared type. GCC gives it a type of exactly its width,
  so arithmetic on it wraps at that width. This is a follow-up for
  milestone 4, where expressions are evaluated.
- The layout cross-check (`tests/layout/run.sh`) needs GCC 13 or later as
  its oracle, for C23 enums. With an older GCC, the fixtures that need it
  fail and the run says why.
- `docs/INTERFACE.md` changes: a thread-local object records a TLS model
  only when the source requests one (`tls_model`); otherwise the core
  chooses the model from its code-generation options. A static-storage
  object of `const volatile` type is not marked read-only.
- Breaking rename: the project is now CFrontend. The Lean library, its
  modules and its namespace are `CFrontend` (formerly `LeanCFrontend`):
  write `import CFrontend` and `CFrontend.Options`, `CFrontend.elaborate`
  and so on. The Lake package is `CFrontend`, the cache directories are
  `~/.cache/cfrontend` and `~/.cache/cfrontend-tools`, environment
  variables that started `LCF_` start `CFRONTEND_` (`LEAN_CFRONT`, which
  selects the CLI binary in the test scripts, keeps its name), and the JSON format tag is
  `cfrontend/ast`. The repository (`kim-em/lean-c-frontend`) and the CLI
  (`lean-cfront`) keep their names.
