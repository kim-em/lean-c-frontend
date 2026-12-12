# Status of lean-c-frontend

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
  round trip (milestone 2, apart from its integration gate).
- Milestone 3: the elaborator for types, declarations, scopes, linkage,
  inline semantics, enums, integer constant expressions and layout.
  `lean-cfront --emit=summary FILE` lists the declarations and
  `--emit=layout FILE` the composite layouts and enum types. The type and
  program AST (`LeanCFrontend.Ast`) is documented in `docs/AST.md`; it is
  not yet stable, and expressions and statements arrive in milestones 4
  and 5.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.

## Waiting on

- `kim-em/lean-x86-float`: a Lake package with literal conversion and the C
  view (its milestones 6 and 7), needed by milestone 4. Not yet requested:
  the repository has no package yet. A temporary stand-in module is
  allowed until it is ready.
- `kim-em/lean-verified-c-compiler`: the compiler core's skeleton (its
  milestone 1), needed for the milestone-2 integration gate. Milestone 2
  is otherwise done; it is listed as complete once the gate passes.

## Notes for consumers

- Milestone 9 (threads and atomics, on branch `m9-atomics`): a new type
  constructor `CType.atomic base size align` (the `_Atomic` qualifier is not
  in `Quals`), new expression nodes `atomicLoad`, `atomicStore`,
  `atomicExchange`, `atomicRMW`, `atomicCompareExchange`, `atomicFence` and
  `atomicSignalFence` with `MemOrder`s, and `GlobalVar.threadLocal` now set
  (with `tlsModel` only on thread-local objects). Every read or write of an
  atomic object is one of these nodes, never a `conv lvalue` or `assign`;
  objects that are not lock-free are accessed through calls of the generic
  `libatomic` functions, which appear in `functions`. `__STDC_NO_ATOMICS__`
  and `__STDC_NO_THREADS__` are no longer defined. `--emit=summary` lists
  each function's atomic operations and marks thread-local objects;
  `--emit=data` gives thread-local objects the kinds `tls-data` and
  `tls-zero`. See `docs/AST.md` (*Atomic types*, *Atomic operations*).

- The elaborated AST covers types, composites, enums, globals and function
  declarations (`docs/AST.md`); expressions, statements and initialisers
  are still to come. `docs/INTERFACE.md` states who supplies what across
  the frontend/core interface.
