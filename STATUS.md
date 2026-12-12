# Status of lean-c-frontend

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, pinned external preprocessor, header smoke
  test, `docs/INTERFACE.md`)

## Available

- `lean-cfront --print-cpp-command FILE` and `--print-cpp-env`: the exact
  external preprocessor command line and environment
  (`docs/PREPROCESSING.md`). First on `main` in the milestone-1 merge.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.

## Waiting on

- `kim-em/lean-x86-float`: a Lake package with literal conversion and the C
  view (its milestones 6 and 7), needed by milestone 4. Not yet requested:
  the repository has no package yet. A temporary stand-in module is
  allowed until it is ready.
- `kim-em/lean-verified-c-compiler`: the compiler core's skeleton (its
  milestone 1), needed for the milestone-2 integration gate.

## Notes for consumers

- The elaborated AST is not yet defined. `docs/INTERFACE.md` states who
  supplies what across the frontend/core interface.
