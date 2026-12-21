# LeanCFrontend

[![CI](https://github.com/kim-em/lean-c-frontend/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-c-frontend/actions/workflows/ci.yml)
[![Nightly](https://github.com/kim-em/lean-c-frontend/actions/workflows/nightly.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-c-frontend/actions/workflows/nightly.yml)

A C frontend written in Lean 4. It reads C11 and C17 translation units (plus
a documented C23 subset) for Linux on x86-64, and produces a fully typed,
fully elaborated AST for a separate compiler backend. See `PLAN.md` for the
design and `STATUS.md` for progress.

**Status:** milestone 1 (skeleton). The command-line tool runs the pinned
external preprocessor and accepts only translation units that are empty
after preprocessing; the parser arrives in milestone 2.

## Building

Requires [elan](https://github.com/leanprover/elan) (the toolchain is pinned
in `lean-toolchain`) and a host C compiler (`cc`, GCC or Clang), which is
probed for its headers and runs the external preprocessor
(`--cpp=external`; the built-in one is the default). The tests also use
Clang when it is installed.

```bash
lake build                 # library and the lean-cfront executable
.lake/build/bin/lean-cfront --help
```

## Lean toolchain

Pinned in `lean-toolchain`, currently `leanprover/lean4:v4.38.0-rc2`, tracking every Lean release
candidate and stable release. This repository, lean-hardware-float, lean-verified-asm,
lean-verified-c-compiler and Kraken share one toolchain and are bumped together (PLAN.md,
*Ground rules*), one PR per repository, so another repository's `main` may briefly still pin the
previous version. The bumps are kept current by an AI agent, see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## Releases

Release tags start once PLAN.md is essentially complete, meaning its
*Definition of done* is met apart from items recorded as blocked upstream.
Until then there are no tags. From then on, there is a tag for every Lean
stable release and release candidate. Each tag is named after its
toolchain (for example `v4.37.0-rc2`) and points to a commit of `main`
that is pinned to that toolchain in `lean-toolchain` and passes CI. A tag
is made only once this repository's own dependencies have a tag for the
same toolchain. To use the frontend from another Lake project, require the
tag matching your toolchain once one exists, and a commit of `main` until
then. This policy is shared with lean-hardware-float, lean-verified-asm and
lean-verified-c-compiler (lean-c-frontend#35).

## Running

```bash
lean-cfront [options] file.c
lean-cfront -E file.c                    # preprocess only
lean-cfront -                            # read the translation unit from stdin
lean-cfront --print-cpp-command file.c   # the exact preprocessor command
lean-cfront --print-cpp-env              # the probed host environment
lean-cfront --run file.c                 # run it in the interpreter (docs/INTERP.md)
lean-cfront --emit=json -o f.json file.c # the elaborated AST as JSON
lean-cfront --decode-json f.json         # read it back and check its round trip
```

Options: `-I/-D/-U/-include`, `-E`, `-o`, `-std=c11|c17|c23|gnu11|gnu17|gnu23`,
`--target=x86_64-linux|aarch64-linux|x86_64-linux-ldbl64`, `-mlong-double-64` (GCC's option:
`long double` is binary64, the target `x86_64-linux-ldbl64`), `--cpp=internal|external` (default internal), `--cc=CC`,
`--max-preprocessed-size=BYTES`,
`--emit=json|c|summary`, `--diagnostics=text|json`, `-fpermissive`, `-fcommon` (GCC's: external
tentative definitions are common symbols; `docs/INTERFACE.md`, *Tentative definitions*),
`--empty-params-as-void` (a call with arguments of a function defined with `()` is refused, as C23's
`(void)` would; `docs/INTERFACE.md`, *Empty parameter lists*), `-Werror=NAME`, `-Wno-error=NAME`,
`-WNAME` and `-Wno-NAME` (GCC's, for the names `--warning-names` lists; `docs/INTERFACE.md`,
*Warning options*), `--warning-names`, `--capabilities`,
`--no-check`, `-w`, `--reject=CLASS,...` (an elaboration profile:
`docs/INTERFACE.md`, *Elaboration profiles*) and `--elementwise-builtins`
(Clang's `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}`
on `float` and `double`, which `lean.h` uses: `docs/AST.md`, *Builtins*), and `--minimal-math`
(a `<math.h>` with `isnan` and `signbit` alone, on functions that read the bits, with no pragma
and no builtin: `docs/PREPROCESSING.md`, *The frontend's headers*). The exit status is 0 on
success and 1 on errors. From Lean, `LeanCFrontend.elaborate` is the pure
entry point (`docs/INTERFACE.md`, *The Lean API*).
Test aids: `--emit=parse`, `--emit=layout` and `--emit=data` (the syntax
tree, the layout tables and the static data, for the cross-checks),
`--emit=decls` (the declarations, tables and static data, normalised for
the `--emit=c` round trip), and
`--time-phases`, which reports the time of each phase on standard error.
`--run` (with `--fuel N`, `--seed N`, `--max-runs N` and `--max-depth N`)
runs the program in the interpreter and prints the set of permitted
observations; its exit status is described in `docs/INTERP.md`.

## Testing

```bash
scripts/install-tools.sh   # builds Csmith and YARPGen at pinned commits
scripts/test.sh            # the full test suite, as run nightly and before merging
scripts/test.sh --quick    # the quick tier, as run by per-push CI
scripts/test.sh --allow-skips  # the full suite on a machine without every prerequisite
scripts/test.sh --list     # the groups of the full tier (with --quick, of the quick one)
tests/perf/run.sh          # just the performance and scaling tests
scripts/audit.sh           # no sorry, axiom, @[extern] or @[implemented_by]
AUDIT_FULL=1 scripts/audit.sh  # the same, reusing no cached module result
```

The audit reuses, from `.lake/audit-cache/`, the result of every module
whose `.olean` files, transitive imports, toolchain and audit tool are
unchanged since its last check, so its output is that of a full run;
CI runs the full check.

Per-push CI (`.github/workflows/ci.yml`) runs the build, the audit and the
quick tier, and stays fast. The nightly workflow (`nightly.yml`) runs the
full suite, which adds the second target under qemu, the preprocessor
agreement and `--emit=c` corpora, real code (zlib, Lua, SQLite, hiredis,
musl and libc-test, Valkey), performance and scaling, and the wider
Csmith, YARPGen and fuzzing ranges. A red nightly run on main counts as a
red main.

The AArch64 target needs a cross compiler, whose search list and headers
both preprocessors use (and which runs `--cpp=external`):
`lean-cfront --target=aarch64-linux --cc=aarch64-linux-gnu-gcc file.c`.
`tests/aarch64/run.sh` (part of the full `scripts/test.sh`) runs the predefined
macro, header, layout, enum, static data and preprocessor agreement
cross-checks for it against
`aarch64-linux-gnu-gcc`, running the generated probes under
`qemu-aarch64`, and the `--emit=c` round trip of the whole runnable corpus
under `qemu-aarch64` (`tests/aarch64/roundtrip.sh`). It needs `gcc-aarch64-linux-gnu`, `libc6-dev-arm64-cross`,
`binutils-aarch64-linux-gnu` and `qemu-user` (Ubuntu), and is skipped when
they are missing, except in CI. The full `scripts/test.sh` fails on such a
skip (of the cross toolchain, `tclsh` for Valkey's Tcl tests, or the
real-code cache), with a `SKIPPED required:` summary, unless it is given
`--allow-skips`. With Docker, an Ubuntu 26.04 image with
those packages and `python3` can run it on the host-built tree:
`docker run --rm -v $PWD:$PWD -w $PWD IMAGE tests/aarch64/run.sh`.

`tests/ldbl64/run.sh` checks the target `x86_64-linux-ldbl64` against
`gcc -mlong-double-64` (predefined macros, `<float.h>`, layout, static
data, the interpreter, the `--emit=c` round trip and JSON).

Third-party tools and test inputs are fetched at test time, never committed;
see `tests/THIRD_PARTY.md`.

The performance tests divide each phase's time by that of a fixed
calibration workload (shaped like the frontend's own work) and compare the
result with `tests/perf/baseline.json`. The baseline is CI's (the nightly workflow's): each run
prints on a `measured:` line the measurements its verdict used (after
any re-measuring), and after a deliberate change
in speed `python3 tests/perf/scaling.py --from-logs tests/perf/baseline.json
LOG...` takes the largest value of each phase over the nightly logs given (`gh
run view RUN --log > LOG`, for several runs of the same commit). With
`--shape=NAME` it replaces only the shapes NAME and NAME [json] and keeps
the others' values.

## Documentation

- `docs/PREPROCESSING.md`: the built-in and the external preprocessor, the
  external command line and the predefined macros.
- `docs/AST.md`: the elaborated AST and its JSON encoding, with the JSON
  Schema `docs/ast.schema.json`.
- `docs/INTERFACE.md`: the contract with the compiler core, and the JSON
  form of diagnostics (`docs/diagnostics.schema.json`).

## Licence

Apache-2.0; see `LICENSE` and `NOTICE`.
