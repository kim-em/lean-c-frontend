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
  round trip (milestone 2, apart from its integration gate). These emits
  check syntax only: rules applied during elaboration, such as the
  rejection of inline `asm` statements before milestone 13, are not.
- Milestone 3: the elaborator for types, declarations, scopes, linkage,
  inline semantics, enums, integer constant expressions and layout.
  `lean-cfront --emit=summary FILE` lists the declarations and
  `--emit=layout FILE` the composite layouts and enum types. The type and
  program AST (`LeanCFrontend.Ast`) is documented in `docs/AST.md`; it is
  not yet stable, and expressions and statements arrive in milestones 4
  and 5.
- Milestones 4 and 5 (in part) and 8: function bodies. Expressions with
  explicit conversions and sequencing, constant evaluation, statements,
  both initialiser forms, K&R parameters, compound literals, statement
  expressions and builtins; static data (`--emit=data`, cross-checked
  against GCC); the C17 defect resolutions and the C23 subset, including
  `constexpr` (`docs/DIALECTS.md`). `--time-phases` and the scaling tests
  (`tests/perf`). zlib, Lua, SQLite and c-testsuite elaborate
  (`tests/realcode`). Still to come for milestones 4 and 5: `WellTyped`,
  the checker and its proof; `--emit=c`; cross-translation-unit tests and
  idempotence. Float literals are converted exactly with rationals until
  `lean-x86-float`'s conversion is available.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.
- Milestone 12 (in part): the second target, `--target=aarch64-linux`
  (`Target.aarch64_linux`: AAPCS64, LP64, glibc; plain `char` and
  `wchar_t` unsigned, `long double` binary128, the 32-byte AAPCS64
  `va_list` structure, AAPCS64 bit-field alignment rules), preprocessed
  with a cross compiler (`--cc=aarch64-linux-gnu-gcc`). Its predefined
  macros, headers, layouts, enums and static data are cross-checked
  against `aarch64-linux-gnu-gcc` 15 (`tests/aarch64/run.sh`, in CI).
  Still to come: the `--emit=c` round trip under `qemu-aarch64` (PLAN.md,
  Testing 13), once `--emit=c` is available.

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

- The program's `target` may now be `aarch64-linux`. A core that targets
  x86-64 only must refuse such a program (`docs/INTERFACE.md`).
- `IntKind` has two new kinds, `int128` and `uint128`: GCC's `__int128`
  and `unsigned __int128` (`__int128_t`, `__uint128_t`), full integer types
  of rank above `long long` (16 bytes, aligned to 16 on both targets;
  `docs/AST.md`, *`__int128`*). Every integer node may now be at width 128
  (`ArithKind.signed 128`, `unsigned 128`, conversions to and from 128-bit
  kinds, bit-fields of up to 128 bits in 16-byte storage units), and a
  static data item may be `int 16 value`. A decimal constant beyond `long
  long` (such as `9223372036854775808`) now has type `__int128`, as in GCC
  (it was `unsigned long long`). `__SIZEOF_INT128__` is predefined.
- The layout of a zero-width bit-field with an explicit alignment changed
  (it now moves the next member to that alignment, as GCC does).
- The elaborated AST covers types, composites, enums, globals, functions
  with their bodies, and static data (`docs/AST.md`). It is not yet
  stable. `docs/INTERFACE.md` states who supplies what across
  the frontend/core interface.
- Since the milestone-4 review: references to globals and functions name
  their final symbol, after any later `__asm__` label; a GNU range
  initialiser is evaluated once, through a temporary (`docs/AST.md`,
  *Initialisers*); an initialised array of more than 2^24 elements is
  rejected (`unsupported.init-size`); `--emit=data` gives each object's
  defined-bit mask; a statement expression that is only an lvalue is an
  lvalue. A typedef with `aligned` that shares its anonymous structure with
  other declarators is rejected (`unsupported.attribute`).
- The scaling tests have new shapes (case ranges, member-by-member
  initialisers, jumps past initialisations, shared composite types,
  arithmetic chains) with no stored baseline yet; CI's measurements should
  be recorded with `tests/perf/scaling.py --update`.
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
