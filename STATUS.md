# Status of CFrontend

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

- 1 (skeleton, CI, CLI stub, pinned external preprocessor, header smoke
  test, `docs/INTERFACE.md`)
- 3 (target, types, declarations, linkage, inline semantics and layout;
  the layout proofs; the layout and enum cross-checks)
- 11 (the built-in preprocessor, including `#embed`; it agrees with the
  external one on the whole corpus, the headers and the real code, and is
  the default)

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
- Milestones 4 and 5 (in part) and 8: function bodies. Expressions with
  explicit conversions and sequencing, constant evaluation, statements,
  both initialiser forms, K&R parameters, compound literals, statement
  expressions and builtins; static data (`--emit=data`, cross-checked
  against GCC); the C17 defect resolutions and the C23 subset, including
  `constexpr` (`docs/DIALECTS.md`). `--time-phases` and the scaling tests
  (`tests/perf`). zlib, Lua, SQLite and c-testsuite elaborate
  (`tests/realcode`). The `WellTyped` judgement
  (`CFrontend/Check/WellTyped.lean`), the checker and its soundness proof
  (`CFrontend/Check/Soundness.lean`); `lean-cfront` runs the checker on
  every output unless `--no-check`. Still to come for milestones 4 and 5:
  `--emit=c`; cross-translation-unit tests and idempotence. Float literals are converted exactly with rationals until
  `lean-x86-float`'s conversion is available.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.
- Milestone 12 (in part): the second target, `--target=aarch64-linux`
  (`Target.aarch64_linux`: AAPCS64, LP64, glibc; plain `char` and
  `wchar_t` unsigned, `long double` binary128, the 32-byte AAPCS64
  `va_list` structure, AAPCS64 bit-field alignment rules), preprocessed
  with a cross compiler (`--cc=aarch64-linux-gnu-gcc`). Its predefined
  macros, headers, layouts, enums and static data are cross-checked
  against `aarch64-linux-gnu-gcc` 15 (`tests/aarch64/run.sh`, in CI),
  which also runs the preprocessor agreement test for it: the built-in
  preprocessor (the default for both targets) takes the cross compiler's
  search list and agrees with it. Still to come: the `--emit=c` round trip under `qemu-aarch64` (PLAN.md,
  Testing 13), once `--emit=c` is available.

- Milestone 11: the built-in preprocessor (`--cpp=internal`, now the
  default; `--cpp=external` runs the host's `cc -E` as before). Translation
  phases 1 to 4 in Lean (`CFrontend/Preprocess/Internal*`), with exact
  columns and macro-expansion chains carried through parsing and
  elaboration into diagnostics (as notes, also in `--diagnostics=json`),
  and the token-level interface `InternalCpp.preprocessTokens`.
  `tests/cpp/agree.sh` compares the two preprocessors
  (`docs/PREPROCESSING.md`, *The agreement test*).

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

- The built-in preprocessor is the default (milestone 11). With it,
  `__has_attribute` and `__has_c_attribute` describe this frontend, not the
  host compiler (with `--cpp=external` they describe the host), so code
  that tests an attribute the frontend ignores takes its portable path: of
  the real code, only SQLite's `__has_attribute(fallthrough)` is affected,
  and it elaborates to the same program either way. Columns in diagnostics
  and AST locations are exact (with `--cpp=external` they are columns in the
  preprocessed text), and diagnostics at tokens produced by macro
  replacement have "in expansion of macro" notes.
  `Frontend.preprocessFull` and `Frontend.lexPreprocessed` give library
  callers the same provenance.

- The program's `target` may now be `aarch64-linux`. A core that targets
  x86-64 only must refuse such a program (`docs/INTERFACE.md`).
- A bit-field's storage unit (which a volatile access reads and writes)
  is its declared type's only when the composite's alignment is at least
  that type's; in a packed composite it is otherwise the bytes that hold
  the field, as GCC accesses them. On AArch64 a `va_list` operand that is
  an rvalue is the address of a fresh automatic object (a `compoundLit`)
  holding it (`docs/AST.md`, *Builtins*).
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
- `tests/perf` now measures the preprocessing phase (the built-in
  preprocessor's, which includes the host probe) and has two preprocessor
  shapes, `macro-chain` and `macro-argument`. Their baselines, and those
  of the phases that the development host measures and the stored
  baselines lack (the lex phase of arithmetic chains and shared types,
  the check phase of case ranges and member-by-member initialisers, the
  parse phase of `macro-argument`), are estimates as below: the larger of
  two runs on a development host, scaled by the shape's median ratio of
  stored baselines to that host's measurements (the median over all
  shapes, 0.59, for the two new ones).
- Since the review of the checker (PR #12): each C name with linkage is
  its own entity, even when `__asm__` labels give two of them one symbol.
  Entities sharing a symbol are merged at the end of the translation unit
  into one owner (the definition, else the first declaration), whose
  attributes are merged; references through the others name the owner,
  through `*(T *)&x` when their types are incompatible. Two definitions of
  one symbol are `decl.redefinition`, an object and a function sharing one
  `decl.redeclared`. New diagnostics: `expr.void-argument` (a `void`
  argument to a variadic or unprototyped function), and
  `expr.pointer-arith` for subtracting pointers to an incomplete type on
  either side. Reads of C23 named constants of integer and `nullptr_t`
  type are `intConst` nodes. The `WellTyped` judgement now also requires:
  typedefs that resolve, composites that do not contain themselves by
  value, locals and labels bound once across the whole function, string
  initialisers only for character (and `wchar_t`, `char16_t`, `char32_t`)
  element kinds, no access to zero-width bit-fields, and parameter types
  of a definition compatible (not identical) with the prototype's.
- The scaling tests' baselines for the newer shapes (case ranges,
  member-by-member initialisers, jumps, shared composite types, arithmetic
  chains, const chains, and the preprocessing phase and shapes above) are estimates from a development host, scaled to
  the CI runner by the ratio of the stored baselines to that host's
  measurements; CI's measurements should replace them
  (`tests/perf/scaling.py --update`). A measurable phase without a
  baseline now fails the check (in CI).
- Open follow-up from the review of the checker: named pointer
  initialisers (C23 `constexpr int *q2 = q1;` chains) are re-evaluated at
  each use, and `constInit` scans the global table for each lookup, so a
  chain of n such declarations costs about n^3 steps to check (31 s at
  4000). Indexing the globals and memoizing verified values means
  threading a lookup table through the specification's evaluators
  (`ptrVal`, `scalarWrites`, `typedWrites`, `InitAgrees`) or a parallel
  checker evaluator with an equivalence proof; deferred as a redesign.
  Such chains do not occur in the real-code corpus.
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
- `__int128` and `unsigned __int128` (and `__int128_t`, `__uint128_t`) are
  full integer types on both targets, as in GCC (`IntKind.int128`,
  `.uint128`), so `__SIZEOF_INT128__` is predefined.
- `SrcPos` has a fourth field, `offset` (the token's offset in the lexed
  text, default 0): an anonymous constructor `⟨file, line, col⟩` needs
  `⟨file, line, col, 0⟩`.
- Open follow-ups from the second milestone-3 review:
  - `aligned` on a typedef or at a pointer declarator (including C23
    `int * [[gnu::aligned(16)]] p`) is still rejected with
    `unsupported.attribute`. Honouring it needs an alignment that travels
    with `QualType` (kept through qualification and typedef names, ignored
    by compatibility) and is used by every layout query; that is a type
    representation change, deferred rather than made under time pressure.
  - The layout cross-check still takes untagged composites reached only as
    members, and untagged enums, from their containing types: they get no
    size and alignment probes of their own. Probing them needs the dump to
    give them a probeable type name.
  - The bit-field storage-unit probe still trusts the dump's `inunion`
    flag and checks units only against ordinary members, so a unit
    expanded across a zero-width separator into another run is not caught.
    Checking it needs union membership and neighbouring runs derived from
    the DWARF rather than from the dump.
