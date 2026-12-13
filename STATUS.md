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
  cross-translation-unit tests and idempotence. Float literals are converted exactly with rationals until
  `lean-x86-float`'s conversion is available.
- `lean-cfront --run FILE`: the interpreter (`CFrontend.Interp`,
  milestone 6), with UB detection, the exploration of unspecified orders,
  a libc model and the constant-folding property test
  (`--emit=constfold-check`); documented in `docs/INTERP.md`. Floating
  point uses a temporary stand-in (`CFrontend/Float/Arith.lean`) until
  `lean-x86-float` provides its C view.
- `docs/INTERFACE.md`: who supplies what across the frontend/core
  interface, and the two-translation-unit fixture.
- `lean-cfront --emit=json FILE`: the elaborated AST as versioned JSON
  (`"format":"cfrontend/ast","version":1`, milestone 7), with interned
  types and a files table; documented in `docs/AST.md` with the schema
  `docs/ast.schema.json`. `--decode-json FILE` (or `-` for standard input)
  reads it back with a strict decoder, checks the round trip and runs the
  checker. The Lean API is `CFrontend.Ast.JsonCodec` (`encodeChecked`,
  `decode`). A program nested deeper than the decoder's limit (10000) is
  refused when encoding (`unsupported.json-depth`).
- `lean-cfront --diagnostics=json`: diagnostics as JSON lines
  (`"format":"cfrontend/diagnostic","version":1`), documented in
  `docs/INTERFACE.md` with the schema `docs/diagnostics.schema.json`.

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
  arithmetic chains, typedef chains). Their stored baselines were measured
  on a development host, not a CI runner, and should be re-recorded from
  CI with `tests/perf/scaling.py --update`; a measured shape with no stored
  baseline now fails the test.
- The checker's time is quadratic on a long chain of typedefs that each
  refer to the last (the `typedef-chain` scaling shape), so that shape
  measures JSON serialisation only. This is a milestone-4 follow-up.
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
