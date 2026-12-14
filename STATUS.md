# Status of CFrontend

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

A milestone here is complete when its frontend-side tests pass: GCC, the
interpreter and the `--emit=c` round trip (PLAN.md, *Integration with the
compiler core*). Tests through the core are `lean-verified-c-compiler`'s.

- 1 (skeleton, CI, CLI stub, pinned external preprocessor, header smoke
  test, `docs/INTERFACE.md`)
- 2 (the lexer and parser for the accepted C17 grammar and GNU extensions,
  with positions and the parser round trip; the robustness fuzzing harness;
  the two-translation-unit integration fixtures with their hand-built ASTs,
  `CFrontend.Integration.Fixture`, and expected observations,
  `tests/integration`: stages for milestones 2, 9, 10 and 13)
- 3 (target, types, declarations, linkage, inline semantics and layout;
  the layout proofs; the layout and enum cross-checks)
- 8 (the C17 defect resolutions documented and tested, and the C23 subset
  apart from `#embed`, each feature tested in its dialect and rejected in
  earlier ones, `docs/DIALECTS.md`)
- 11 (the built-in preprocessor, including `#embed`; it agrees with the
  external one on the whole corpus, the headers and the real code, and is
  the default)
- 12 (`Target.aarch64_linux`, with its cross-checks against
  `aarch64-linux-gnu-gcc` under `qemu-aarch64`: predefined macros, headers,
  layout, enums and static data, and the `--emit=c` round trip of the
  whole runnable corpus and the multi-file programs, with the layout and
  static data cross-checks on every program and output;
  `tests/aarch64/run.sh`)

Not yet complete, and what remains for each:

- 4 (expressions): float literal conversion through `lean-hardware-float`
  (its literal conversion and C view are available), replacing the
  stand-in `CFrontend/Float/Literal.lean`,
  and the float literal theorem reusing its rounding theorems (PLAN.md,
  Ground rules and *Proofs: Float literals*). Bit-fields of type `long`
  wider than 32 bits promote to their declared type, where GCC computes at
  the field's width, so such arithmetic gives other results than GCC's
  (*Notes for consumers*; PLAN.md, *Accepted language*: bit-fields of
  every integer type).
- 5 (statements, functions and initialisers): the hand-written corpus
  must have every diagnostic as a must-fail test (PLAN.md, Testing 2):
  about 100 of the diagnostic identifiers in `CFrontend/` are named by no
  test. (The cross-translation-unit tests, Testing 5, and the normalised
  comparison of function bodies, Testing 6, are done.)
- 6 (semantics): the constant-folding theorem (`constFold`,
  `CFrontend/Interp/ConstFoldProof.lean`) does not cover integer constant
  expressions that read a `constexpr` bit-field member (`docs/INTERP.md`:
  `--emit=constfold-check` checks them, the proof does not); and floating
  point in the interpreter must go through `lean-hardware-float`'s C view
  instead of the stand-in `CFrontend/Float/Arith.lean` (PLAN.md,
  *Semantics*: floating point).
- 7 (interfaces and real code; PLAN.md, Testing 9 and 11): SQLite, Lua,
  zlib and c-testsuite elaborate, pass the checker and the JSON round trip,
  but their own tests do not yet run through the `--emit=c` round trip (the
  SQLite smoke query, Lua's suite in the basic mode, zlib's example and
  minigzip, the c-testsuite programs' expected output); musl (every file of
  `src/` with its own headers, exclusions listed, the `--emit=c` output
  built into a static library with GCC and run against `libc-test`) and
  Valkey (or Redis 7.2.x, or curl) are not in `tests/realcode`; the
  c-testsuite exclusions 00162 and 00207 (variable length arrays, now
  supported) are stale; and the performance targets fail in CI
  (Testing 11).
- 9 (threads and atomics): the forms still rejected (*Notes for
  consumers*): `x++` and `x op= v` on an atomic object that is not
  lock-free (`_Atomic unsigned __int128`, `unsupported.atomic-rmw`; PLAN.md,
  *Expressions*: plain operations on `_Atomic` objects) and the fetch
  builtins on such objects (`unsupported.atomic-object`); side-effecting
  run-time memory orders of the read-modify-write, flag and fence
  operations (`unsupported.atomic-order`); and `_Atomic` of a type that is
  still incomplete (`unsupported.atomic-incomplete`). The two-thread test
  programs, with their expected observations, are
  `tests/emitc/progs/threads_tls.c` and `threads_pthread.c`; thread-local
  objects across translation units are in `tests/integration/fixture-m9`.
- 10 (variably modified types; PLAN.md, *Accepted language*: every
  variably modified type): the forms still rejected (`docs/AST.md`,
  *Variably modified types*): a block-scope `static` pointer to a VLA
  whose declaration sets no bounds of its own, such as `typedef int
  Row[n]; static Row *p;`, or whose type is not a pointer to a
  one-dimensional VLA (`unsupported.vla-static`, which GCC accepts);
  old-style (K&R) definitions with variably modified parameters
  (`unsupported.vla-knr`); a VLA type in a size expression of a parameter's
  declarator, `int (*a)[sizeof (int[n])]` (`unsupported.vla`); `va_arg` of
  a variably modified type; and `++`, `--`, `+=` and `-=` on a variably
  modified pointer that is not a named object, and atomic arithmetic on a
  pointer to a VLA (`unsupported.vla-pointer-update`).
- 13 (inline assembly; PLAN.md, *Statements: Inline assembly*, the
  documented subset): symbolic immediates, `"i"(&g)` and `"i"("str")`,
  which GCC accepts on x86-64 (`unsupported.asm-immediate`); `%` followed
  by punctuation in a template (`%=` and the target's punctuation
  operands, `unsupported.asm-template`); and the other forms within the
  subset still rejected (*Available*, milestone 13): an output allowing a
  register and memory of a type that does not fit a register (`"=rm"` of a
  structure, `unsupported.asm-operand`), an immediate among an output's
  places (`"=ri"`, `unsupported.asm-constraint`), clobbers that take every
  register an operand allows when it allows other places too
  (`unsupported.asm-clobber-conflict`), and template bytes that are not
  UTF-8 (`unsupported.asm-string`). The test programs for the core's
  inline-asm slice are `tests/emitc/progs/asm_x86.c`,
  `tests/asm/x86_64-linux/*.c` and `tests/integration/fixture-m13`.
- 14 (complex arithmetic): atomic complex objects, a complex compound
  assignment to an atomic real object, and static products and quotients
  whose parts add infinities of opposite signs, all rejected for now
  (PLAN.md, *Accepted language* and milestone 14: static initialisers;
  see *Available*).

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
  every output unless `--no-check`. `--emit=c` (milestone 5) and its round
  trip (`tests/emitc/run.sh`): the corpus runs identically after the round
  trip; the output elaborates again to the same declarations, tables,
  static data and function bodies, under the normalisation of
  `docs/AST.md` (`--emit=decls`, which lists the bodies with their locals,
  initialisation steps and casts normalised); the layout (with bit probes)
  and static data cross-checks pass on the corpus and on the output; the
  output is a fixed point after one iteration, and the same with either
  preprocessor; all of it also for `aarch64-linux` under `qemu-aarch64`
  (`tests/aarch64/run.sh`). Cross-translation-unit tests
  (`tests/emitc/multi`, 31 multi-file programs: shared declarations,
  tentative definitions, `extern` objects of incomplete type, C99 and GNU
  inline semantics, static locals, enums and typedefs, function pointers,
  thread-local objects (also in two threads), weak symbols and aliases,
  forward-declared and untagged types, and more): each file is checked as above, and the originals linked, the
  outputs linked, and the interpreter on the linked units (`lean-cfront
  --run FILES`, `docs/INTERP.md`) behave the same. Float literals are
  converted exactly with rationals until `lean-hardware-float`'s conversion is
  available.
- `lean-cfront --run FILE...`: the interpreter (`CFrontend.Interp`,
  milestone 6), with UB detection, the exploration of unspecified orders,
  a libc model, the linking of several translation units
  (`CFrontend/Link.lean`), the constant-folding property test
  (`--emit=constfold-check`) and the constant-folding theorem
  (`CFrontend/Interp/ConstFoldProof.lean`, `constFold`); documented in
  `docs/INTERP.md`. The proof
  that merging zero runs preserves the bytes and size of a flattened
  initialiser (`CFrontend/Interp/FlatInit.lean`). Differential tests on
  hand-written programs (`tests/interp`, with the `--emit=c` round trip)
  and on Csmith and YARPGen programs (`tests/generators/interp.sh`). Floating
  point uses a temporary stand-in (`CFrontend/Float/Arith.lean`) until
  `lean-hardware-float` provides its C view.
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
  search list and agrees with it, and runs the `--emit=c` round trip of
  the corpus and the cross-translation-unit programs under
  `qemu-aarch64` (PLAN.md, Testing 13).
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

- Milestone 11: the built-in preprocessor (`--cpp=internal`, now the
  default; `--cpp=external` runs the host's `cc -E` as before). Translation
  phases 1 to 4 in Lean (`CFrontend/Preprocess/Internal*`), with exact
  columns and macro-expansion chains carried through parsing and
  elaboration into diagnostics (as notes, also in `--diagnostics=json`),
  and the token-level interface `InternalCpp.preprocessTokens`.
  `tests/cpp/agree.sh` compares the two preprocessors
  (`docs/PREPROCESSING.md`, *The agreement test*).

- Milestone 14 (in part): complex arithmetic. `float _Complex` and
  `double _Complex` (and `long double _Complex` declarations), GNU
  imaginary constants, `__real__`, `__imag__` and `__builtin_complex`,
  conversions, the mixed real/complex operations, GCC's multiplication and
  division (infinities and NaNs as GCC 13 and 15 compute them at `-O0`, on
  x86-64 and, with fused multiply-adds for `double _Complex` division,
  AArch64), equality, constant folding and static initialisers, in the
  AST, `WellTyped`, the checker and its proof, the interpreter, `--emit=c`
  and JSON; `<complex.h>` elaborates (with C11's `CMPLX`), and the own
  `<tgmath.h>` has its complex half. `__STDC_NO_COMPLEX__` is no longer
  defined. Still to come: calls and returns of complex values through the
  core (see *Waiting on*), and these parts of milestone 14, each rejected
  with `unsupported.complex` or `unsupported.complex-constant` for now:
  - atomic complex objects (`_Atomic double _Complex`): their layout,
    lock-free and `libatomic` accesses, and read-modify-write compound
    assignment, in the elaborator, `WellTyped`, the interpreter and
    `--emit=c`;
  - a complex compound assignment to an atomic real object
    (`_Atomic double x; x += 2.0i;`, an atomic read-modify-write that
    stores the real part): `WellTyped`'s read-modify-write rule has no
    complex kinds yet;
  - a static product or quotient one of whose parts adds infinities of
    opposite signs while the other part is not a NaN (`(-∞ + 3i)(∞ + i)`):
    GCC's result is sometimes the first infinity rather than a NaN, and
    black-box tests have not established when (`docs/AST.md`, *Static and
    thread storage*). Every other static complex product and quotient,
    with infinite or NaN parts or by zero, folds as GCC folds it.

- Milestone 10: variably modified types. Variable length arrays,
  pointers to them, VLA typedefs and parameters (`[*]` in prototypes),
  runtime `sizeof`, and freeing on every exit from their scope, through
  every layer: the AST (`docs/AST.md`, *Variably modified types*), the
  `WellTyped` judgement, checker and soundness proof (the scopes of
  variably modified declarations, jumps into them rejected, frees on every
  jump and at the end of each body, canonical runtime size expressions),
  the interpreter (with UB detection for non-positive and too large sizes
  and for use after the end of an array's lifetime), `--emit=c` and its
  round trip, the JSON encoding (version 1, extended) and `--emit=summary`
  (variably modified parameters and VLAs per function).
  `__STDC_NO_VLA__` is no longer defined.
- Milestone 13 (apart from the differential tests through the core): GNU
  `asm` statements. Basic and extended `asm` and file-scope `asm`
  (`Program.fileAsms`) become `Stmt.asm` nodes, with outputs (`=`/`+`,
  early clobber), inputs, named operands, clobbers and the `volatile`
  flag, and constraints parsed into a structured form (`CFrontend/Asm.lean`:
  register classes `r q a b c d S D x`, `m`, `i`, `n`, matching `0`–`9`,
  `&`) and checked per target (`Target.asm`: x86-64 has all the classes,
  AArch64 `r` and `x`; the clobber names of each). Constraints outside the
  subset, `asm goto` and the other restrictions are diagnosed
  (`docs/AST.md`, *Inline assembly*). `WellTyped` (`AsmOK`), the checker
  and its soundness proof cover them; the interpreter reports
  `unsupported asm` when it executes one; `--emit=c`, `--emit=summary` and
  JSON print them. Tests: `tests/elab` (ok and fail fixtures),
  `tests/emitc/progs/asm_x86.c` (the full `--emit=c` round trip),
  `tests/asm/run.sh` (programs that execute their asm, original against
  round trip, for x86-64 on the host and for AArch64 under qemu from
  `tests/aarch64/run.sh`, and target-specific diagnostics), and
  `tests/CFrontendTests/Asm.lean`.
  Not supported, with explicit diagnostics: symbolic immediates
  (`"i"(&g)`, `"i"("str")`, which GCC accepts on x86-64:
  `unsupported.asm-immediate`; they need an address-constant operand form
  in the AST and `AsmOK`), an output allowing a register and memory whose
  type does not fit a register (`"=rm"` of a structure:
  `unsupported.asm-operand`), an immediate among an output's places
  (`"=ri"`: `unsupported.asm-constraint`), clobbers that take every
  register of an operand allowing other places too (`unsupported.asm-clobber-conflict`),
  `%` and punctuation in a template (`unsupported.asm-template`), template
  bytes that are not UTF-8 (`unsupported.asm-string`), `asm goto`, and
  `asm` labels on block-scope register variables. `--emit=c` keeps
  file-scope `asm` in order with the function definitions, but not with
  object definitions: one that relies on running in the section of the
  object defined before it is not reproduced (`docs/AST.md`). A `register` object as a
  memory operand is rejected by the elaborator only (the AST does not
  record `register`).

- The Lean API (#38): `CFrontend.elaborate env source`, a pure function
  from a source text and an explicit environment (`CFrontend.Env`: target,
  dialect, profile, `-D`/`-U`, `-include`, search list, header files,
  `__DATE__`/`__TIME__`) to a checked `Ast.Program` with its warnings, or
  the diagnostics; `elaborateIO`, which reads missing headers from the
  disk on demand and returns the environment with them, so that
  `elaborate` reproduces the result; `Env.probe` (and
  `ExternalCpp.CheckedEnv.toEnv`), the environment `lean-cfront` uses; the
  constructors `Env.x86_64LinuxGlibc` and `Env.aarch64LinuxGlibc`, which
  probe nothing; `elaborateOpts opts source`, the `Options`-based form
  (built-in preprocessor only; `cpp.external-unavailable` for
  `cpp := .external`); and the environment's JSON form (`Env.toJson`,
  `Env.ofJson`, `"format":"cfrontend/env","version":1`), which refuses to
  write a target that is not built in. Documented in
  `docs/INTERFACE.md`, *The Lean API*; tests in
  `tests/CFrontendTests/Api.lean`.
- Elaboration profiles (#40): `lean-cfront --reject=CLASS,...` and
  `Options.profile`/`Env.profile` reject statement expressions,
  unstructured `switch` labels, variably modified types, atomics,
  thread-local storage, complex types, `__int128`, `long double` values,
  `_BitInt` and `__builtin_memcpy` with a non-constant size, each with a
  `profile.CLASS` error, and set `__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__`,
  `__STDC_NO_COMPLEX__` (with `__GCC_IEC_559_COMPLEX` 0) and (by its absence) `__SIZEOF_INT128__` for both
  preprocessors. Documented in `docs/INTERFACE.md`, *Elaboration
  profiles*; tests in `tests/profile/run.sh` and
  `tests/CFrontendTests/Api.lean`.
- No access to the floating-point environment (#49): `#pragma STDC
  FENV_ACCESS ON` (any on-off switch other than `OFF` or `DEFAULT`) and
  C23's `#pragma STDC FENV_ROUND` with a direction other than
  `FE_TONEAREST` or `FE_DYNAMIC` are `unsupported.pragma` errors, in every
  dialect and position and with both preprocessors, so every accepted
  program rounds to nearest (`docs/PREPROCESSING.md`, `<float.h>`). Tests
  in `tests/elab/fail/pragma-fenv-*.c`, `tests/elab/ok/pragma-stdc.c` and
  `tests/cli/run.sh` (both preprocessors).
- No Annex F claim under a profile (#50): `--reject=annex-f`
  (`ProfileFeature.annexF`, also in `--reject=all`) rejects no construct;
  it leaves `__STDC_IEC_559__` undefined and sets `__GCC_IEC_559` and
  `__GCC_IEC_559_COMPLEX` to 0, for both preprocessors, so that glibc's
  `stdc-predef.h` claims neither Annex F nor Annex G either (in C23, nor
  `__STDC_IEC_60559_BFP__` or `__STDC_IEC_60559_COMPLEX__`). Without it the
  GCC-compatible macros are kept. Documented in `docs/INTERFACE.md`,
  *Elaboration profiles*, and `docs/PREPROCESSING.md`, *Library
  conformance*; tests in `tests/profile/run.sh` and
  `tests/CFrontendTests/Api.lean`.
- GNU compatibility (#45):
  - `aligned` on a typedef of any complete type, and at a pointer
    declarator, as in GCC: the type keeps its size and gets the alignment
    (`Quals.align`; `docs/AST.md`, *Types*: aligned types), which objects,
    members, bit-fields, parameters, compound literals and arrays of an
    aligned array type take; an array of an element whose alignment
    exceeds or does not divide its size is an error
    (`decl.array-alignment`). Which `aligned` counts, and redefinitions,
    follow GCC 11 (`docs/AST.md`, *Types*); compatibility, in the
    elaborator, the checker (`Compatible`, `compatB`) and the
    interpreter, ignores the alignment at every level. Not supported:
    lowering an alignment below the type's own (`unsupported.attribute`). Tests in
    `tests/elab/ok/typedef-aligned.c` and `typedef-aligned-review.c`, `tests/elab/fail/array-aligned-*.c`
    and `attr-aligned-*.c`, `tests/layout/aligned_scalar_typedef.c` and
    `tests/emitc/progs/typedef_aligned_scalar.c`.
  - Under `-fpermissive`, a character array initialised from a string
    literal longer than the array (its terminating null aside) is a warning
    and the string is truncated, as GCC does by default
    (`init.string-too-long`; otherwise an error, as before; PLAN.md,
    *Diagnostics*).
  - Under `-fpermissive`, K&R implicit `int` (`decl.implicit-int`) is a
    warning, as in GCC 13 and earlier (GCC 14 made it an error unless
    `-fpermissive`).
  - The C99 dialects `-std=c99` and `-std=gnu99` (also `c9x`,
    `iso9899:1999`, `iso9899:199x`, `gnu9x`): `__STDC_VERSION__` is
    `199901L`; the C11 keywords are accepted as GCC accepts them in C99, in
    `gnu99` and, in `c99`, under `__extension__` or in system headers
    (otherwise `dialect.c11-keyword`), and so are anonymous members and
    typedef redefinitions (`dialect.c11-anonymous-member`,
    `dialect.c11-typedef-redefinition`); in `c99` the `u`, `U` and `u8`
    prefixes are not string or character prefixes and `__STDC_UTF_16__`
    and `__STDC_UTF_32__` are not predefined (`docs/DIALECTS.md`; a Clang
    host preprocesses `gnu99` as `gnu11`, so both preprocessors read
    `u"x"` alike). The
    `--emit=c` output for `c99` puts `__extension__` on the C11 forms.

- `const.overflow` (a constant expression whose folding overflowed,
  C17 6.6p4) is reported even where the constant comes from a system
  header; other warnings in system headers are still not reported
  (lean-c-frontend#20).

## Waiting on

Nothing: no milestone of this repository waits for another repository
(PLAN.md, *Integration with the compiler core*).

For information, what `lean-verified-c-compiler` will run under its own
milestones, from the test programs and expected observations supplied
here:

- the integration fixtures (`tests/integration`, `docs/INTERFACE.md`,
  *Integration fixture*), through the core's skeleton (its milestone 1;
  kim-em/lean-verified-c-compiler#4);
- the inline-assembly programs `tests/emitc/progs/asm_x86.c` and
  `tests/asm/x86_64-linux/*.c`, through its inline-asm slice
  (kim-em/lean-verified-c-compiler#23);
- the calls and returns of complex values (`tests/interp/progs/complex_*.c`),
  through its complex slice, with the profile entry for complex `*` and `/`
  (`docs/INTERP.md`, *Complex multiplication and division*) to be added to
  its `docs/PROFILE.md` (issue #11);
- the two-thread programs `tests/emitc/progs/threads_tls.c` and
  `threads_pthread.c`, once its TLS and atomic code paths exist (its
  milestone 9).

`lean-hardware-float`'s literal conversion and C view, requested in
kim-em/lean-hardware-float#3, are available (the issue is closed): adopting them is
milestones 4 and 6 above.

## Notes for consumers

- `Quals` has a new field, `align : Nat` (default 0; #45): the alignment
  of an aligned typedef or pointer declarator (`docs/AST.md`, *Types*:
  aligned types). It takes part in `Quals` equality and `QualType.same`
  but not in compatibility; `Quals.isNone` still means no C qualifier, and
  `Quals.cvr` drops the alignment. Objects, members and composites already
  record the alignments it gives, so a consumer that reads those needs
  nothing new; one that computes the alignment of a type itself must take
  the larger of the type's and `quals.align` (also for array elements).
  The JSON encoding stays at version 1: `quals` has an optional `align`
  member. `Standard` has a new first constructor, `c99` (a `match` needs
  the case), and `-fpermissive` now also downgrades `init.string-too-long`.
- A new profile class, `annex-f` (`ProfileFeature.annexF`; #50): a core
  whose floating-point semantics are not Annex F's (an out-of-range
  floating-to-integer conversion is undefined, C11 6.3.1.4p1) selects it
  so that no Annex F conformance macro is predefined. It is the only class
  with no `profile.*` diagnostic, and `--reject=all` now includes it, so
  under `all` `__STDC_IEC_559__` is no longer defined. A `match` on
  `ProfileFeature` needs the new case.
- `#pragma STDC FENV_ACCESS ON`, and `#pragma STDC FENV_ROUND` other than
  `FE_TONEAREST` or `FE_DYNAMIC`, are now errors (`unsupported.pragma`;
  #49), where they used to be ignored: a program that elaborates relies on
  neither the status flags nor a rounding mode other than to nearest.
- The library entry point is `CFrontend.elaborate : Env → String →
  (file : String := "<input>") → Except (Array Diagnostic) Elaborated`
  (#38; PLAN.md, *Outputs*, since #43), replacing the earlier
  `Options → String → Except (Array Diagnostic) Program`: an `Env` carries the
  search list and the header files as well as the options, and
  `Elaborated` carries the warnings with the program. The closest pure form
  of PLAN.md's signature is `CFrontend.elaborateOpts : Options → String →
  Except (Array Diagnostic) Ast.Program` (the built-in preprocessor and
  the frontend's own headers only; options that select the external
  preprocessor fail with `cpp.external-unavailable`). `Env.toJson` and
  `Env.render` return `Except String _`: they fail for a target that is
  not built in. `FileEntry` has a `readable` field (default `true`). It is pure (it reads
  only `Env.files` and the frontend's own headers, from memory);
  `elaborateIO` reads the disk. Changes for code that uses the
  preprocessor's internals: `InternalCpp.PPM` takes the state token `ω`
  (`PPM ω`; `PPM IO.RealWorld` is the old monad), files are read through
  `InternalCpp.Host ω` (`St ω` has a `host` field), `Config` has no
  `queries` field (a `QueryMode` is passed to `preprocessTokens` and
  `runEnvIO`, and becomes `Host.query?`), and `InternalCpp.configFor` is
  replaced by `Env.config` and `InternalCpp.envOf`. `InternalCpp.runWith`,
  `run` and `preprocessTokens` keep their signatures.
- Elaboration profiles (#40): `Options` and `Env` have a `profile` field
  (default: rejects nothing, so nothing changes without it), and
  `predefinedMacros` an optional profile argument. New diagnostic
  identifiers `profile.stmt-expr`, `profile.switch`, `profile.vla`,
  `profile.atomics`, `profile.thread-local`, `profile.complex`,
  `profile.int128`, `profile.long-double`, `profile.bitint` and
  `profile.memcpy`; under a profile that rejects `long-double` or `bitint`
  they replace `unsupported.long-double` and `unsupported.bitint`. Rejecting
  thread-local storage does not define `__STDC_NO_THREADS__`, which C11
  ties to `<threads.h>`, not to `_Thread_local`. `_BitInt(N)` now parses
  (and is rejected by the elaborator) instead of being a parse error.

- Release tags (README, *Releases*; #35): none yet. Tags start once
  PLAN.md's *Definition of done* is met apart from items blocked
  upstream, one per Lean stable release and release candidate. Until
  then, pin a commit of `main`.
- Milestone 14 (complex arithmetic): a new type constructor `CType.complex
  k` (layout `Target.complexLayout`: two parts, aligned as the part), the
  arithmetic and comparison kinds `complexFloat` and `complexDouble`, the
  nodes `complexConst re im` and `complexPart imag e`, and the builtin
  `complex`. A real operand of a complex `+ - * /` keeps its real type
  (the mixed operations of Annex G), and a complex compound assignment's
  result has the complex type whatever its `computeType`; `WellTyped`
  requires an operand of complex arithmetic not to be an implicit
  (`usualArith`) conversion from a real type, and a complex compound
  assignment's `toC` and `fromC` to be `usualArith` and `assign` (or
  `toBool`). A complex object's static data is two `float32` or `float64` items. See
  `docs/AST.md` (*Complex types*, *Complex arithmetic*) and
  `docs/INTERP.md` (*Complex multiplication and division*); the JSON
  encoding (still version 1) has the type kind `complex`, the kinds
  `complexFloat` and `complexDouble`, the builtin `complex` and the nodes
  `complexConst` and `complexPart`.

- Milestone 10 (variably modified types): new `ArrayLen`s `variable bound`
  (the length is held by a hidden `size_t` local) and `unspecified` (`[*]`,
  in function types' parameters only), new expression nodes `vmPtrAdd` and
  `vmPtrDiff` (pointer arithmetic scaled by a size expression) and new
  statements `vlaBound`, `vlaAlloc`, `vlaFree` and `vlaExit`; the JSON
  encoding stays at version 1 with these kinds added. VLA objects are in
  `FunctionBody.locals` but in no block's `locals`: the core allocates them
  at `vlaAlloc` and needs a dynamic stack area for that (`docs/INTERFACE.md`,
  *Variable length arrays*). Identifiers beginning with `__vla_bound` are
  reserved: the elaborator reads them back as bounds (`docs/AST.md`,
  `--emit=c`). A statement `vmDecl name` begins the scope of an automatic
  object of variably modified type that is not a VLA (a pointer to one);
  it does nothing at run time. Declaration statements (`vlaBound`,
  `vlaAlloc`, `vmDecl`) are direct statements of a body, never under a
  label. A block-scope `static` pointer to a VLA is a global whose type
  has the VLA incomplete (`int (*)[]`), referred to in the function as
  `*(int (**)[n])&g`; an old-style parameter of variably modified type has
  an incoming type with its bounds, and `--emit=c` prints it as a pointer
  to an incomplete array. Not supported, each with an `unsupported.*`
  diagnostic: a VLA type in a size expression of a parameter's declarator
  (`int (*a)[sizeof (int[n])]`, `unsupported.vla`: the parameter's bounds
  are elaborated before the function's body exists, where the inner bound
  has no object to live in, and substituting its expression would lose the
  check of its value); a block-scope `static` pointer to a VLA whose
  declaration sets no bounds of its own (`typedef int A[n]; static A *p;`)
  or whose type is not a pointer to a one-dimensional VLA, and old-style
  parameters of such types (`unsupported.vla-static`,
  `unsupported.vla-knr`: the lifted global's type, and the printed
  incoming one, must be an incomplete array type, which C allows only
  outermost); `va_arg` of a VLA type itself; atomic arithmetic on a pointer
  to a VLA (`unsupported.vla-pointer-update`).
- Milestone 13 (inline assembly): a new statement `Stmt.asm info outputs
  inputs` (`AsmInfo`, `AsmOutput`, `AsmInput`, and `AsmConstraint`,
  `AsmPlace`, `AsmReg` and `AsmOutputMode` in `CFrontend/Asm.lean`), a new
  program field `fileAsms`, and a new `Target` field `asm` (`AsmTarget`:
  register classes with their registers, and clobber names). The JSON
  encoding gains a statement kind `asm` and an optional top-level member
  `fileAsms` (absent means none; it is omitted when empty, so a program
  without file-scope `asm` is encoded as before, and a document without it
  decodes); it stays at version 1. With file-scope `asm`, `--emit=c`
  prints the function definitions in definition order with the `asm`
  among them (by `loc.offset`). `--emit=summary` lists each function's
  `asm` statements and the file-scope `asm` text. `--emit=c` prints the
  `va_list` structure typedef for AArch64 too (`typedef __builtin_va_list
  __lcf_va_tag;`), which the AArch64 asm round trip needs.

- Milestone 9 (threads and atomics): a new type
  constructor `CType.atomic base size align` (the `_Atomic` qualifier is not
  in `Quals`), new expression nodes `atomicLoad`, `atomicStore`,
  `atomicExchange`, `atomicRMW`, `atomicCompareExchange`, `atomicFence` and
  `atomicSignalFence` with `MemOrder`s, and `GlobalVar.threadLocal` now set
  (with `tlsModel` only on thread-local objects). Every read or write of an
  atomic object is one of these nodes, never a `conv lvalue` or `assign`;
  objects that are not lock-free are accessed through calls of the generic
  `libatomic` functions, which appear in `functions`. `__STDC_NO_ATOMICS__`
  and `__STDC_NO_THREADS__` are no longer defined, and
  `__has_extension(c_atomic)` is 1. `--emit=summary` lists
  each function's atomic operations and marks thread-local objects;
  `--emit=data` gives thread-local objects the kinds `tls-data` and
  `tls-zero`. See `docs/AST.md` (*Atomic types*, *Atomic operations*).
  The JSON encoding, the interpreter and `--emit=c` cover them too.
- Open milestone-9 follow-ups from the Codex review of PR #17. Each is
  rejected with an `unsupported.*` diagnostic, never miscompiled:
  - Read-modify-write operations on objects that are not lock-free:
    `x++` and `x op= v` on an `_Atomic unsigned __int128`
    (`unsupported.atomic-rmw`), and the `__atomic_fetch_OP`,
    `__atomic_OP_fetch`, `__sync_*` and `__c11_atomic_fetch_OP` builtins
    on such objects (`unsupported.atomic-object`). GCC calls the sized
    `libatomic` entry points (`__atomic_fetch_add_16`) here. The frontend
    declares only the generic functions, and lowering these operations
    needs either those sized functions (one per operation and size, and
    their ABI) or a compare-exchange loop in a statement expression. Both
    are larger additions than the review fixes. The load, store, exchange
    and compare-exchange forms already go through the generic functions.
  - Run-time memory orders and side-effecting order operands of the
    read-modify-write, flag and fence operations. A side-effect-free
    run-time order is taken as `seq_cst`, which refines every order (as
    GCC does). A side-effecting one is `unsupported.atomic-order`. These
    operations have no generic `libatomic` form that takes the order. The
    loads, stores, exchanges and compare-exchanges keep the order and pass
    it to `libatomic`.
  - `_Atomic` of a type that is still incomplete, as in `struct S;
    _Atomic struct S *p;` (`unsupported.atomic-incomplete`). `CType.atomic`
    records the atomic type's size and alignment when it is formed.
    Deferring them needs atomic types without a recorded layout, or
    rewriting every such type once the base is completed.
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
  other declarators is rejected (`unsupported.attribute`; accepted since
  #45).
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
  chains, const chains, typedef chains, and the preprocessing phase and shapes above) are estimates from a development host, scaled to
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
- The checker's time is quadratic on a long chain of typedefs that each
  refer to the last (the `typedef-chain` scaling shape), so that shape
  measures JSON serialisation only. This is a milestone-4 follow-up.
- Bit-fields promote by width (C11 6.3.1.1p2), as GCC does for widths up
  to 32. A `long` or `unsigned long` bit-field wider than 32 bits still
  promotes to its declared type. GCC gives it a type of exactly its width,
  so arithmetic on it wraps at that width (`s.f + 1` on a 40-bit field
  holding 2^40 - 1 is 0 in GCC, 2^40 here, and so in the `--emit=c`
  output). Matching GCC needs an arithmetic form of N-bit width in the AST
  (`ArithKind` and the conversions to and from it), the elaborator, the
  checker and its proof, and `--emit=c` (which C cannot spell directly);
  deferred as a design change. The corpus avoids the operation
  (`tests/emitc/progs/bitfield_values.c`).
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
- Outstanding for milestone 6 (the interpreter):
  - A call's arguments, and other operands that are not value combinators,
    are evaluated without interleaving calls of sibling operands between
    their evaluations (`docs/INTERP.md`, *Unspecified orders*).
  - Csmith programs often compare pointers to differently qualified types,
    which the elaborator rejects (`conv.incompatible-pointer`; GCC warns);
    the nightly range of `tests/generators/interp.sh` skips them, and its CI
    seeds are ones that elaborate.
- Open follow-ups from the second milestone-3 review:
  - The layout cross-check still takes untagged composites reached only as
    members, and untagged enums, from their containing types: they get no
    size and alignment probes of their own. Probing them needs the dump to
    give them a probeable type name.
  - The bit-field storage-unit probe still trusts the dump's `inunion`
    flag and checks units only against ordinary members, so a unit
    expanded across a zero-width separator into another run is not caught.
    Checking it needs union membership and neighbouring runs derived from
    the DWARF rather than from the dump.
