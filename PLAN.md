# LeanCFrontend: a C frontend in Lean 4

The project is LeanCFrontend: the Lean library, namespace and Lake package are
`LeanCFrontend`. The repository (`kim-em/lean-c-frontend`) and the CLI
(`lean-cfront`) keep their names; elsewhere `lean-c-frontend` names the
repository.

## Goal

Build a C frontend in Lean 4, as a library and a command-line tool. It reads
C11 and C17 translation units, plus a documented C23 subset, written for
Linux on x86-64 (System V ABI, LP64, glibc). It produces a fully typed,
fully elaborated abstract syntax tree (the *elaborated AST*), which a
separate compiler backend consumes.

The output must be complete and explicit, so a backend never has to
re-derive C typing rules. That covers every type, every implicit
conversion, every layout, every constant and the sequencing of every
evaluation. The output must also be faithful: it has exactly the meaning
that ISO C gives the input program, on this target.

The frontend checks its own output. Every elaborated program is checked by
a small, independently specified type checker that has a soundness proof.
An executable semantics for the elaborated AST serves as a reference for
testing and for the backend.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first
  commit; every file's copyright header names Lean FRO, LLC. Every file is original work.
- **Provenance:** write the implementation from the ISO C standards (N1570
  for C11, and the C17 and C23 final drafts), the System V AMD64 ABI
  document, the AArch64 procedure call standard (for the second target),
  and the GCC manual's descriptions of the extensions listed below. Do not
  read, translate or adapt the source code of any existing C compiler, C
  parser, C preprocessor or C formalisation.
- **Test material:** don't vendor third-party test suites or programs.
  Download them at test time, at pinned versions with checksums, and
  record each one's licence at that version (see Testing).
- **Language and dependencies:** Lean 4, built with Lake. Depend only on
  Lean core, `Std` and `github.com/kim-em/lean-hardware-float`; no Mathlib.
  - Use `lean-hardware-float` for every floating-point computation: literal
    conversion, constant evaluation and the interpreter. If it isn't ready
    when milestone 4 starts, put a temporary implementation behind a
    single module with the same interface, then switch over.
  - **Toolchain: the one pinned in `lean-toolchain`, currently
    `leanprover/lean4:v4.38.0-rc2`.** All four repositories
    (`lean-c-frontend`, `lean-verified-asm`, `lean-hardware-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process. The bumps are made by the agent in
    `kim-em/toolchain-bumps`, one PR per repository, so for a short time
    some repositories' `main` may still pin the previous version.
    - Take Kraken from the toolchain-bump branch of `kim-em/kraken` for
      the current toolchain (`bump/<version>`; for v4.38.0-rc2, which has
      no such branch, the `prep/v4.38.0-rc2` branch at `385120a3`, which
      is `lean-verified-asm`'s pin; each consumer's lakefile records the
      Kraken commit it actually builds against). Switch
      back to upstream `main` only once it is on the current toolchain
      and has every change the consumers need (for example the
      `.MRS` and `.TPIDR_EL0` support that `lean-verified-asm` uses).
    - Bump the toolchain only for all four repositories and Kraken at
      once.
  - All definitions must be executable, and the CLI is a compiled native
    executable.
- **Proofs:** the theorems listed in *Proofs* are required. `sorry`,
  `axiom`, `@[extern]` and `@[implemented_by]` are forbidden, except for
  `IO` primitives from core.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml` runs on every push to `main` and every
    PR, on `ubuntu-latest` (x86-64). It installs elan from
    `lean-toolchain`, caches `~/.elan` and `.lake` keyed on the toolchain
    and `lake-manifest.json`, runs `lake build`, the unit tests and the
    quick suites (`scripts/test.sh --quick`), and runs the audit for
    forbidden constructs (`sorry`, `axiom`, `@[extern]`,
    `@[implemented_by]`). It must stay fast.
    It also installs the host tools the quick suites need (GCC, Csmith,
    YARPGen).
  - Dependencies are fetched from their public GitHub repositories at the
    commits pinned in `lake-manifest.json`, never through local paths.
    Bumping a dependency is an ordinary commit that CI checks.
  - A scheduled nightly workflow runs the full suite (`scripts/test.sh`),
    with the long jobs (large random test ranges, sweeps and benchmarks).
    A red nightly run on main counts as a red main.
  - Agents still run the full suite locally or in Docker before merging.
  - Third-party test inputs are fetched by the workflow at pinned versions
    with checksums, and cached.
  - Main is always green: a red CI run on main is fixed before any other
    work. `README.md` shows the CI status badge.
- **Working practice.**
  - Work on topic branches. Never push directly to `main`.
  - **Questions for the human go through the `decisions-ledger` skill.**
    This covers every decision or question that needs the human,
    including every Kraken PR offer and every `needs-human-review` PR. Use
    the skill's numbered decision files and its end-of-turn list, and
    don't ask questions inline. Never block on an answer: carry on with
    other work, and act on the answer when it comes.
  - **Use subagents freely.** Run independent pieces of work in
    parallel: separate proofs, test harnesses, instruction families,
    language features, and investigations.
    - Give each subagent its own git worktree and branch, and a precise
      brief.
    - Subagents follow every rule in this plan, including the provenance
      rules, and their briefs must say so.
    - Subagents don't open or merge PRs on `main`, and don't touch other
      repositories. You integrate their work, and it goes through the
      normal CI, Codex review and merge process.
  - Open a PR at each significant point: the end of a milestone, or a
    substantial coherent part of one. PR size is not a concern.
  - **Second opinion from Codex.** Once CI is green, get an independent
    review from Codex using the `gpt-6.2-sol` model, run from the
    repository root on the PR branch:

    ```bash
    git fetch origin main
    codex review \
      -c model=global.openai.gpt-6.2-sol \
      -c model_reasoning_effort=high \
      "Review the changes on this branch relative to origin/main \
       (git diff origin/main...HEAD). Look for correctness bugs, proofs \
       that are unsound or vacuous (for example, false or unused \
       hypotheses, or statements weaker than PLAN.md requires), tests \
       that cannot fail, and departures from PLAN.md. List each finding \
       with its severity and file:line." \
      > /tmp/codex-review-$(git rev-parse --short HEAD).md 2>/dev/null
    ```

    - `codex review` prints the final review on stdout. Stderr is its
      working transcript; discard it, or keep it when debugging.
    - Don't combine `--base` with a prompt; the CLI rejects that, which
      is why the prompt names the diff itself.
    - Large PRs take a while, so allow up to an hour.
  - Post the review verbatim as a PR comment, headed with the commit it
    reviewed: `gh pr comment <PR> --body-file <file>`.
  - Address every finding, with a fix or with a reasoned reply in the PR.
    If the fixes are substantial, run the review again on the new head.
  - Then squash-merge the PR yourself (`gh pr merge --squash`), and
    continue.
  - **Changes that wait for the human** instead of being merged by you:
    changes to this `PLAN.md`, and to the `WellTyped` judgement. Label such a PR
    `needs-human-review`, and carry on with other work meanwhile.
  - **Interface changes across repositories** land in the producing
    repository first. Each consumer then updates its pinned commit in a
    separate PR.

## Provenance statement

The author of this plan is familiar with CompCert, including its C
frontend. The implementers work only from this plan and the sources it
names (the ISO C standards, the System V AMD64 ABI, the AArch64 procedure
call standard and the GCC manual). They do not consult CompCert. We believe
the resulting library is clearly independent of CompCert.

It differs from CompCert's frontend in substance:
- **Implementation.** It is a single Lean implementation, from
  preprocessing through to the elaborated AST, with no external parser
  generator and no code in another language.
- **Explicit conversions.** Every implicit conversion appears in the AST
  as a node tagged with its kind, and every operator is resolved to a
  typed form. Backends never apply C's conversion rules themselves.
- **Explicit sequencing.** The AST states which evaluations are
  sequenced, unsequenced or indeterminately sequenced, operator by
  operator.
- **Language coverage.** It supports C17, a C23 subset, variable-length
  arrays and variably modified types, `_Atomic` and `<stdatomic.h>`, and
  `_Thread_local`. It also has its own preprocessor.
- **Target-parametric design.** Every target fact comes from a single
  `Target` record. Two targets, x86-64 and AArch64 Linux, are cross-checked
  against GCC.
- **Interface.** It has a documented, versioned JSON encoding of the AST
  and of its diagnostics, so a backend can be written in any language.

The similarities are limited to what the language and platform fix:
- the flattened form of static initialisers, which is a list of zero runs,
  integers, floating-point bit patterns and symbol-plus-offset addresses;
- the per-composite layout table, giving member offsets, bit-field
  positions, size and alignment.

Both are fixed by C's rules for static initialisation, the System V and
AArch64 layout rules, and the data and relocation model of ELF. Any C
frontend that feeds an ELF backend has to produce this information.

## Pipeline

```
file.c --(preprocessor: host cc -E, or the built-in one)--> preprocessed text,
                    or (built-in) tokens with spans and expansion chains
       --(lexer)--> tokens with source spans
       --(parser)--> concrete syntax tree, with spans
       --(typing)--> typed source tree
       --(lowering)--> elaborated AST
       --(checker)--> checked elaborated AST
       --> JSON  |  Lean value  |  C source (printer)  |  interpreter
```

The typing and lowering stages are one pass (the elaborator) until
milestone 18 separates them. Milestone 17 extends the locations and
expansion chains that *Preprocessing* and milestone 16 already require to
byte spans on tokens and tree nodes (decision 46).

### Source fidelity

From milestone 17 the built-in preprocessor hands the lexer tokens, not
text, so each token keeps:
- its *spelling range*, the bytes of its spelling in a source file, when
  it has one; a token made by pasting, stringising or a predefined macro
  such as `__LINE__` has none, and records the operation and the range of
  its operands or of the macro's name instead;
- the chain of macro expansions that produced it, each with the range of
  the macro's invocation at its use, as *Preprocessing* describes.

With `--cpp=external` a token has its byte range in the preprocessed text
and the presumed file and line from the markers; no original byte range or
expansion chain can be recovered, and `docs/PREPROCESSING.md` says so.

Every concrete syntax tree node records its first and last token, and
parentheses around expressions are kept as nodes (`paren e`). The
structural round trip of `Syntax/RoundTrip.lean` compares trees with
`paren` nodes and locations erased, so a parenthesis the printer adds,
as in `(1)[p]`, does not count as a difference.

The *source text* of a node, with the built-in preprocessor, is a list of
pieces in order: a byte range of one file for each maximal run of its
tokens that were spelled consecutively in that file outside any macro
expansion, and, for each outermost macro expansion among its tokens, the
range of that invocation. A node is *exact* when its text is one range of
one file, with no directive inside it. So `return ONE + 2;` is two pieces
around the invocation `ONE` and is not exact, and an initialiser with an
`#include` inside its braces has pieces from both files.

The reconstruction test, on the corpus and real code, checks for every
node that its pieces are in source order, do not overlap, and contain
exactly its tokens' spelling ranges and invocation ranges. For exact
expression, statement and external-declaration nodes, it also re-parses
the text in the node's context: the same grammar entry point, with the
typedef names in scope at the node's position, and with the macros
expanded as at the node. Equality erases locations, as in the structural
round trip. Declaration provenance (milestone 16) and diagnostics use the
same data.

*Considered and rejected for now* (decision 46): a fully lossless tree,
with whitespace and comments attached to tokens as trivia and the
preprocessor directives as nodes (a red-green tree as in Roslyn or
rust-analyzer), from which the original file could be printed byte for
byte and edited. It would serve source-to-source tools (refactoring,
formatting), which are not a goal of this project, and C's preprocessor
makes it awkward: one tree cannot hold both the unexpanded text and its
expansion. The spans above do not rule it out; it remains possible later.

### Staged elaboration

From milestone 18 the elaborator is two stages with a documented tree
between them.

- **Typing** resolves scopes, typedef names, tags and linkage, gives every
  expression its type and value category, makes the implicit conversions
  explicit, evaluates constant expressions and checks the constraints. Its
  output, the *typed source tree*, keeps the program's constructs as
  written: designated initialisers, compound assignments, `sizeof` and
  `typeof` operands, VLA declarators, atomic builtin calls, statement
  expressions and parentheses, each with its span and with the typedef
  names written.
- **Lowering** produces the elaborated AST from the typed source tree:
  initialiser steps, VLA bound statements and hidden locals, the atomic
  and builtin expansions, and every other rewrite the AST documents. It
  makes and names the temporaries that only its expansions need: the
  hidden bounds of variably modified types (`__vla_bound`), the value of
  a statement expression that frees variable length arrays, a copied
  `va_list`, a GNU range's value and an atomic operation's temporaries.
  The typed source tree refers to each by an opaque id, its types to a
  hidden bound by the bound's id, and lowering renames those types
  keeping their shared structure (docs/AST.md, *What typing makes*).
  Every generated name (`.str`, renamed locals `x.N`, compound literals,
  lifted block-scope statics and these temporaries) is numbered within its
  owner and role, not from one counter for the unit: the automatic
  objects within their function definition, and the symbols within the
  source declaration or definition that owns them, which qualifies them
  (decision 77d, issue #405). Generated keys are opaque within their
  namespace. Every error and warning that
  elaboration reports about the program comes from typing; lowering
  reports none. Diagnostics from preprocessing, parsing and the checker
  are unchanged, and a checker failure on lowered output is still a
  frontend bug.

The elaborated AST, its JSON, `elaborate` and `WellTyped` are unchanged by
the split, but for decision 56's change and decision 77d's renaming of
the generated names (milestone 18's exit criteria). The typed source tree is a public Lean data type
(`TypedSource.Program`, with its `paren` nodes kept). It carries the
target and the layout facts lowering needs (sizes, alignments and the
lock-free sizes), and typing records each resolved choice, such as native
atomic against a `libatomic` call, on the node it affects. A new library
entry point, `typeSource`, returns it, with the warnings, or the
diagnostics, and the environment that `elaborate` would give, and
`--emit=typed-json` prints its JSON. Lowering is a public, pure Lean
function, `lower : TypedSource.Program → Except LowerError Ast.Program`,
that depends only on the tree. Every elaboration entry point (`elaborate`,
`elaborateBytes` and the recording IO forms) is typing followed by
`lower` and the existing checker, on the same input bytes:
- an error before lowering is returned as it is now;
- on success, the warnings from typing are kept;
- a `LowerError` becomes an internal diagnostic (a frontend bug);
- a checker failure is reported as it is now.

So a proof about a program as written can use `lower t = .ok p` and
reason about `lower`. The lowering's correctness is
tested, not proved: unit tests per rewrite, and the corpus check below
comparing the split pipeline with the elaborator it replaces. A semantics
for the typed source tree, and a proof against it, are future work.

### Preprocessing

There are two preprocessors, which must agree.

**External** (`--cpp=external`, the default until milestone 11). The tool
runs the host `cc -E` (GCC or Clang) with a command line it builds:
- `-std=` for the selected dialect, plus the user's `-I`, `-D`, `-U` and
  `-include` options;
- the predefined macros that describe the target and this frontend. These
  come from the `Target` record (`__x86_64__`, `__linux__`, `__LP64__`,
  `__CHAR_BIT__` and the rest) and from the feature macros. Define
  `__STDC_NO_COMPLEX__` always. Define `__STDC_NO_VLA__`,
  `__STDC_NO_ATOMICS__` and `__STDC_NO_THREADS__` until the milestone that
  implements the corresponding feature;
- whatever is needed so that glibc and the host compiler's headers take
  paths this frontend supports. The headers concerned are `<stddef.h>`,
  `<stdarg.h>`, `<stdint.h>`, `<limits.h>`, `<float.h>`, `<stdbool.h>`,
  `<stdalign.h>`, `<stdnoreturn.h>` and, once supported, `<stdatomic.h>`
  and `<threads.h>`.

Pin and record the preprocessing environment: the compiler and its
version, the target triple, the sysroot, the builtin header directory, the
feature-test macros and the exact flags. Document the command line in
`docs/PREPROCESSING.md`, and print it with `--print-cpp-command`.

**Built-in** (`--cpp=internal`). A C preprocessor written in Lean that
implements translation phases 1–4 from the standard:
- trigraphs, line splicing and comments;
- `#include` with the same search order as the external one;
- object-like and function-like macros, including `__VA_ARGS__` and
  `__VA_OPT__`;
- stringising and token pasting;
- `#if` expression evaluation with the target's `intmax_t`;
- `#line`, `#pragma` and `_Pragma`, `#error` and `#warning`;
- `__has_include` and `__has_attribute`;
- the predefined macros above, and, in C23 mode, `#embed`, `#elifdef` and
  `#elifndef`.

The built-in preprocessor records, for every token, the original location
and the chain of macro expansions that produced it.

Locations: honour `# line "file"` markers from the external preprocessor,
so every diagnostic and every AST node carries the original file and line.
Columns from the external preprocessor are columns in the preprocessed
text, and are documented as such. With the built-in preprocessor, columns
are exact, and diagnostics can say "in expansion of macro M".

### Dialects

`-std=c11|c17|c23` selects the dialect, and `-std=gnu11|gnu17|gnu23` also
enables the GNU extensions below. The default is `gnu17`. C17 is C11 with
its defect resolutions; list each resolution that changes behaviour in
`docs/DIALECTS.md`, with a test.

The C23 subset:
- `bool`, `true`, `false`, `alignas`, `alignof`, `static_assert` and
  `thread_local` as keywords;
- `static_assert` without a message;
- `nullptr`, and the `nullptr_t` type through `<stddef.h>`;
- `[[attributes]]`: `deprecated`, `fallthrough`, `maybe_unused`,
  `nodiscard`, `noreturn`, `unsequenced` and `reproducible`, and `gnu::`
  vendor attributes mapped to the GNU handling;
- `typeof` and `typeof_unqual`;
- binary literals, digit separators and `u8` character constants;
- empty initialisers `= {}`, and unnamed parameters in function
  definitions;
- `constexpr` objects of scalar and aggregate type, with the C23
  constraints on their initialisers;
- enums with a fixed underlying type, and enumerator values wider than
  `int`;
- `#embed`, which needs the built-in preprocessor.

Each feature is tested in its own dialect and rejected with a clear
diagnostic in earlier dialects.

### Accepted language

All of C11 and C17 (clauses 6.4–6.10) is accepted, plus the C23 subset in
C23 mode, except the following. Each of these is rejected with a clear
diagnostic, not a crash:
- `_Complex` before milestone 14; after it, `_Imaginary`, GNU integer
  complex types (`_Complex int`) and `long double _Complex` *values*
  (declarations mentioning it are accepted, as for `long double`);
- `long double` *values* before milestone 15. Before it, declarations
  whose types mention `long double` (for example glibc prototypes of
  `strtold`) are accepted, as long as nothing calls them, or reads or
  writes such an object. `sizeof` and `_Alignof` of `long double` give
  the target's ABI values. On the target option for GCC's
  `-mlong-double-64` (x86-64, issue #48), where `long double` is
  binary64, its values are accepted. From milestone 15 all `long double`
  values are accepted; `--reject=long-double` still rejects them for
  consumers that cannot compile them;
- inline assembly statements before milestone 13. The diagnostic names
  the enclosing function, so users can move it to a separate file. After
  milestone 13, only `asm goto` and constraints outside the documented
  subset are rejected;
- `_BitInt`, decimal floating point and the remaining C23 features not
  listed above;
- attributes not listed below that change the ABI or the type system:
  `ms_abi`, `sysv_abi`, `regparm`, `vector_size`, `mode` (apart from
  the integer modes `QI`, `HI`, `SI`, `DI`, `TI`, `byte`, `word` and
  `pointer`, which glibc uses, and the floating modes `SF` and `DF`,
  which give `float` and `double`; these are honoured exactly as GCC
  does, in either spelling, `SF` or `__SF__`),
  `scalar_storage_order` and similar. These must be
  rejected, never ignored, because ignoring them would silently
  miscompile.

The following are included explicitly:
- `_Generic`, `_Static_assert`, `_Alignas`, `_Alignof` and `_Noreturn`;
- anonymous structs and unions, compound literals, designated
  initialisers, flexible array members and bit-fields (of every integer
  type, plus `_Bool`);
- old-style (K&R) function definitions;
- unstructured `switch`, where `case` labels sit anywhere inside the body;
- `goto`;
- variable-length arrays and every variably modified type, from
  milestone 10;
- `_Atomic` (as a qualifier and as a specifier) and `<stdatomic.h>`, from
  milestone 9;
- `_Thread_local`, and GNU `__thread`, from milestone 9;
- `__int128` and `unsigned __int128` (with the `__int128_t` and
  `__uint128_t` names), as GCC defines them on both targets: 16 bytes,
  16-aligned, with integer conversion rank above `long long`.
- `#pragma STDC FENV_ACCESS` with `ON`, `OFF` or `DEFAULT` (C11 7.6.1,
  F.8), at file scope or at the start of a compound statement; anywhere
  else it is an error. Within its scope, floating-point operations use
  the dynamic rounding mode and their exception flags are observable, so
  none of them is constant-folded or reordered; static initialisers are
  still evaluated at translation time, rounding to nearest. C23's
  `#pragma STDC FENV_ROUND` stays limited to `FE_TONEAREST` and
  `FE_DYNAMIC`, and `FENV_ROUND FE_TONEAREST` and `FENV_ACCESS ON`
  cannot be in effect together, whichever pragma comes first
  (`unsupported.pragma`).

GNU extensions required for glibc and common code:
- `__attribute__((...))`. Honour `aligned`, `packed`, `noreturn`,
  `section`, `weak`, `alias`, `visibility`, `used`, `unused`,
  `always_inline`, `noinline`, `tls_model`, `common` and `nocommon`.
  Pass `always_inline` and `noinline` through as hints. `common` makes an
  external tentative definition a common symbol (the `common` flag of its
  object), merged at link time as the ELF linker merges common symbols;
  `nocommon` is the default, as with GCC's `-fno-common`. Parse and
  ignore any other attribute that doesn't change the ABI, with a warning;
- the `transparent_union` attribute, which glibc's `<sys/socket.h>` uses
  with `_GNU_SOURCE` (`__SOCKADDR_ARG`), with GCC's semantics as its
  manual documents them and as black-box tests of GCC establish: an
  argument for a parameter of a transparent union type, in a call
  through a prototype, may have the type of any member, or anything that
  converts to a pointer member as GCC allows (the first member whose type
  is the argument's, or, for a pointer member, whose pointee or the
  argument's is `void` or whose pointee is compatible with the
  argument's, and whose qualifiers include the argument's; a null
  pointer constant goes to the first pointer member), and it is passed
  with the ABI of the first member. Only arguments convert so; an
  initialiser, assignment or `return` does not. The attribute is accepted
  on a union definition and on a typedef of an untagged union that the
  declaration defines (glibc's form). The AST records it on the union,
  and an argument's conversion into the union as an explicit conversion.
  Where GCC ignores the attribute with a warning ("union cannot be made
  transparent": a union without members, whose first member is a
  bit-field or of floating type, or of another size than the union; or
  on a structure), the frontend rejects it, and it accepts only a first
  member of integer or pointer type of the union's size, and only
  members of scalar types (GCC also accepts some others, when the
  union's machine mode is still the first member's). A typedef of
  another union, for which GCC makes a distinct copy of the union type,
  is rejected too. GCC also treats a function type with a parameter of a
  transparent union type as compatible with one whose parameter has a
  member's type (`int f(U); int f(int *p) { ... }`); the frontend rejects
  such redeclarations and conversions as unsupported;
- `__extension__`, `__inline`/`__inline__`, `__restrict`/`__restrict__`,
  `__const`, `__signed__`, `__volatile__`, `__alignof__` and
  `typeof`/`__typeof__`;
- assembler names on declarations (`int f(void) __asm__("g");` sets the
  symbol name to `g`);
- statement expressions `({ ... })`;
- labels as values: `&&label`, a `void *` address of a label of the
  enclosing function (also in the initialisers of the function's
  block-scope `static` objects, as Lua's jump table `disptab` uses it), and
  the computed `goto *e;`, with GCC's semantics as its manual documents
  them and as black-box tests of GCC establish. A jump to a label of
  another function is undefined (a label's address is valid in every
  call of its function, as threaded-code interpreters use it); a computed
  `goto` in a function with a variably modified declaration is refused
  as unsupported;
- the builtins:
  - varargs: `__builtin_va_list`, `__builtin_va_start`,
    `__builtin_va_arg`, `__builtin_va_end` and `__builtin_va_copy`;
  - `__builtin_offsetof`, `__builtin_expect`, `__builtin_unreachable` and
    `__builtin_trap`;
  - `__builtin_constant_p`, constant-folded to 0 or 1;
  - bit operations: `__builtin_bswap{16,32,64}`, and
    `__builtin_clz/ctz/popcount` with their `l`/`ll` variants, folded in
    integer constant expressions where they are defined (#104);
  - `__builtin_fabs`, `__builtin_sqrt` and `__builtin_memcpy`, and the
    `<math.h>` builtins `__builtin_floor`, `__builtin_ceil`,
    `__builtin_trunc`, `__builtin_round`, `__builtin_rint` and
    `__builtin_copysign` with their `f` and `l` variants, and
    `__builtin_fabsf` and `__builtin_fabsl` (#230), as nodes of their own
    type, not library calls;
  - the libc string and memory builtins that GCC provides (decision 26):
    `__builtin_` followed by `memchr`, `memcmp`, `memmove`, `mempcpy`,
    `memset`, `strcat`, `strchr`, `strcmp`, `strcpy`, `strcspn`,
    `strdup`, `strndup`, `strlen`, `strnlen`, `strncat`, `strncmp`,
    `strncpy`, `strpbrk`, `strrchr`, `strspn`, `strstr`, `strcasecmp`,
    `strncasecmp`, `stpcpy`, `stpncpy`, `bzero`, `bcmp`, `bcopy`, `index`
    or `rindex`. Each is a call of the libc function, with GCC's
    prototype, and is never constant-folded. The `_chk` variants that
    glibc's fortification uses (`__builtin___memcpy_chk`, ...) are calls
    of glibc's checking functions in the same way (#100);
  - the overflow-checking builtins `__builtin_add_overflow`,
    `__builtin_sub_overflow` and `__builtin_mul_overflow`, for every
    integer type combination, their typed forms
    (`__builtin_sadd_overflow`, ...) and the `_p` predicates (#110);
  - `__builtin_object_size` and `__builtin_dynamic_object_size`, and
    `__builtin_va_arg_pack` and `__builtin_va_arg_pack_len` in a variadic
    function whose definition is only for inlining (`extern inline` with
    `gnu_inline`, or a C99 inline definition without an external one), not
    in a `static` inline one (#100);
  - `__builtin_alloca`, `__builtin_alloca_with_align` and
    `__builtin_alloca_with_align_and_max`, and in the GNU dialects the
    calls of `alloca` that GCC 14 compiles as the builtin: storage that
    lives until the function returns (#365; `--reject=alloca` opts out);
  - from milestone 9, the `__atomic_*` and `__sync_*` builtins;
  - optionally, from milestone 16, Clang's
    `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}` on
    `float` and `double` scalars: IEEE 754-2019 `minimum`, `maximum`,
    `minimumNumber` and `maximumNumber`, through `lean-hardware-float`.
    The option is a serialized setting of the elaboration options and of
    `Env`, shared by the CLI, both preprocessors and the elaborator, and
    part of `include_c`'s manifest and record. `__has_builtin` gives the
    same answer for them in both preprocessors (the built-in table and
    `__lean_cfront_features.h`): 1 when the option is on, 0 when it is
    off. `--emit=c` prints each as a call to a GCC-accepted helper that
    it also prints, and the AST normalization (`docs/AST.md`, Testing 6)
    equates that call with the builtin, so both round trips hold.
    Programs that call these builtins use the Clang bundled with the
    pinned Lean toolchain, not GCC, as the original-source reference in
    Testing items 2–4; GCC still compiles the emitted C. The reference
    command gives that Clang its resource headers (the toolchain's
    `include/clang`) and the native glibc include directories, since it
    finds neither by itself. These fixtures form one native-only fixture
    set, with their options. Every AArch64 run leaves them out (Testing 8
    and 13, whose original-source reference is cross-GCC), until a Clang
    reference for AArch64 is pinned. Every reference
    run, GCC or Clang, gets the same `__has_builtin` answers as the
    frontend's configuration, through the frontend's features header,
    and feature-query fixtures have their own expected results. The
    generated helpers have reserved names (`__lean_cfront_` prefix), and
    the normalization omits their definitions, as well as equating their
    calls with the builtins. A helper is `static`, except that an
    external-linkage inline-only definition may not refer to an
    internal identifier. There the printer writes the operation in place,
    as a GNU statement expression, which the normalization also equates
    with the builtin. A reserved name cannot tell printer output from
    handwritten C, so the form is not accepted because of a marker.
    Instead its complete template (the statement expression, its
    reserved `__lean_cfront_` locals, the operation and nothing else) is
    documented in `docs/INTERFACE.md` as alternate syntax for the builtin
    call, accepted wherever the builtin option is enabled, whoever wrote
    it, and under `--reject=stmt-expr` too, where the profile table
    names it as an exception. Anything that deviates from the template
    is an ordinary statement expression and is rejected there. So is
    the `__lcf_fenv_r` wrapper that the printer writes around a flagged
    operation whose result is discarded or might be folded away
    (`docs/AST.md`), when the node's sequencing tag allows it (a `bare`
    node in an ordinary function uses the flagged direct helper instead,
    such as `return 1 + (__builtin_elementwise_minimumnum(x, y) && 0);`
    under `FENV_ACCESS ON`, since the wrapper would read back as
    `wrapped`; the tag decides, Outputs): its exact template with an elementwise call, an in-place template, or a call
    of a generated helper inside is the same alternate syntax, for the
    flagged call. The wrapper's `volatile` store and read are observable
    accesses in the compiler's semantics, so under the compiler's
    verified profile the wrapper is not reconstructed: it elaborates as
    the written statement expression, keeping both accesses, so the
    wrapper's `--reject=stmt-expr` exemption and its round-trip fixtures
    apply only to profiles that reconstruct it, and under the verified
    profile with `--reject=stmt-expr` the wrapper is rejected as a
    statement expression (a fixture checks that rejection). Which policy
    applies is a serialized setting of the elaboration options and of
    `Env` (the reconstruction policy, separate from `Profile`'s list of
    rejected classes, since `--reject=stmt-expr` is used both with and
    without reconstruction), part of `include_c`'s manifest and record,
    so direct elaboration, saved-`Env` replay and `include_c` decide
    alike. The same
    restriction applies to a direct call of the flagged helper, whose
    body also stores and reads a `volatile` local: under the verified
    profile it stays an ordinary call. A helper call qualifies only if the helper is defined
    in the same unit by the exact documented helper template for that
    builtin (reserved name, signature and body); the elaborator checks
    that, and recognises the call, before the profile check, so the
    ordinary-function case passes `--reject=stmt-expr` too. Only these
    templates are exceptions: an operand that the printer wraps in its
    own `__lcf_fenv_r` wrapper (a discarded division `(a / b, x)` under
    `FENV_ACCESS ON`, `docs/AST.md`) still yields a statement expression
    the profile rejects, so the `--reject=stmt-expr` round trip is not
    promised for such operands, and a fixture asserts that rejection.
    A value-producing flagged call keeps the builtin's value, and its
    parent decides whether the value is used, as in
    `return __builtin_elementwise_minimum(a, b) && f();` under
    `FENV_ACCESS ON`, where the result decides whether `f()` runs; in an
    ordinary function a `bare` one is printed as the flagged helper,
    keeping `bare`, while a node already tagged `wrapped` (a
    recognised wrapper, as in `WRAPPED_MIN(x, 1.0f) + (x = 2.0f)`) keeps
    the wrapper, since the direct helper would weaken its sequencing. The templates are GNU syntax, so the printer writes
    `__extension__` before each, and strict ISO modes (`-std=c17`)
    accept them through that, as for any GNU syntax (`docs/DIALECTS.md`);
    without `__extension__` a strict mode rejects them, except in a
    system header, where GNU syntax is accepted anyway, as for any GNU
    syntax (`docs/DIALECTS.md`). In an ordinary function's variably
    modified parameter bound, which is printed in the declarator, the
    `__lcf_fenv_r` wrapper is not allowed either. There the flagged
    helper itself keeps the evaluation: the flagged variant stores its
    result through a `volatile` local before returning it, so a use GCC
    could fold (`1 + (__builtin_elementwise_minimumnum(x, y) && 0)`)
    still evaluates the operation; a round-trip fixture checks that a
    signalling NaN there still raises `FE_INVALID`.
    A template matches only if no operand refers to the template's own
    locals (an argument assigning to `__lcf_fenv_rN`, say), since the
    reconstructed builtin call would lose that binding, and no operand
    creates an object whose lifetime is the template's block (a compound
    literal, as in `*(p = &(float){1})`, dies when the template's
    statement-expression block exits, `docs/AST.md`), since the
    reconstructed call would move that object to the enclosing block
    and make a later use through `p` look valid; nor does it match when
    reconstruction would move the boundary that ends a temporary's
    lifetime: an operand's temporary with full-expression lifetime whose
    full expression is the template's own inner one (an in-place
    template's initialiser, the `volatile`-result wrapper) dies there,
    while the reconstructed call would keep it alive to the end of the
    enclosing expression (a temporary that dies inside the operand
    anyway, as in `({ float t = make().a[0]; t; })`, does not block the
    match; `make().a` saved in such an initialiser and dereferenced
    later in the template or after it in the same expression dies early,
    `docs/INTERP.md`), and the dead-object access would look valid; fixtures cover a use inside
    the template and one after it. A
    statement-expression boundary sequences the operands' reads and
    writes against the enclosing expression indeterminately
    (`docs/INTERP.md`), while a bare builtin call's operands are
    unsequenced with siblings (`TEMPLATE(x, y) + (x = 2.0f)` is defined,
    the bare call is not). The templates also differ in how the two
    operands relate to each other: a generated helper's call leaves them
    unsequenced with each other (`x++` and `x` is undefined), while the
    in-place template initialises its locals in separate declarations,
    first operand then second, so it sequences them. So the
    reconstructed builtin node carries a sequencing tag, `bare`
    (below), `wrapped` (operands unsequenced with each other, the whole
    indeterminately sequenced with the enclosing expression) or
    `inPlace` (as `wrapped`, with the first operand sequenced before the
    second), which the interpreter and the compiler honour; the
    elaborator gives each template its own tag, and the printer prints
    each tag as a template with that sequencing. Inside the
    `__lcf_fenv_r` wrapper, the inner template decides the tag: a
    wrapped in-place template stays `inPlace` (its separate
    declarations still order the operands), and a wrapped elementwise
    call or helper call is `wrapped`. A native builtin call and a
    reconstructed direct helper call both get `bare`, which has a
    call's sequencing (the pinned Clang treats the builtin as a call):
    its operands are unsequenced with each other and with sibling
    expressions, as a call's arguments are (`helper(x, 1.0f) + (x =
    2.0f)` and `minimum(x++, x)` stay undefined), and a sequence point
    follows them, before the operation (in
    `i = (int)__builtin_elementwise_minimum((float)i++, 100.0f)`, which
    the pinned Clang accepts under `-Werror=unsequenced`, and in its
    helper form, it orders the increment before the store); a fixture
    distinguishes that case from `minimum(x++, x)`. The printer prints
    `bare` as the helper call, whose IEEE semantics is the AST's; it
    prints the native call only for a profile whose target compiler is
    known to agree with the AST's semantics, which the pinned Clang is
    not (it can return an unquieted signaling NaN, or raise invalid for a
    quiet NaN), so no current profile prints it, and `verified_extern`'s
    Clang profile refuses elementwise builtin nodes (a printer refusal). An operand that creates
    an object of the enclosing block (a compound literal, as in an
    inline-only body passing `*(p = &(const float){1})` and later
    reading `*p`) would have its lifetime shortened when the selected
    lowering moves the literal itself into a shorter-lived block (a
    statement-expression template printing it inline, as the `const`
    case is, `docs/AST.md`), so `--emit=c` refuses exactly that case with
    a diagnostic, as it does the parameter-bound case. A literal the
    printer hoists to a local of its original block (the ordinary
    block-scope case, `docs/AST.md`), or a lowering that adds no block
    (an unflagged helper call), keeps its lifetime and is not refused; a
    fixture checks that the hoisted case still emits C. The same refusal
    covers a temporary with full-expression lifetime (a non-lvalue
    structure with an array member, as in `return (MIN(save(&p,
    make().a), 0.0f), *p);` in an inline-only body) when the selected
    template ends it before the full expression does (the in-place
    template's separate initialiser); a fixture checks it. Any other operand, with or without side
    effects, round-trips, conditional evaluation included
    (`c && __builtin_elementwise_minimum(x++, y)`). Printing a node as a
    template with more sequencing than its tag (`bare` as `wrapped`,
    `wrapped` as `inPlace`) narrows the permitted behaviours: it removes
    undefined behaviour and can fix the order of two defined
    observations (two operand calls that each print). That is a
    refinement, but the normalization does not equate the tags: it
    compares them directionally, accepting a read-back tag equal to the
    original, or stronger only on a node where the printer contract
    permits strengthening (any such node in an external-linkage
    inline-only definition, a moved bound or a body builtin, which must
    use the in-place template), and rejecting any weakening (`wrapped`
    read back as `bare`, which can make a defined sibling read and write
    undefined). The printer does not strengthen a node it can print with
    its own tag. Fixtures whose operands have order-dependent observations list
    the permitted outputs (Testing 2) rather than require GCC, the
    bundled Clang and the round trip to agree, since each compiler can
    pick a different permitted order. Near-miss fixtures cover a
    reference to a template local and an operand-local compound
    literal, the emitter's refusal of an enclosing-block compound
    literal, and the sibling-write case and an operand-order case
    (`x++` and `x` as the two operands) with their returned tags. The flag a template's marker or helper name
    encodes must agree with the `FENV_ACCESS` scope it appears in, since
    the printer restores `FENV_ACCESS` at scope level and a disagreeing
    flag would change the surrounding arithmetic on read-back; a
    disagreeing template is rejected.
    The elaborator recognises these templates and
    reconstructs the builtin call before returning the AST, so the
    profile's guarantee (`docs/INTERFACE.md`: no `stmtExpr` node except
    the one that sets a variably modified type's bounds) still holds for
    the AST a consumer receives; the round-trip tests check the returned
    AST as well as the normalized comparison. A statement expression is
    only allowed inside a function body, and a variably modified
    parameter's bounds are printed in the declarator (`docs/AST.md`),
    except in a K&R definition, whose bounds the printer evaluates in the
    body, where the in-place template applies. So
    an elementwise builtin in a parameter bound that must be printed in
    the declarator (not one the printer moves into the body, such as an
    adjusted array parameter's outermost bound; the exit fixtures cover
    both cases) of an external-linkage
    inline-only definition has no valid lowering (no helper, no
    statement expression), and `--emit=c` refuses it with a diagnostic
    naming the bound; a fixture checks that refusal, separately from the
    builtin in the body. That case and the enclosing-block compound
    literal (above) are two of the emitted-C refusals of *Outputs* (which
    lists all three), the
    exceptions to its promise of C for every elaborated AST, to Testing 2's round trip and
    to the emitted-C checks of Testing 6 and of the milestone's exit (it
    keeps the JSON round trip):
    both state it, and the fixture expects the emission error instead of
    entering the GCC round-trip suite. The call's `fenvAccess` flag is encoded in
    the helper's name, or in the marker's name for the in-place form. So
    reading the emitted C back recovers it on both paths, and re-emission
    keeps the `FENV_ACCESS` pragma, even when the flagged call's result is
    discarded. The round-trip fixtures cover an inline-only caller under
    `--reject=stmt-expr`, a discarded flagged call in an ordinary
    function (a wrapped helper call) under `--reject=stmt-expr`, a
    value-producing flagged call (the `&&` example, printed as the
    flagged helper and read back as `bare`) under `--reject=stmt-expr`, the templates under `-std=c17`,
    and a discarded flagged call both in an
    ordinary function and in an inline-only definition, the latter also
    under `--reject=stmt-expr` (the wrapper and the in-place template
    together), a near-miss of each statement-expression template, which
    is rejected under `--reject=stmt-expr`, and a near-miss of the direct
    helper call, which stays an ordinary call, not reconstructed. The generic rule that a signalling-NaN
    operand frees the result (docs/INTERP.md) does not apply to these four
    operations: their results are IEEE 754-2019's, for example
    `minimumNumber` of a signalling NaN and a number returns the number.
    Their exception flags follow the existing scope rule: in
    `FENV_ACCESS ON` scopes they raise IEEE's flags (`minimumNumber` of a
    signalling NaN raises invalid), and in `OFF` scopes the existing rule
    of `docs/INTERP.md` holds unchanged: a would-be exception makes a
    flag that is not already raised unknown, not clear, so a later
    `fetestexcept(FE_INVALID)` has no determined answer; a flag already
    raised stays raised. `--emit=c` keeps
    the call even when its result is discarded;
- from milestone 13, GNU extended `asm` statements (see *Statements*);
- GNU-style `case lo ... hi:` ranges;
- static initialisers for a flexible array member (GCC's extension:
  `static struct { int n; char d[]; } s = { 2, "ab" };`), for a file-scope
  or block-scope `static` object of the structure's type; the AST records
  the element count, and the object's data covers its extent, the
  structure's size plus the elements (#214). Nested, union-member and
  compound-literal forms are unsupported.

### The target

Every target fact comes from a `Target` record, which the elaborator reads
and never hard-codes. Its fields:
- the size and alignment of every scalar type, including `long double`,
  plus the signedness of plain `char`;
- the types of `wchar_t`, `char16_t`, `char32_t`, `size_t`, `ptrdiff_t`,
  `intptr_t`, `intmax_t` and `wint_t`;
- the representation of `__builtin_va_list`;
- the struct, union and bit-field layout rules, including the effects of
  `packed` and `aligned`;
- the rule for an enum's compatible type;
- the layout of complex types (two consecutive parts, aligned as the part);
- the sizes for which atomics are lock-free;
- byte order (little-endian for both targets);
- the predefined macros and the preprocessor's target triple.

`Target.x86_64_linux`, the first instance, has these values:
- LP64 sizes: `char` 1, `short` 2, `int` 4, `long` 8, `long long` 8,
  pointers 8, `float` 4, `double` 8, `long double` 16 (x87 extended
  precision, 16-byte aligned), and `_Bool` 1;
- plain `char` is signed;
- alignment equals size for all other scalars;
- floating point is IEEE 754 binary32/binary64, with round-to-nearest-even
  for constant evaluation;
- struct, union and bit-field layout follows the System V AMD64 ABI
  §3.1.2;
- `__builtin_va_list` is a one-element array of the ABI's 24-byte
  `va_list` structure;
- atomics of 1, 2, 4 and 8 bytes are lock-free.

`Target.aarch64_linux` (milestone 12) follows the AArch64 procedure call
standard. It differs from x86-64 Linux in three ways:
- plain `char` is unsigned;
- `long double` is 16 bytes but is IEEE binary128;
- `__builtin_va_list` is a 32-byte structure.

**Enums.** An enum is its own type. It has a compatible integer type and
enumerator constants, which are three distinct things in the AST:
- In C11 and C17 mode, each enumerator value must be representable as
  `int` (a constraint). The enumerator constants have type `int`. The
  compatible type is `unsigned int` if no value is negative and `int`
  otherwise, matching GCC.
- In GNU modes, values outside `int` are accepted with a warning. The
  compatible type is then, as GCC chooses it, the first of `unsigned int`
  and `unsigned long` that holds every value if no value is negative, and
  otherwise the first of `int` and `long`; each enumerator constant has the
  compatible type.
- In C23 mode, the C23 rules apply, including fixed underlying types.

Document the rule, and cross-check each enum's size and the types of its
constants against GCC (with `_Generic`) in every mode.

## The elaborated AST

Design the Lean types carefully. They are the product. Document them in
`docs/AST.md`, which a backend author can implement against without reading
the Lean code. The meaning of every node is defined by the interpreter (see
*Semantics*). The AST must have the following properties.

**Types**
- Typedefs are fully expanded. Each type records the typedef name it was
  written with, for diagnostics and for consumers' lints. This name is a
  stable, documented field of the AST and its JSON (`docs/AST.md`): the
  outermost typedef name as written, kept on parameters, results, members
  and declared objects. It is never part of a type's identity. Stable
  means: from the producer commit that fixed #193 (#225, which already
  documents the field and the adjusted-parameter spelling in
  `docs/AST.md`), the Lean field and the JSON member keep this meaning
  within JSON v1, and a later change to either is a format version
  change, not an in-place one. Records from earlier producers (which,
  for example, drop an adjusted array parameter's typedef spelling)
  carry no such promise. The versioning policy in `docs/AST.md`, which
  today lets v1 field meanings change by commit, gains this exception
  for the frozen members. This milestone updates
  `docs/AST.md`, which today calls the field diagnostic-only, and the
  JSON schema documentation to say so.
  - A parameter keeps the name written before adjustment
    (`typedef int A[4]; void f(A a);` records `A` on `a`).
  - When compatible declarations within a translation unit are merged,
    each declaration's `DeclLoc` keeps the names it was written with, and
    the merged declaration's follow the published merge rule
    (`docs/AST.md`, #225, which owns it, including its exceptions such
    as a promoted K&R parameter; for example, `void f(int x); typedef
    int I; void f(I x) {}` keeps `I`). Linking is unchanged, and
    keeps the declaration positions of the selected unit, so lints that
    compare declarations across units read the unlinked units.
- Every integer type records its *standard kind*: `char`, `signed char`,
  `unsigned char`, `short`, `int`, `long`, `long long` (each signed or
  unsigned), `_Bool`, an enum, or the C23 fixed-underlying-type enums.
  Its size, signedness and conversion rank follow from the kind and the
  target. Types with the same representation stay distinct: `long` and
  `long long` are different types even where both are 64-bit signed,
  because `_Generic` and compatibility checking distinguish them.
- Qualifiers (`const`, `volatile`, `restrict`, `_Atomic`) are kept. An
  atomic type records its size and alignment, which may differ from the
  non-atomic type.
- Struct and union types refer by unique tag to a global composite table.
  Each entry gives:
  - every member's name, type and byte offset;
  - for bit-fields, the storage-unit offset and size, the bit position,
    the width and the signedness, and how zero-width bit-fields affect
    the layout;
  - the total size and alignment, and whether the type is complete;
  - whether it has a flexible array member.
- Function types record the parameter types, whether the function is
  variadic, and whether it is unprototyped.
- A variably modified type records, at each variable bound, a reference to
  the hidden local variable that holds that bound's value. The value is
  evaluated once, when the declaration is reached.

**Names and declarations**
- Every local variable gets a unique name within its function; shadowing
  is resolved.
- Block-scope `static` variables are lifted to globals with fresh names
  that cannot collide with user symbols.
- Every object records its storage duration: static, thread, automatic or
  allocated (for compound literals, see below).
- Every global records:
  - its final linkage (external, internal or none);
  - whether it is a definition, a declaration or a merged tentative
    definition;
  - its symbol name (after any `__asm__` label), section, alias target and
    weak/visibility attributes;
  - its provenance, on every `DeclLoc` of an object or a function, so
    that a declaration in a system header and a definition in a user file
    are both identified. Provenance is:
    - the presumed file and line of the declaration's identifier;
    - whether the identifier's expansion site is in system-header
      context. This is a new value, separate from the token's existing
      system-header flag, which follows the token's spelling and is
      unchanged. On the built-in route it comes from the include context
      of the expansion site: a file found through a system root, a file
      after `#pragma GCC system_header`, or a quoted sibling include of a
      system header, which inherits its context; a header found through
      `-I` is not one otherwise. On the external route the line
      marker's flag follows the token's spelling, not the expansion site
      (GCC gives flag 3 to a declaration produced by a system-header
      macro expanded in user code), so it cannot give this bit. The
      external route records the value as unknown, marker-derived, and
      never as an expansion-site bit; consumers that need the bit use the
      built-in route, and the provenance fixture runs on it;
    - the SHA-256 of the bytes actually elaborated for the file that the
      identifier's expansion position was read from, whatever `#line`
      says. For a header, those are the bytes read. For a primary source
      supplied as text (`elaborateIO`'s `source`, which may differ from
      the file on disk), they are the supplied bytes, so pure replay
      gives the same hash. `<stdin>` is buffered as bytes by the built-in
      preprocessor, and that buffer is hashed the same way. The hash is
      absent, and the expansion-site context unknown, whenever the
      evidence is unavailable: on the external preprocessor's route, and
      when a caller of `elaboratePreprocessed` supplies preprocessed text
      without the original bytes or the expansion-site context. SHA-256 is
      a pure Lean implementation in `LeanCFrontend`, with no new dependency,
      so `elaborate` and `include_c` compute the same values;
  - for thread-local objects, the requested TLS model;
  - its alignment.
- `inline`, `extern inline` and `static inline` follow C11 6.7.4. Each
  function records whether this translation unit provides an external
  definition, an inline definition only, or an internal one.
- Repeated compatible declarations are merged into the composite type
  (C11 6.2.7).
- Thread storage duration combines with `static` or `extern` as C11
  6.7.1 allows. Block-scope `_Thread_local` objects must also be `static`
  or `extern`. A thread-local object's initialiser must be a constant
  expression, so it never needs dynamic initialisation.

**Expressions**
- Every node carries its type and its value category (lvalue or rvalue).
- All implicit conversions appear as explicit conversion nodes, each
  tagged with its kind:
  - integer promotion;
  - the usual arithmetic conversions;
  - lvalue conversion (including the atomic load it implies for an
    `_Atomic` object);
  - array-to-pointer and function-to-pointer decay;
  - conversion to `_Bool`;
  - null pointer constant to pointer, including `nullptr`;
  - pointer to and from integer;
  - pointer to pointer;
  - argument default promotions.
- Operators are resolved to typed forms:
  - signed or unsigned integer arithmetic at a stated width, and float or
    double arithmetic (and, from milestone 15, `long double` arithmetic in
    the target's format);
  - pointer plus integer, carrying the element size. For variably
    modified element types, the element size is a runtime expression;
  - pointer minus pointer, carrying the element size;
  - comparisons tagged integer, unsigned, float or pointer.
- Every floating-point arithmetic, comparison and conversion node in the
  scope of `FENV_ACCESS ON` says so, with an optional flag, so that a
  backend neither folds nor moves it and computes it in the dynamic
  rounding mode.
- `sizeof`, `_Alignof`, `offsetof`, enum constants and `_Generic` are
  resolved to constants or to the selected expression. `sizeof` of a
  variably modified type is a runtime expression over the saved bounds,
  and its operand is evaluated only when C requires it.
- Compound assignment, `++` and `--` keep their own node kinds. They record
  the computation type and the conversion back to the operand's type. On
  an atomic object they become atomic read-modify-write nodes.
- `&&`, `||`, `?:` and the comma operator keep their structure.
- Calls record the callee's function type. For variadic calls, they also
  record which arguments are variadic, and the promoted type of each.
- Struct and union values (assignment, argument passing, return) stay
  whole-object operations with known size and alignment.
- String literals become references to anonymous read-only global arrays,
  except where they initialise a `char` array.
- Bit-field reads and writes are explicit node kinds that refer to the
  composite table's layout. A volatile bit-field access records the width
  of its storage unit, so the backend reads and writes exactly that unit.
- Atomic operations are explicit nodes, each carrying its memory order or
  orders: `AtomicLoad`, `AtomicStore`, `AtomicExchange`, `AtomicRMW op`,
  `AtomicCompareExchange`, `AtomicFence` and `AtomicSignalFence`.
  - Compare-exchange records the success and failure orders separately,
    whether it is the weak or strong form, and the write-back of the
    observed value to the expected object on failure.
  - Plain operations on `_Atomic` objects become sequentially consistent
    atomic nodes. That covers `x = v`, `x++` and `x += v`, including
    pointer arithmetic, which scales by the element size.
  - The `<stdatomic.h>` generic functions, and the GCC `__atomic_*` and
    `__sync_*` builtins, map to the same nodes. Invalid order arguments
    (such as a release load) are rejected when they are constant.
  - An object that isn't lock-free on the target (by size or alignment)
    becomes a call to the generic `libatomic` entry points
    (`__atomic_load`, `__atomic_store`, `__atomic_exchange` and
    `__atomic_compare_exchange`, with size and order arguments).

**Sequencing**

The AST states the sequencing of every evaluation, and does not invent an
order where C leaves one open. `docs/AST.md` gives, for each operator, which
operand evaluations are:
- **sequenced**: the left operand of `&&`, `||`, `?:` and the comma
  operator before the rest, and the function designator and arguments
  before the call;
- **unsequenced**: the operands of `+`, `*`, `==`, assignment, and the
  arguments of a call with respect to each other;
- **indeterminately sequenced**: function calls with respect to other
  evaluations in the calling expression that are not otherwise
  sequenced.

The one order it chooses is that of the initialiser-list expressions of
C11 6.7.9p23, which C leaves indeterminately sequenced: each is evaluated
at its own step, in step order (decision 56).

The store of an assignment, or of a compound assignment, `++` or `--`, is
sequenced after the value computations of both operands, and that is
represented too. This is defined once per node kind, not as a per-node tag
that could contradict its operator, with one exception: the elementwise
builtin node's sequencing tag (`bare`, `wrapped`, `inPlace`,
milestone 16) gives its operands' order, so `x++` and `x` as its two
operands conflict under `bare` and `wrapped` and not under
`inPlace`; `docs/AST.md` states
the same exception. The backend may choose any order the
AST permits, and the interpreter can detect unsequenced conflicts (see
*Semantics*).

**Constants**
- Integer constants get the type that C11 6.4.4.1 dictates. In C23 mode,
  that includes binary literals and digit separators.
- Floating constants (decimal and hexadecimal) are converted to the
  correctly rounded binary32/binary64 bit pattern (and, from milestone 15,
  the target's `long double` format) using `lean-hardware-float`.
  Store the bits, not a host float. An `f` suffix rounds directly to
  binary32, never through binary64.
- Character constants and the UTF-8, `u`, `U` and `L` string prefixes are
  supported, with `wchar_t` taken from the target.
- Integer constant expressions and arithmetic constant expressions are
  evaluated wherever C requires a constant: array sizes, case labels,
  bit-field widths, enum values, `_Static_assert`, `_Alignas` and
  `constexpr` initialisers.

**Initialisers**
- **Static-storage and thread-storage initialisers** are recorded in two
  forms:
  - a **typed initialiser**: a designator-free tree following the object's
    type, giving each member and element's value, including which union
    member is initialised;
  - a **flattened** list of data items, each one of: a run of zero bytes;
    an integer of width 1, 2, 4 or 8 with its value; a float or double bit
    pattern; from milestone 15, a `long double` bit pattern in the target's
    format (on x86-64, the 10 bytes of the x87 value, followed by 6 bytes
    of zeros, which are its padding in the 16-byte slot); or a symbol address plus a byte offset. Together the items
    cover the object exactly, with padding included. Runs of zeros are
    always merged into a single item.

  The two forms must agree, which the checker verifies. Address constants
  must work, with offsets computed: `&x`, `&a[3]`, `&s.f`, function
  designators and string literals.
- **Automatic-storage initialisers** become an explicit, designator-free
  sequence of member and element initialisations in initialiser-list
  order (C11 6.7.9p19), with zero-filling made explicit. Each initialiser
  expression is evaluated at its own step, in step order (decision 56),
  one of the orders C11 6.7.9p23 permits.
- **Overridden initialisers.** When a designated initialiser overrides an
  earlier one for the same subobject, C11 6.7.9p19 allows the overridden
  expression not to be evaluated at all. The frontend does not evaluate
  it, and warns if it has side effects.

**Statements**
- Every C statement form is kept: labels, `goto`, `switch` with
  arbitrarily placed `case`/`default` labels, and `break`/`continue`.
- Local declarations with initialisers become declarations followed by
  initialisation statements at the point of declaration. A `goto` or
  `switch` jump past such a declaration (into its scope) skips the
  initialisation, and the object's value is indeterminate. This is
  represented explicitly, and is not an error unless the type is
  variably modified.
- **Object lifetimes are explicit.** Each block records the automatic
  objects whose lifetime it bounds. A compound literal at block scope is
  an automatic object whose lifetime is its enclosing block, and a
  compound literal at file scope is a static object.
- **Variable-length arrays:** a VLA declaration is a `VLAAlloc` node
  carrying its saved bounds, size and alignment. Every exit from the VLA's
  scope frees it. The exits are the end of the block, `break`, `continue`,
  `return` and `goto` out of the scope, and each one carries an explicit
  `VLAFree` for every VLA it leaves. A VLA allocated inside a loop body is
  freed on each iteration. A jump *into* the scope of a variably modified
  object is rejected, as C11 6.8.6.1 requires. Each of these is tested.
- Each function definition records:
  - its parameter list, with unique names;
  - for K&R definitions, each parameter's *incoming* type (the promoted
    type the caller passes) and its *declared* type (the type in the body,
    so `sizeof x` is `sizeof(float)` for a `float` parameter), with an
    explicit conversion at entry;
  - its return type;
  - whether it is variadic;
  - whether it is `inline` or `_Noreturn`.
- **Inline assembly** (from milestone 13). Each `asm` statement becomes an
  `Asm` node with:
  - its template string;
  - its output operands, each with a constraint string, a modifier
    (`=` or `+`) and an lvalue;
  - its input operands, each with a constraint and an rvalue;
  - its clobber list, including `memory` and `cc`;
  - its `volatile` flag.

  Constraints are parsed into a structured form. The documented subset is
  registers (`r`, `q`, `a`, `b`, `c`, `d`, `S`, `D` and `x`), memory
  (`m`), immediates (`i`, `n`), matching constraints (`0`–`9`) and early
  clobber (`&`), plus, on x86-64 only, `N` (an unsigned 8-bit immediate,
  0 to 255, as GCC defines it; the elaborator resolves it to `n`, or
  drops it when the operand is not such a constant and another
  alternative remains). Anything else, including `N` on AArch64, where
  GCC gives it a different meaning, is rejected with a diagnostic. Basic
  (operand-less) `asm` at file scope is a top-level `Asm` item. The
  interpreter reports `unsupported` for any program that executes an `Asm`
  node.

## Semantics

Write `LeanCFrontend.Interp`, an executable interpreter for the elaborated
AST. It defines what each node means, and it is a test oracle.

- **Memory model.** Memory is a set of allocations, each a sequence of
  bytes. A pointer is an allocation with an offset, and keeps its
  provenance. The model is rich enough to run the corpus, including:
  - copying pointers through `memcpy` and through `unsigned char` arrays;
  - unions;
  - bit-fields, through the composite table;
  - indeterminate values, which are tracked per byte.
- **Thread-local storage.** Each thread-local object is instantiated once
  per thread. The interpreter runs a single thread, so a program that
  creates threads produces `unsupported`.
- **Atomics.** Atomic operations act as sequentially consistent operations
  on one thread. Programs whose result depends on concurrent interleavings
  are out of scope.
- **Floating point.** All floating-point operations use `lean-hardware-float`'s
  C view, which leaves NaN payloads unspecified. Where a program's output
  depends on a NaN payload, every permitted payload is a permitted
  observation.
  Operations in `FENV_ACCESS ON` scope use the dynamic rounding mode and
  raise the exception flags, through `lean-hardware-float`'s operations
  with a rounding mode and flags; where C leaves a flag unspecified, a test
  of it is `unsupported`.
- **libc.** A model of the functions the tests need:
  `printf`/`puts`/`putchar`, `malloc`/`calloc`/`free`,
  `memcpy`/`memmove`/`memset`/`memcmp`, `strlen`/`strcmp`/`strcpy`
  (and the other string and memory functions behind the libc builtins),
  `abort` and `exit`, and `fesetround`, `fegetround`, `feclearexcept`,
  `feraiseexcept` and `fetestexcept`. Any other external call produces
  `unsupported`, never a guess.
- **Undefined behaviour** is detected and reported as `ub reason
  location`. The cases:
  - signed overflow, division by zero, and out-of-range shifts;
  - out-of-bounds, use-after-free, misaligned and null accesses;
  - reads of indeterminate values where C makes that undefined;
  - unsequenced conflicting accesses, using the AST's sequencing
    information;
  - violations of the effective-type rules, in the basic form of
    C11 6.5p6–7;
  - calls through an incompatible function type;
  - out-of-range float-to-integer conversions.
  - floating-point operations outside `FENV_ACCESS ON` scope while the
    rounding mode is not the default (C11 7.6.1p2).
- **Unspecified behaviour.** Where the AST leaves an order open, the
  interpreter either explores every order up to a bound or picks one per
  run from a seed. The result of a run is the *set* of permitted
  observations it found.
- **Outcomes.** Each run ends in one of these outcomes:
  - `exit n` with stdout;
  - `ub …`;
  - `unsupported …`;
  - `out-of-fuel`, after a configurable step budget runs out. It is
    distinct from every other outcome, and it is never counted as a pass
    or as a failure of the program.

A bounded run checks only the paths it executed. It does not certify that
a program is free of undefined behaviour. When the interpreter and GCC
disagree on a program the interpreter ran to completion without detecting
undefined behaviour, the mismatch is investigated as a frontend or oracle
bug.

## Proofs

- **Checker soundness.** Define `WellTyped : Program → Prop`, transcribing
  directly the typing constraints of C as they apply to *elaborated*
  terms. It covers:
  - each conversion node's source and target types are an allowed pair
    for its kind;
  - each operator node's operand types match its tagged arithmetic;
  - value categories are consistent;
  - every composite reference resolves;
  - every bit-field access matches the composite table;
  - local names are unique and scoped correctly;
  - every flattened initialiser covers its object exactly and agrees with
    the typed initialiser;
  - every jump respects the variably modified scope rule.

  Implement `checkWellTyped : Program → Except Error Unit` and prove
  `checkWellTyped p = .ok () → WellTyped p`. Write the checker
  independently of the elaborator: it re-derives each fact from the C
  rules, and never calls an elaborator function. The CLI runs it on every
  output and on every decoded JSON program, unless `--no-check` is given. A
  failure is an internal error, reported as a frontend bug. A well-typed
  program can still be wrong, for example by using the wrong conversion of
  the right type, so the checker does not replace testing.
- **Layout.** For every composite the layout function produces:
  - each member's offset is a multiple of its alignment, unless the
    composite is packed;
  - struct members don't overlap, except bit-fields that share a storage
    unit, whose bit ranges are disjoint;
  - zero-width bit-fields start the next unit as the target's rules say;
  - a flexible array member is at the end, with the size rounded as the
    ABI requires;
  - the size is a multiple of the alignment, and the alignment is the
    maximum of the member alignments and any `aligned` attribute (or the
    `packed` value);
  - every member lies within the size.

  State ordinary, packed, explicitly aligned and bit-field members as
  separate lemmas.
- **Integer constant typing.** The type chosen for an integer literal
  matches the table in C11 6.4.4.1 (and C23 6.4.4.1 in C23 mode), stated
  as a list of candidate types per suffix and base.
- **Float literals.** Converting a literal gives the bit pattern that
  `lean-hardware-float`'s rounding specification assigns to its exact value.
  That covers finite results, overflow to infinity and subnormals. Reuse
  `lean-hardware-float`'s theorems; don't restate rounding here.
- **Constant folding.** For a well-typed integer constant expression whose
  evaluation is defined, `constEval e = some v` implies the interpreter
  evaluates `e` to `v` in any environment and memory state. Also test this
  as a property on the corpus.
- **Initialiser coverage.** Merging zero runs preserves the bytes that the
  flattened initialiser denotes and its total size.

## Diagnostics

- **Errors.** Every constraint violation produces an error with
  `file:line:col` and a short message, as do all the unsupported features
  above. This includes implicit function declarations, implicit `int`,
  integer-to-pointer conversion without a cast, and incompatible pointer
  assignment (and conditionals with such operands, #473). `-fpermissive` downgrades exactly those four to warnings,
  and treats an implicit function declaration as a C89-style `int f()`;
  it also downgrades a string literal too long for the character array it
  initialises, which it then truncates, as GCC does by default (#45);
  pointer-to-integer conversion without a cast, which it then makes
  explicit in the AST, as GCC does with `-fpermissive`; and an escape
  sequence out of range for its character type, which it then truncates
  to the code unit's low bits, as GCC does by default (#78). One
  constraint violation is a warning in every mode, as GCC's
  -Wpointer-sign: a conversion as if by assignment between pointers to
  `char`, `signed char` and `unsigned char` with the same qualifiers
  (`conv.char-pointer-sign`, #418, approved for lvcc's WinQuake; C17
  5.1.1.3 requires only a diagnostic), converted as the cast would
  (docs/AST.md, *Conversions*).
- **Recovery.** Errors are not fatal. Recover at declaration and statement
  boundaries, keeping the typedef and scope state consistent so that later
  diagnostics are genuine. Report as many as reasonable, then exit with
  status 1.
- **Warnings.** Keep to a small, useful set: ignored attributes,
  overridden initialisers with side effects, enum values outside `int` in
  GNU modes, jumps past an initialisation, conversions that overflow
  in constant expressions, conversions between pointers to character
  types of different signedness (`conv.char-pointer-sign`, above), and
  uses of entities declared `deprecated`, as GCC 14's
  -Wdeprecated-declarations (`warn.deprecated`, #473; decision 85a).
- **Warning options.** `-Werror=NAME`, `-Wno-error=NAME`, `-WNAME` and
  `-Wno-NAME`, processed in order as GCC 14 processes them, for the GCC
  warning names whose diagnostics the frontend gives faithfully: the four
  default errors above (`implicit-function-declaration`, `implicit-int`,
  `int-conversion`, `incompatible-pointer-types`), `pointer-sign` and
  `deprecated-declarations` (`lean-cfront --warning-names`). GCC's other
  names are refused where they could make GCC reject what the frontend
  accepts, and accepted and ignored otherwise; bare `-Werror` and
  `-pedantic-errors` are refused (#473; docs/INTERFACE.md, *Warning
  options*).
- **Undefined behaviour.** The frontend does not diagnose runtime undefined
  behaviour. It must never miscompile code whose behaviour is defined.
- **Machine-readable output.** `--diagnostics=json` emits each diagnostic
  with a stable ID, a severity, a source range, the macro-expansion chain
  (with the built-in preprocessor) and any notes. Must-fail tests assert
  the ID, not the text.

## Outputs

- `--emit=json`: a documented, versioned JSON encoding of the elaborated
  AST, with a JSON Schema checked into the repository. Decoding refuses
  unknown versions. Decoding gives back the identical AST, and the decoded
  program passes the checker.
- `--emit=c`: prints the elaborated AST as C that GCC accepts with
  `-std=gnu17` (`-std=gnu2x` for C23 input). One exception: an
  elementwise builtin in a variably modified parameter bound that is
  printed in the declarator of an external-linkage inline-only
  definition has no valid lowering, and `--emit=c` refuses it
  (milestone 16); so does an elementwise builtin operand whose object a
  template would end early: a compound literal of the enclosing block,
  or a temporary with full-expression lifetime (milestone 16); and so
  does a definition whose moved parameter bound cannot keep its entry
  order with a later declarator bound (below). These three are the
  emitted-C refusals, defined here once, and every check that requires emitted C
  (Testing 2 and 6, the milestone exit, and the layout and static-data
  checks of `docs/AST.md`) expects the refusal for their fixtures. The lowering follows the bound's actual printing
  location, the call's sequencing tag and the definition's linkage:
  bounds the printer moves into the body (a K&R definition's, or an
  adjusted array parameter's outermost bound, `docs/AST.md`) keep their
  tag's template in every function kind: an `inPlace` bound (from
  readback, for example) keeps the in-place template even where a
  static helper could be referenced, since a helper would leave its
  operands unsequenced. Moving a bound must not reorder it with a later
  parameter's bound that stays in the declarator: when the moved bound
  has side effects a later declarator bound depends on (a `FENV_ACCESS
  ON` outer bound that sets `g`, before `int (*b)[g]`), or reads state a
  later declarator bound writes (`(int)__builtin_elementwise_minimum((float)g,
  100.0f)` before `int (*b)[(g = 0, 2)]`), or writes state a later
  declarator bound also writes (`g = 1` before `int (*b)[(g = 2, 2)]`,
  which would change the value the body sees),
  the printer moves the later bounds into the body too, in parameter
  order, where it can, and otherwise refuses the definition (an
  emitted-C refusal). The linkage only decides when the printer may
  strengthen a tag: in an ordinary function a `bare` bound uses the
  direct helper and a `wrapped` bound keeps the wrapper (a direct helper
  would read back as `bare`), and the in-place template is used for
  either only where no helper may be referenced (an external-linkage
  inline-only definition, its body's own builtins included), the one
  place the printer strengthens sequencing. An
  unflagged `bare` builtin has no GCC spelling, so in an ordinary
  function's body (a moved bound included, or
  `return __builtin_elementwise_minimum(x, y);`) it is printed as the
  helper call, which has the same sequencing and reads back as `bare`.
  - Conversions become explicit casts, and layouts are enforced with
    static asserts on `sizeof` and `offsetof` (and bit probes for
    bit-fields, see Testing).
  - Static data is printed from its typed initialiser, which keeps union
    members and pointers in their C form.
  - The output is a debugging and differential-testing aid. It is not the
    main correctness oracle.
- `--emit=summary`: a short, human-readable dump for debugging.
- `--print-cpp-command`: the exact external preprocessor command.
- As a library: `LeanCFrontend.elaborate : Env → String → (file : String :=
  "<input>") → Except (Array Diagnostic) Elaborated`. It is pure: the
  built-in preprocessor, the elaborator and the checker. `file` names the
  main file, whose directory is searched first for `#include "..."`.
  There is also an IO wrapper that reads headers from disk and returns
  the environment it used.
  - `Env` carries the `Target`, the dialect, the profile, the macros, the
    include paths and the header contents. It can be built without
    probing a host compiler.
  - An `Env` whose target is a built-in one can be serialised as JSON and
    replayed.
  - A thin `LeanCFrontend.elaborateOpts : Options → String → Except (Array
    Diagnostic) Program` sees only the frontend's own headers. It fails
    with `cpp.external-unavailable` when `Options` selects the external
    preprocessor.

CLI: `lean-cfront [options] file.c`. The options are the usual
`-I/-D/-U/-include`, `-o`, `-std`, `--target`, `--cpp`, `--emit`,
`--diagnostics`, `-fpermissive`, `--no-check` and `-w`. The exit status is
0 on success and 1 on errors.

Output is deterministic: the same input and options produce byte-identical
output, whatever the scheduling of parallel elaboration.

**Embedding C in Lean** (milestone 16). A separate library,
`LeanCFrontendEmbed`, imports `Lean`; `LeanCFrontend` itself does not.
- `include_c "f.c"` is a term elaborator. It elaborates the file with the
  built-in preprocessor in a pinned environment, and gives the elaborated
  program as a Lean literal, together with the environment's record.
  Consumers compile and prove that literal; they never re-elaborate.
- **The pinned environment.** An `Env` (`docs/INTERFACE.md`) built from a
  manifest. The manifest gives:
  - the target, dialect, profile and macros;
  - an ordered list of named include roots (for example a toolchain's
    header directories and the host's system directories), each a user
    or a system directory;
  - fixed values for `__DATE__`, `__TIME__` and every `__TIMESTAMP__`.

  The manifest names the roots and their roles, not their disk paths.
  A root's role (user or system) and whether it is on the search list
  are separate attributes, independent of search order, so a root off
  the search list still has a role.
  Each build binds the names to directories locally: the toolchain's
  roots from the toolchain in use, and the others from a machine-local
  binding that is never checked in or compared. So another user's
  checkout, with the same toolchain elsewhere, matches.
  The frontend's own headers, which it serves from memory, form a
  virtual root, `frontend`, in the position the search list gives them
  (`docs/INTERFACE.md`). Their bytes are hashed like any file. They change
  only with the frontend, which the module already depends on.
  The primary source belongs to a named source root, given in the
  manifest. A quoted include searches the including file's directory
  first, which is in a root, so every file found has a root-relative
  name. In pinned mode, an absolute name, or a lookup whose normalized
  path leaves every root (through `..` or a symbolic link), is an error.

  The external preprocessor is never used. Elaboration sees logical paths
  only: a root's name and a relative path. These appear in source
  locations, `__FILE__`, `__BASE_FILE__` and the canonical names that
  `#pragma once` compares. Disk paths are used only for lookup, so the
  literal does not depend on where a checkout is. A `#line` directive's
  filename is source text, so it is kept as written, even if absolute;
  only the paths the preprocessor forms itself are logical. Headers outside the toolchain, such as the
  host's glibc `<math.h>` that `lean.h` reaches, are not vendored: the
  record hashes them like any other file, so on a host whose headers
  differ, re-elaboration fails with an error naming the file. Profiles
  that put the Lean toolchain's bundled `include/clang` on the pinned
  search list need the built-in preprocessor to accept those headers
  (#213 reports `cpp.if-syntax` failures there), a prerequisite of
  those consumer profiles. For the
  profile with the elementwise builtins off, a minimal virtual `math.h`
  wrapper variant, selected by its own manifest-pinned setting (turning
  the builtins off alone keeps the full wrapper, so ordinary programs
  keep macros such as `isgreater`), defines only `isnan` and `signbit`, as helpers that
  test the bits directly with no floating-point pragmas (the current
  wrapper's helper bodies carry `FENV_ROUND` and `FENV_ACCESS`, which the
  compiler's intake rejects), and takes the rest from glibc's
  `<math.h>`: a milestone 16 deliverable requested by `lean-ffi-proofs`
  (its milestone 2), whose `lean.h` test stays downstream.
- **The record.** Every file read, as its root and relative path with the
  SHA-256 of its contents, and every lookup with its result, including the
  candidates found absent. Lookups are recorded at the preprocessor's
  shared lookup layer, so every route is covered: `#include`,
  `#include_next`, `#import`, `#embed`, `__has_include`,
  `__has_include_next` and `__has_embed`, including queries that only
  test existence. What is recorded is each query's effective answer,
  not just the path it resolved, together with the query's inputs, so
  replay recomputes the answer. For example, `__has_embed`'s answer
  depends on whether the resource it found is readable and nonempty, and
  on its parameters. For a readable, nonempty resource, `limit(0)` gives
  `EMPTY` and `limit(1)` gives `FOUND`. A readable empty resource gives
  `EMPTY`, and an unreadable one gives `NOT_FOUND`. So the record keeps
  the parameters, the resource's readability and emptiness, and the
  answer. Forced includes (`Env.preIncludes`) are listed in the
  manifest in order, each by root and relative path. In pinned mode
    they are direct reads of those files: there is no working-directory
  search before the search list, so no working-directory copy can
  shadow them. A forced file whose root is on the search list keeps
  that root's search-list slot and its system-header role, so its
  `#include_next` continues after that root (forcing
  `frontend/stddef.h` reaches the toolchain's `<stddef.h>`, not the
  wrapper again). A forced file whose root is not on the search list
  has no slot: its `#include_next` searches the whole list, as for any
  file not found through it (`docs/PREPROCESSING.md`), and its
  system-header role is its root's. The `Env` that pinned elaboration
  returns for replay keeps each forced include's resolved context (its
  root, its slot or none, and its role), not just the bare path that
  `Env.preIncludes` holds today, so pure replay recovers it. The Env
  JSON encoding changes with it, under a new Env format version (the
  current decoder rejects unknown fields): a `preIncludes` entry has two
  forms, an unresolved one (the name, searched in the working directory
  and then the search list, as an ordinary `Env.ofOptions` saved before
  preprocessing has it) and a pinned-direct one with those fields, so
  saving and loading an ordinary `Env` does not change which header
  wins, and the forced-include fixtures also
  run through a save and load of the `Env` before replay. A fixture
  forces `frontend/stddef.h` and checks the `#include_next` target, and
  another forces a file from a system root off the search list. Each file's canonical identity, which `#pragma once`
  and `#import` compare, is recorded as the root and relative path of its
  real path, and replay compares those too. Roots may overlap, so the
  identity uses the first root that contains the real path, in the
  manifest's canonical root order. That order lists every root, the
  source root included, and is separate from the include search list:
  naming a root as `source` neither adds it to nor removes it from
  `#include` or `#include_next` search; its own `search` setting
  (`docs/INTERFACE.md`) decides membership. Two lookups through different roots that reach the same
  file then get the same identity. So retargeting a symbolic
  link to a byte-identical copy is reported.
- **Which record.** This follows the API published on `main` (#225,
  `docs/INTERFACE.md`): in `include_c "f.c" using "M.json"`, the
  manifest path is relative to the directory of the Lean module that
  contains it, never to the process's working directory, so a package
  built on its own and as a dependency selects the same file; `f.c` is
  relative to the manifest's source root; and the expected record is
  `M.records/f.c.json`. The elaborator, the update command and
  Lake's check all use that one mapping (the published `update M.json
  f.c` takes the manifest path resolved from the module's directory, as
  the lakefile pattern passes it, not the literal operand from the
  package root), and the published
  manifest-local binding file (`M.local.json`, `docs/INTERFACE.md`), so
  two manifests in one package can bind the same root name to different
  trees, and two embedded files in one module are each checked against
  their own record.
- **The expected record** is checked in next to the manifest. It is
  written only by an explicit update command, never as a side effect of
  a build. Generated C (Lake's `c` facet output, the bootstrap's
  generated sources) has no checked-in source to record, so for a
  generated unit the consuming build runs the update command as an
  explicit step right after generation, writing the record as a build
  output that is not checked in, and compiles against it; the unit
  record hashes it, so a change between generation and compilation is
  still reported. Header drift before the update is not caught by that
  record, so the update runs only against an independently verified
  header tree (the pinned, hashed tree #236 provisions) or checks the
  header observations against a checked-in header expectation, and
  only the generated primary source's observations are new. That update step, after source generation and the
  verified-header selection, is an explicit prerequisite of
  kim-em/lean-verified-c-compiler#236's emitted-C and bootstrap exits,
  which #236 owns. The update command uses `elaboratePinned`'s observation path
  without the comparison, so it can create a first record or replace a
  stale one; `include_c` and the compiler always require a matching
  expected record. `include_c` without an expected record is an error. Otherwise
  it elaborates against the disk and compares: a file whose bytes differ,
  a lookup whose result differs (a file added earlier in the search list,
  or a missing resource that has appeared) or a manifest that differs is
  an error naming the first file or lookup that differs.
- **Bytes.** Files are bytes, and the built-in route reads them as bytes.
  There are two byte-oriented entries:
  - `elaborateBytes` is `elaborate` on a `ByteArray` source;
  - `elaborateBytesIO` is its recording form, as `elaborateIO` is for
    `elaborate`. It reads files from disk when the preprocessor asks for
    them, and returns the environment with their bytes added.

  `include_c` uses `elaborateBytesIO`, and the equivalence check runs
  `elaborateBytes` on the environment it returned. So a source with a
  non-UTF-8 byte in a comment hashes and elaborates the same way on both
  paths.
- **Pinned elaboration as a public operation.** `elaboratePinned` takes
  a manifest with its root-binding context (the manifest's directory,
  against which `package` roots resolve, and the selected Lean sysroot,
  against which `toolchain` roots resolve, both explicit inputs so a
  standalone compiler or replay checker binds exactly as `include_c`
  does), its expected record, the machine-local bindings, the
  primary source's identity (its root and root-relative path, which
  give `__FILE__` and the start of quoted-include search; two files with
  identical bytes differ in it) and the source bytes. It resolves the
  bindings, assigns logical paths, builds the `Env`, elaborates with
  `elaborateBytesIO` and checks the record, with the errors above. The
  record includes the primary identity and the SHA-256 of the supplied
  buffer, so a caller that passes different bytes for the same path is
  caught even when no file on disk changed (tested). It returns, with
  the AST, the exact set of files the preprocessor classed as system
  headers (`systemFiles`), since the compiler's intake prunes by
  system-header origin (`lean-verified-c-compiler` milestone 14) and
  per-declaration expansion-site bits are not a substitute. Pruning
  needs an occurrence-aware key, separate from the canonical identity
  that `#pragma once` and `#import` compare: one physical header reached
  once through a user root and once through a system root (two symlinked
  paths, say) has one canonical identity but two occurrences, and only
  the system occurrence's definitions may be pruned. So every global
  definition in the frozen AST, synthetic ones included (file-scope
  compound literals, which have no `DeclLoc`), carries a pruning origin:
  the occurrences of the files it was read from (root, root-relative
  path, inclusion index), each with its role. A definition merged from
  several contributions, such as a tentative `static int x;` in both a
  system header and the primary source, which elaboration merges into
  one, keeps every contributing occurrence, so the compiler sees the
  mixed origin and does not prune a user definition. It also returns
  every occurrence with its role, user ones included, since a set of
  system occurrences cannot show that a header also had a user
  occurrence that left no AST node; while per-definition origins are
  unavailable, the compiler's first-exit intake rejects a header with
  both roles from that list (a `[from lean-verified-c-compiler]`
  request on #236), and once it reads this milestone's frozen origins
  it prunes by origin instead. Pinned elaboration's own
  system-header checks use the same occurrence-aware classification,
  not the presumed-name set (today `elaboratePreprocessed` passes
  `Syntax.systemFiles` to elaboration, so a system header that takes a
  user file's presumed name with `#line` could exempt a user declaration
  from `--reject=asm-label`); the same-name fixture exercises such an
  exemption. The pure path shares that classifier: `elaborateBytes` on
  the returned `Env` classifies by occurrence too, and the same-name
  fixture runs through a saved and reloaded `Env` as well, so the
  equivalence check cannot pass with a replay that uses the
  presumed-name set. The presumed name, which
  `#line` can change and two files can share, is not used. `systemFiles`
  is the set of system occurrences. The classification is by token
  include context, at the expansion site (a declaration that a
  system-header macro emits in the primary source has a user origin,
  `docs/PREPROCESSING.md`, so its asm label is not exempt and it is not
  prunable): an occurrence's role, used for pruning and for
  profile exemptions, is system when the occurrence was reached
  through a system root (`-isystem`, the built-in system directories),
  except the primary source's own occurrence, which is user whatever
  the role of the root `source` names (`docs/INTERFACE.md` allows a
  system root there), so its declarations are never exempt or prunable,
  and `#pragma GCC system_header` does not change that role, as
  `docs/INTERFACE.md` says the pragma alone does not make a header
  eligible for exemptions. The pragma changes only the per-token
  provenance bit of the declarations after it (lenient diagnostics), so
  a header reached through `-I` with declarations on both sides of the
  pragma keeps a user role; a fixture checks declarations on both sides.
  The role is not taken from `Syntax.systemFiles`' marker-derived set,
  which can class a whole file as system after a flagged return from a
  nested include. Fixtures cover `#line` in a system
  header with a user file of the same presumed name, and one header
  reached through both a user and a system root. Some compiler intake
  checks need preprocessed text rather than the AST (today, from the
  compiler's driver: GNU case ranges, which elaboration can erase when
  empty; the C17 6.8.5p3 check on function declarators; the
  constant-expression overflow check made again without system-header
  leniency; remainders folded in constant expressions; pointers
  converted to `_Bool` in static initialisers; designators in
  initialisers of automatic objects with a volatile part; and members'
  written alignment specifiers, which the AST's effective alignment
  does not keep; braces inside attribute arguments, as in
  `aligned(_Alignof(struct { int x; }))`, whose hit and location are
  kept). The checks and the pruning policy stay with the
  compiler, which runs each at the same stage as its source path does
  (today GNU case ranges, constant-expression overflow, for-loop
  declarators, folded remainders and static initialisers before
  pruning, reaching unused system-header definitions too, and the
  volatile-designator check after it, with their system-header
  exceptions; any change of stage is a coordinated compiler policy
  change, the #192 round 21 item below). So the facts are kept for every definition
  of the unit, not only the kept ones. This frontend only
  records, in the frozen AST, the source facts each check needs: that a
  case range was written, a member's written alignment specifier, a
  designator list's written order, a folded or discarded remainder and
  so on. Facts that belong to no definition are translation-unit facts
  (a remainder in a file-scope `_Static_assert`, which leaves no AST
  node), and the outcome of the strict pass, re-elaboration without
  system-header leniency, is a fact too: clean, completed with a
  reported constant-expression overflow (with its diagnostic; a strict
  pass can fold a signed overflow the first pass did not report, and
  the source driver rejects that warning), or incomplete with its
  diagnostic. Elaboration can recover from an error and report an
  overflow later, so the fact keeps every overflow diagnostic and the
  first error, and the compiler applies its source path's precedence
  (overflow first), since the source path refuses a unit whose strict pass
  fails even with no overflow (`sizeof(void)` in a system header under
  `-std=c17`). A written alignment specifier on a declaration that
  produces no definition (GCC's `max_align_t` typedef) is a
  translation-unit fact too, with the declaration's printed shape and
  whether it occurs in a system header, since the compiler's exception
  for it matches the whole declaration and its occurrence. Checks the
  source path runs before parsing (the GNU case range, run first so
  that a later diagnostic such as a duplicate case cannot take
  precedence) need their facts even when elaboration fails, so
  `elaboratePinned`'s failure result carries the pre-elaboration facts
  as well as elaboration's diagnostic. Fact collection, the strict pass
  included, is part of the shared replay path, so `elaborateBytes` on
  the returned `Env` regenerates the same facts, and the save-and-load
  fixture compares a nonempty fact. Milestone 16 records the
  strict-pass outcome in the current, combined pipeline; when milestone
  18 splits typing from lowering (its design is on `main`), typing must
  carry that outcome and these facts in `TypedSource.Program`, so the
  pure `lower` reproduces the same AST (a lenient typing result alone
  does not supply a strict run's diagnostics, such as `sizeof(void)`
  rejected in a system header). That is a milestone 18 obligation, not
  a milestone 16 prerequisite. The
  exact list of facts and their encoding are agreed with the compiler
  before they are published, as the producer-first rule requires. `include_c` is built on it, and so is
  `lean-verified-c-compiler`'s pinned-environment `lean-cc -c` mode
  (its milestone 14), so the driver does not duplicate these rules,
  which its equivalence test checks. That test needs the compiler's
  source path to prune by the same occurrence roles, from this
  milestone's occurrence list (the compiler's first exit ships the
  occurrence-aware intake API, tested with supplied occurrence lists,
  and wiring its source path to this list comes after, through the
  compiler driver's built-in preprocessing path
  (kim-em/lean-verified-c-compiler#215, which #236 owns), since ordinary
  `lean-cc -c` consumes flattened text whose markers cannot recover
  expansion-site context, and passes the marker-derived `systemFiles`
  set to `Slice.prune`). The parity exit is scoped to the compiler's
  pinned-environment mode with the same manifest; ordinary unpinned
  `lean-cc -c` stays outside the comparison, since agreement on roles
  alone does not give parity (unpinned and pinned runs can differ in
  `__FILE__` or in the headers they resolve). That object parity is the
  compiler's downstream exit (#236), not a gate on this milestone; the
  milestone 16 deliverable is `elaboratePinned` itself, with a
  frontend-only test that `include_c` and a direct call agree on the AST and
  record, and that two files with identical bytes at different
  root-relative paths give different `__FILE__` values.
- **The freeze.** The literal is a `ToExpr` image of `Elaborated`
  together with what pinned elaboration returned besides: the
  `systemFiles` set, every include occurrence with its role and
  canonical file identity (so the compiler's occurrence-aware intake
  also works on an imported `.olean`: its first-exit fallback, which
  rejects a mixed-role header while origins are unavailable, and its
  origin-aware pruning, which uses the frozen origins; this repository's fixture checks that
  both roles, their shared canonical identity and an occurrence with
  no AST node survive import, and the rejection itself is tested in
  the compiler's suite), the freshly observed
  record (which
  `elaboratePinned` returns as well as checking it against the expected
  one, so the fixture compares what each path observed), and the
  sidecar locator (the owning module and both of `include_c`'s
  original operands, the module-relative manifest path and the
  source-root-relative primary path, so two embeddings of one `f.c`
  with different manifests get different locators), readable from an imported `.olean`; the
  sidecar resolver that maps a locator to its manifest and expected
  record is a public operation, taking the workspace's module source
  mapping (each package's source directory, custom `srcDir` included)
  as an explicit input, since a checker importing an `.olean` through
  `LEAN_PATH` may know only the artifact directory, and failing with a
  diagnostic when that mapping is unavailable, so that an independent checker such as
  `verified_extern`'s can reopen them (a `[from verified_extern]`
  request). The record revalidation that the Lake hook uses is public
  too. Lake runs it before cache selection, when the `.olean` may be
  absent: it replays the lookups against the checked-in expected
  record, which is among the module's inputs. A checker that already
  has an imported literal first checks the manifest's identity and
  compares the frozen observed record with the current expected record (a manifest-only change, such
  as a `-D` value, changes the AST without changing any file or lookup;
  Lake tracks the manifest as an input, but a checker reopening an
  imported `.olean` does not), then the full replay of every recorded lookup, misses included, with
  canonical identities and effective query answers compared as well as
  bytes, without elaborating (a bytes-only check would approve a record
  after an earlier search directory gained a shadowing header). It is
  one operation for Lake and that checker, so that checker can verify a
  frozen record without re-elaborating and without duplicating the
  rules. Decoding the literal gives back the identical value.
  Elaborating the same input with the same record and the same sidecar
  locator gives a byte-identical literal; two embeddings of the same
  input with different locators (two modules in one directory
  embedding `f.c` with the same manifest) agree on everything but the
  locator.
- **Rebuilds.** A documented lakefile pattern makes the manifest, the
  expected record and every recorded file inputs of the module that uses
  `include_c`. Lake must know every embedding of a module before an
  artifact-cache hit skips elaboration, so the pattern declares the
  module's complete list of `include_c` inputs, the declared operand
  pairs themselves being inputs of the module's trace (so removing a
  call from the list changes the trace even when two calls share one
  manifest), and elaboration checks that list against the module's
  actual `include_c` calls, failing on any one missing from it; the cache-hit fixture changes only the second
  of two embeddings' inputs, by making a newly present earlier lookup
  candidate for it (as in the shadowing case), so that only the replay
  catches it. It also makes a check that replays every recorded lookup,
  misses included, part of Lake's up-to-date decision. That check also
  hashes the raw bytes of every recorded file, with no newline
  normalization, before a module is reused, including on a hit in Lake's
  artifact cache. So a header that
  shadows another, added after a build, is reported by the next
  incremental `lake build`, even though no previously read file changed.
  The check also resolves the primary C file again with the same
  mapping as fresh elaboration (the manifest operand module-relative,
  the primary operand relative to the manifest's source root) under the
  current source-root binding, with the same containment checks as
  fresh `include_c` (the operand lexically inside the source root, its
  real path inside some declared root, `docs/INTERFACE.md`), and
  compares its recorded logical identity (root and root-relative path)
  and bytes with the recorded primary source: it rejects a containment
  failure or a change to that identity or those bytes, and accepts a
  physical relocation by itself (a rebind to a byte-identical checkout
  passes, as the two-checkout exit requires), so that a root rebound
  cannot pass while the operand resolves elsewhere (a `[from verified_extern]`
  request). This check is the public revalidation (*The freeze*).
- **`inline_c`** (#220) is `include_c` with the C source in the Lean file,
  between `⸨c|` and `⸩` or in a string literal (`r#"…"#`), elaborated by
  the same entries and checks, and frozen to the same kind of value, with
  the unit's bytes (as Lean reads the file, so with LF line endings)
  (`docs/INTERFACE.md`, *`inline_c`*):
  - the unit's logical name is the file `S.D.c` in the logical directory
    of the Lean file `S.lean` in a package root of the manifest, with `D`
    the declaration's name (or `_LnCm`, its line and column, outside
    one). A package root is relative to the manifest, so `__FILE__` and
    source locations do not depend on the checkout;
  - a quoted include searches the Lean file's directory first, which is
    that of the logical name, and is recorded like every lookup;
  - the expected record is in the manifest's `M.inline-records`, keyed by
    the logical name, apart from the primary files' records, and
    replayed by the same check. It has no observation of the unit, whose
    bytes Lake tracks in the Lean file. Only
    `lean-cfront-embed update-inline F.lean` writes it: it elaborates the
    file with a variable naming it, under which each unit reports its
    record in an error instead of reading the expected one, and writes
    the reports only if Lean reports no other error. The elaborator
    writes nothing, so a build with the variable set fails and writes
    nothing;
  - a C diagnostic in the unit is reported at its place in the Lean file
    (at `inline_c` after a `#line` directive).
- Nothing here knows about any particular header. Tests of particular
  headers (for example Lean's `lean.h`) belong to their consumers.

## Integration with the compiler core

The frontend exists to feed a downstream Lean compiler core, so the
interface between them is settled first.
- Write `docs/INTERFACE.md`, which states who supplies what across the
  interface:
  - symbol names and fresh identifiers;
  - definition, linkage, visibility and section facts;
  - composite layouts, which the core takes from the composite table and
    never recomputes;
  - target options;
  - static data.
- Keep the adapter that converts the elaborated AST into the core's input
  language on the core's side. The public types here don't depend on the
  core.
- An integration fixture lives here: a program with two translation
  units, an external call and initialised data, with a hand-built AST,
  that grows with each milestone. Running it through
  `lean-verified-c-compiler`, then GCC's assembler and linker, is a gate
  on that repository's milestones, not on this one's. Never build a
  stand-in compiler here.
- **End-to-end tests belong to `lean-verified-c-compiler`.** This repository's
  milestones are complete when their frontend-side tests pass: GCC, the
  interpreter and the `--emit=c` round trip (Testing). Each milestone here
  supplies the test programs, with their expected observations, that the
  matching `lean-verified-c-compiler` slice runs through the core. A
  milestone here never waits for a milestone of another repository to
  finish, and an end-to-end failure that `lean-verified-c-compiler`
  finds is reported here as an issue.

## Testing

Everything below runs in CI, per push or nightly. Test programs written
for this repository go under `tests/` (Apache-2.0).

1. **Unit tests:** lexer, preprocessor, parser and constant-evaluation edge
   cases. They include:
   - integer constant typing;
   - correctly rounded float literals, checked against `strtod` and
     `strtof` (called directly, never via a `double`);
   - the layout of tricky bit-fields and of packed or aligned structs.
2. **Differential testing.** For each test program, compare:
   - GCC: the original compiled with `gcc -O0`;
   - the core: the program through this frontend and the downstream
     compiler core, run by `lean-verified-c-compiler`'s tests for the
     features it supports (not a gate on this repository's milestones);
   - the interpreter: the elaborated AST run by `Interp`;
   - the round trip: `lean-cfront --emit=c` followed by `gcc -O0`
     (except for the cases that `--emit=c` refuses, the list in *Outputs*,
     whose fixtures expect that refusal), and, for the profile that
     `verified_extern`'s `clang` level uses, also followed by the
     Clang bundled with the pinned Lean toolchain at that level's pinned
     flags, since that level compiles the printed frozen AST with it (a
     `[from verified_extern]` request). That level prints the
     post-intake AST, which pruning changes, so the shared test profile
     is pinned and this suite includes post-intake fixtures (an AST
     with unused system-header definitions pruned); the end-to-end check
     through the facet stays downstream in `verified_extern`, so this
     repository gains no reverse dependency. For that profile the printer's output
     must be Clang-compatible: today it emits GNU `__atomic_fetch_sub` on
     an `_Atomic(int) *` for `lean_inc`'s relaxed subtract, which the
     pinned Clang rejects, so the atomic emission changes for that profile,
     with a standalone round-trip fixture of a relaxed atomic subtract
     here (tests of `lean.h` itself stay with its consumers, so the
     retained `lean.h` regression is `verified_extern`'s) (a `[from
     verified_extern]` request). The emission profile is an explicit
     input of the library printer, not only a CLI choice: a checked
     AST-to-C operation, which takes an AST (never source), returns the
     printer's emitted-C refusals (*Outputs*), and the Clang profile's refusal of
     elementwise builtin nodes, as errors rather than a plain `String`
     (that profile's fixture expects the error, not compilation or
     readback), and
     is shared by `--emit=c` and the facet that calls it on a frozen AST;
     the fixture uses that entry point. It also reads back that same
     Clang-profile text and checks the normalized AST (Testing 6), since
     a single-threaded run would pass even if the new atomic spelling
     changed `relaxed` to `seq_cst`. This repository's prerequisite
     for these fixtures is only the agreed flag profile; `verified_extern`
     switching its facet to the printed post-intake AST
     (kim-em/verified_extern#5) is downstream parity, which this
     milestone's sign-off does not wait for (the producer-first rule).

   The observations (stdout and exit code) must be permitted by the
   interpreter's set, and must agree among GCC, the core (where it runs)
   and the round trip, except where valid C permits several evaluation
   orders with different observations (two operand calls that each
   print): there each run must produce a permitted observation, and
   runs that make different valid choices need not match. For programs using milestone 16's elementwise
   builtins, the original-source reference is the bundled Clang. In the
   cases where that Clang departs from IEEE, the reference is instead
   the IEEE expectation, which the interpreter and the GCC-compiled
   round trip must both match. Where valid C permits several results, the test lists the
   allowed results explicitly. Cover at least:
   - a hand-written corpus of programs that together exercise every
     feature listed above (each in at least one runnable program), plus
     every diagnostic as a must-fail test;
   - Csmith and YARPGen (C mode) programs, fetched or built in CI. Run a
     fixed seed range and a larger random range in the nightly workflow.
     The interpreter must report no undefined behaviour on each generated
     program before a mismatch is investigated.
3. **Layout cross-check.** For every composite type in every test program,
   GCC's computed `sizeof` and `_Alignof` must match the composite table
   (the bundled Clang's, for programs using milestone 16's elementwise
   builtins),
   as must `offsetof` for every ordinary member. Bit-fields can't be
   probed with `offsetof`. For them, the generated probe zeroes an object,
   assigns chosen values to selected fields, and reads the object through
   `unsigned char`. It compares only the bits whose values C specifies,
   masking padding.
4. **Static data cross-check.** For every global in the corpus, compile the
   original with GCC (the bundled Clang, for programs using milestone
   16's elementwise builtins; GCC still compiles the emitted C) and
   compare per symbol:
   - the symbol's extent;
   - its defined bytes, ignoring padding where C leaves it unspecified;
   - its relocations, with the target and addend normalised.

   Handle `.bss`, common, thread-local (`.tdata`/`.tbss`) and undefined
   symbols explicitly. Never compare whole sections.
5. **Cross-translation-unit tests.** These are multi-file programs linked
   together. They cover:
   - `inline`, `extern inline` and `static inline` definitions;
   - tentative definitions merged within a file, with `extern`
     declarations of the object in other files (ISO C makes a tentative
     definition in more than one file undefined, and GCC's default
     `-fno-common` rejects it; tentative definitions become ordinary
     zero-initialised definitions, never common symbols, unless the last
     one has the `common` attribute);
   - common symbols (`__attribute__((common))`) in several files, and
     with an ordinary definition in another file, merged as the ELF
     linker does;
   - compatible redeclarations, and `extern` objects with incomplete and
     complete types;
   - weak symbols and aliases;
   - thread-local objects defined in one file and used in another.
6. **Idempotence and round trips.**
   - Elaborating the `--emit=c` output gives an AST equal to the original,
     modulo a normalisation documented in `docs/AST.md`. The
     normalisation covers source locations, fresh names, the casts and
     static asserts the printer adds, and initialiser form. It also
     ignores what the printed C cannot carry: declaration provenance
     (file hashes and system-header context) and per-declaration typedef
     spellings, which the printer expands. JSON and frozen literals keep
     exact equality of all of them. The printer has
     no special mode for this test. The cases that `--emit=c`
     refuses (the list in *Outputs*) are exempt from the emitted-C checks here; their
     fixtures assert the diagnostic, and JSON still round-trips.
   - The output is linear in the size of the program's types in memory,
     except for variably modified types. A type whose tree has more than
     256 nodes and no variable length array (but for `[*]` bounds in
     parameter types, which a file-scope typedef may spell, #445) is
     declared once, as a generated `typedef ... __lcf_tN;`, and printed by
     that name; another variably modified one is printed in full around the names of its
     other large components, so a chain of variably modified types (a
     `[n]` bound in every link) stays exponential in `--emit=c` (decision
     69 keeps this). The comparison lists every large type once, as
     `type Tk = ...`, variably modified ones included. The names are
     numbered by structure and by order of first use, so the output stays
     a fixed point and the round trip compares the same listing. Smaller
     types print as before (`docs/AST.md`, *Generated type names*).
   - `decode (encode p) = p` on every corpus program.
   - The `--emit=c` output always re-parses without diagnostics under
     the options the AST was elaborated with, except under a rejecting
     profile: the operand that the printer wraps in its own
     `__lcf_fenv_r` wrapper (the discarded-division fixture) emits C,
     and reading it back under `--reject=stmt-expr` expects the profile
     diagnostic; its ordinary AST round trip uses the options without
     that rejection. The AST and textual fixed-point checks for the
     elementwise `__lcf_fenv_r` wrapper apply only to profiles that
     reconstruct it; under the compiler's verified profile the wrapper
     stays a statement expression, and the expected outcome there is the
     profile diagnostic (with `--reject=stmt-expr`) or the unreconstructed
     AST (without). The same scoping covers a direct call of the flagged
     helper (an ordinary function's variably modified parameter bound):
     under the verified profile it stays an ordinary call, and the
     fixture asserts the retained helper call, not the builtin AST.
7. **Robustness.**
   - Grammar-based generation of random, mostly ill-formed programs.
   - Token-level mutation (delete, duplicate, swap) of the corpus.
   - A fixed adversarial set: expressions nested 10,000 deep, 1 MB string
     literals, a 100,000-case `switch`, 10,000 nested blocks, very long
     macro expansions, and deep typedef shadowing.

   Requirements: no panics, no crashes, a time limit per input, valid
   source locations on every diagnostic, and a clean "too deeply nested"
   or resource-limit diagnostic instead of stack exhaustion. Write the
   parser and elaborator so that recursion on depth the user controls is
   bounded or uses an explicit stack.
8. **Preprocessor agreement.** On the whole corpus and every header test,
   the built-in preprocessor's token stream must equal the external one's.
   Both run with the same predefined macros, include paths and dialect.
   Compare tokens and their presumed file and line, not whitespace. Also run each
   preprocessor's own unit tests for the cases where host compilers differ
   from the standard.
9. **Real code.** These must elaborate without errors, pass the checker,
   and pass each project's own tests through the `--emit=c` round trip
   (and, in `lean-verified-c-compiler`'s tests, through the core):
   - the SQLite amalgamation (`sqlite3.c`, public domain) and its shell,
     with a smoke query script;
   - Lua 5.4 (MIT), with its own test suite in the basic mode;
   - zlib (zlib licence), with its example and minigzip tests;
   - musl libc (MIT). Elaborate every C file in `src/` with musl's own
     headers. Files that rely on inline assembly or on unsupported
     features are excluded, with the reason for each listed. Then build
     the `--emit=c` output into a static library with GCC and run
     `libc-test` against it (building it with `lean-verified-c-compiler`
     and running `libc-test` is that repository's test);
   - Redis or curl, as a larger application. Pin a release whose licence
     is permissive, and record that licence: Redis up to 7.2 is BSD-3;
     later releases are not, so use 7.2.x or Valkey (BSD-3). curl is
     under the curl licence;
   - the c-testsuite single-exec tests, excluding any that need a feature
     this plan rejects. Keep the exclusions listed with the reason for
     each. Some c-testsuite test cases are LGPL (from TinyCC); they are
     fetched, never committed.

   Fetch these at test time at pinned versions with checksums. Never
   commit them.
10. **Headers.** A test that includes every C standard header available in
    glibc, in every dialect, and elaborates without errors or warnings. Run
    it in milestone 1 with an empty translation unit, and in every
    milestone after. A header that needs a feature scheduled for a later
    milestone is excluded until then, with the reason listed in the test:
    `<stdatomic.h>` before milestone 9, and `<complex.h>` (and the complex
    half of `<tgmath.h>`) before milestone 14.
11. **Performance and scaling.**
    - Elaborating `sqlite3.c` takes under 2 seconds on a typical CI
      runner, measured in calibration units (decision 92), and under 1 GB
      of RAM, in the nightly workflow.
    - Measure and record lexing, parsing, elaboration, checking and
      serialisation separately, on inputs of doubling size (including deep
      typedef shadowing and large sparse initialisers). Fail the nightly
      run if doubling the input more than 2.5× a phase's time, or if a
      phase is more than 25% slower than the stored baseline. On a shared
      CI runner these limits are measured as follows (decision 54,
      `tests/perf/scaling.py`):
      - Each time is the minimum of 5 runs. The runs are taken in rounds,
        and each round measures every size of a shape and a calibration
        workload. Baselines are in calibration units, one set per
        processor model.
      - The doubling factor is the median, over the rounds, of the factor
        the round measured. It is taken for each pair of adjacent sizes
        long enough to measure, per doubling. A phase fails only if every
        such pair exceeds 2.5, the smallest pair, the largest and those
        in between (decision 75): a step where the input outgrows the
        processor's caches affects the pairs that straddle it,
        superlinear work every pair. That step usually spans one pair,
        but it spans two on some runners, so three sizes are not always
        enough: a shape must reach past the step, with a pair beyond it,
        on every runner model. Its sizes are chosen from CI logs and
        from instruction counts, which double across a step. Every shape
        has at least three sizes; where only two are long enough to
        measure, their one pair decides.
      - So superlinear growth is caught only if every pair exceeds the
        limit. A phase that becomes quadratic after a pair within it
        passes, even over several doublings (factors 2, 4 and 4); a
        slowdown at the largest size is left to the baseline check.
      - Phases under 40 ms are not judged. A phase a shape is for (its
        target phases, `COVERED` in `scaling.py`) must be at least 40 ms
        at three sizes or more, so that it is judged on two pairs at
        least, or the shape fails, also when all its sizes are under
        40 ms. Other phases long enough at only two sizes are judged on
        their one pair.
      - Each baseline is taken at the shape's largest size, and each
        `measured:` line records that size: a log taken at other sizes
        is refused when the baseline is imported.
      - A failing shape is measured again, up to 3 times, and fails only
        if every measurement fails.
    - Techniques to use where profiling justifies them:
      - a lexer working directly on `ByteArray`;
      - a Pratt parser for expressions;
      - interned types with canonical identities;
      - persistent scoped symbol tables;
      - elaborating function bodies in parallel. Each body sees the file
        scope as of its position in the source, and string literals and
        lifted statics are merged in a deterministic order.
12. **Determinism.** Run the corpus twice, with different parallelism
    settings, and compare outputs byte for byte. From milestone 16, do the
    same for `include_c` literals, in two checkouts at different paths.
13. **Second target.** From milestone 12, the layout, static data and enum
    cross-checks also run for `Target.aarch64_linux` against
    `aarch64-linux-gnu-gcc`, and the round trip runs under
    `qemu-aarch64`.
14. **Staged elaboration oracle.** From milestone 18, `tests/staged/run.sh`
    hashes the AST JSON, the JSON diagnostics and the exit status of
    `--emit=json --diagnostics=json --cpp=internal` and compares them with
    hashes recorded by a binary built before the split. It does this:
    - on every C file of the corpus, for the default target, each with
      the dialect and the frontend flags its own suite gives it (a table
      in `run.sh`: `-fpermissive`, `--elementwise-builtins`, `-fcommon`,
      `--minimal-math`, `--reject=all` and the others, read as the suite
      reads them, and for the primary files of `tests/embed/fixture`,
      the dialect and include roots of their manifest, with its logical
      paths; not the target, `--cc`, `--cpp` or `-w`);
    - and each file again in every other configuration (dialect and
      flags) that some suite or Lean test elaborates it in, as its own
      entry, `PATH@OPTS` (`tests/staged/configs.py` gives them, by the
      suites' rules): among them `tests/profile/fail` with the
      `--reject=CLASS` of its `expect:` line, `--reject=all` and every
      other class rejected, so each rejected fixture's diagnostics, their
      IDs, severities and locations, are hashed; each program of the
      Lean profile completeness test under each class it finds there
      (`tests/staged/profile-classes.txt`, which that test checks on the
      host it was written on); `--erase-enums` for
      `tests/eraseenums` and `tests/interp/multi`; the other dialects of
      `tests/layout`, `tests/json` and `tests/staticdata`; the runs
      without a flag the owning suite gives; and, on the default target,
      `--target=x86_64-linux-ldbl64` where the profile and ldbl64 suites
      use it;
    - on the same files and configurations, but the x86-64
      `-mlong-double-64` fixtures and the configurations only the default
      target has, for `--target=aarch64-linux`, with the cross compiler
      (whose version the file records);
    - with `--realcode`, on every translation unit of the real code, each
      with its project's flags, and on the projects' excluded files, and
      again on the units some suite elaborates in another configuration,
      in it: `sqlite3.c` in the two other configurations of
      `tests/realcode/run.sh` (`--reject=atomics`, with and without
      `-DSQLITE_MEMORY_BARRIER=`), and SQLite's and Lua's units as
      `tests/cpp/agree.sh` elaborates them (`-DSQLITE_THREADSAFE=0`,
      `-DLUA_USE_JUMPTABLE=0`). Every project must hash all its units, or
      the run fails.

    The hashes depend on the compiler's and the host's system headers,
    and on the directory of the frontend's own headers: its path is in
    the output, and its length moves every offset after an include of
    one (offsets count the preprocessed text, line markers included). So
    `run.sh` pins that directory (`XDG_CACHE_HOME`), in every mode and on
    every host, to a path of one length, and replaces the path with
    `@HDRCACHE@` before hashing: the hashes do not depend on `$HOME`.
    Each file records the compiler and C library it was recorded with
    (the host compiler for the default target and the real code, the
    cross compiler for the second target), and marks each corpus entry
    that includes a header of the host, directly or through the
    frontend's own headers: found when recording, its preprocessed text
    names one by its absolute path in a line marker (a header that
    declares nothing the output names, such as `<stdbool.h>`, still
    moves the offsets after it), or its hash changes with the length of
    the path of the frontend's headers. With a different compiler, the
    corpus checks compare only the entries not so marked in the oracle,
    and the real-code check is skipped; each says so. A run of the
    frontend counts only when it ends as the frontend ends (0, or 1 with
    its diagnostics): a failure to launch it, a timeout, a crash, an
    uncaught exception or a panic fails the check and any recording,
    which is prepared in full and only then published.
    `tests/staged/selftest.sh` and `tests/staged/rerecord.sh` check the
    script's properties with stub binaries. A deliberate change of output
    re-records the hashes, all of them with `--update` or only the
    affected entries (corpus files, with all their configurations, or one
    configuration, and real-code units alike) with
    `--rerecord NOTE ENTRY...` (each oracle that records an entry, where
    this host has the compiler it was recorded with; `--rerecord-aarch64`
    for the second target alone), which adds the line `# NOTE` to each
    file changed, in a commit that lists the files whose hashes change
    and why.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-hardware-float`;
- `kim-em/lean-c-frontend`;
- `kim-em/lean-verified-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-verified-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-verified-asm`.

**`STATUS.md`.** Each repository keeps `STATUS.md` at its root on `main`,
and updates it in every merged PR. It has these headings:
- `Toolchain`;
- `Milestones complete`, as a list of milestone numbers from its
  `PLAN.md`;
- `Available`: each capability other repositories may depend on, with the
  commit where it first appeared on `main` and a one-line description of
  its interface;
- `Waiting on`: each thing this repository is blocked on, naming the
  repository and the request issue;
- `Notes for consumers`: interface changes and planned breaking changes.

Read another repository's status with
`gh api repos/kim-em/<repo>/contents/STATUS.md -H "Accept: application/vnd.github.raw"`.

**Requests.**
- **Asking.** If you need something from another repository that isn't
  listed under its `Available` heading, open an issue there:
  - title `[from <your-repo>] <what you need>`, with the label
    `cross-repo`;
  - the exact interface you need;
  - which of your milestones it blocks.

  Check first that there isn't already one, and don't open duplicates.
- **Answering.** Read your own open `cross-repo` issues at the start of
  each working session and before opening each PR. Reply to each one
  with the milestone in which you'll provide it, or with a question.
  Prioritise requests that block someone else's current milestone.
- **Closing.** When the capability lands on `main`, close the issue with
  a comment giving the commit, and add the capability to `Available`.

**When something you need isn't ready.**
1. Work on something else in your plan that isn't blocked: a later
   milestone's independent parts, proofs, tests, documentation or
   performance. Record the blocker under `Waiting on`.
2. Don't build a stand-in for another repository's deliverable, unless
   your plan explicitly allows one. Two stand-ins are allowed:
   `lean-c-frontend`'s temporary floating-point module, and
   `lean-verified-c-compiler`'s milestone-1 hand-built AST and
   assembly-text printer.
3. Only if *everything* left in your plan is blocked, wait. Poll the
   dependency's `STATUS.md` and issues every 30 minutes, using your
   harness's facility for waiting on a condition, or a background
   `until …; do sleep 1800; done` loop. Never busy-wait. Resume as soon as
   the dependency is available.
4. If you have been completely blocked for more than 24 hours, say so at
   the top of `STATUS.md`, and keep polling.

**Consuming another repository.**
- Depend on it through Lake, pinned by commit in `lake-manifest.json`,
  never through a local path.
- Move the pin forward in a separate PR, only to commits that are on the
  producer's `main` with green CI.
- When a producer announces a breaking change under `Notes for
  consumers`, adapt to it in that same kind of separate PR.

**Kraken.**
- `lean-verified-asm` and `lean-verified-c-compiler` build against the
  `kim-em/kraken` branch that *Ground rules* names, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- After that, Kraken is the `lean-verified-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-hardware-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 4 | nothing: a stand-in for `lean-hardware-float` 6 and 7 (literals, C view) is used until they exist, and replaced when they land |
| `lean-verified-asm` 1 | the Kraken branch |
| `lean-verified-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-verified-asm` 3 (SSE instructions) | `lean-hardware-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-verified-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-hardware-float` 7 |
| `lean-verified-c-compiler` complex slice | the complex AST, layout and interpreter of `lean-c-frontend` 14, published on its `main`; the agreed complex entry in `docs/PROFILE.md`; the floats and varargs slices; `lean-verified-asm` 5 (the shared SysV classifier) and 8 (the proofs of its varargs prologue), unless the core proves those itself |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-verified-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-verified-asm` 10 and 11 |
| `lean-verified-c-compiler` 14, first exit (the C-level part) | nothing from another repository (it tests the mixed-role rejection with supplied occurrence lists); obtaining occurrence roles from real preprocessing, and testing origin-aware pruning, wait on `lean-c-frontend` 16 |
| `lean-verified-c-compiler` 14, slices that do not consume the frozen-AST API (memory-aware contracts, contract libraries, foreign storage announcements, the source FOLLOWUP-7 step) | nothing from another repository |
| `lean-verified-c-compiler` 14's image-check part, initial exits (`toImage`, the frozen-AST compile API, the AST-only image check, the loaded-call fixture; kim-em/lean-verified-c-compiler#293, which owns this row) | this repository's published freeze (#225) through the first CFrontend repin; not #200's outstanding deliverables |
| #293's origins follow-up (origin-aware frozen compile and replay, which `verified_extern` milestone 8 needs) | this milestone's per-definition origins (#200), through the later repin to the commit that completes milestone 16 |
| `lean-verified-c-compiler` 14, the exits that consume the frozen-AST or pinned-elaboration API (as kim-em/lean-verified-c-compiler#236's Coordination row scopes them; not the inih or ordinary Lake PIE exits) | `lean-c-frontend` 16; for the emitted-C exit (and milestone 12's bootstrap), also elaboration of GNU static flexible-array initialisers (`.m_data = "hello"` in a `lean_string_object`, which this frontend rejects today as `unsupported.flexible-init`), a separate deliverable not part of milestone 16, requested in #214, which those gates need in the compiler's pinned revision (with a follow-up repin if it lands after the CFrontend repin); and the compiler-side prerequisites that kim-em/lean-verified-c-compiler#236 owns (milestone 14, *Prerequisites*): its driver's built-in preprocessing (kim-em/lean-verified-c-compiler#215) and pinned-environment modes, for the frozen-AST versus source parity exit and for the builtins-off emitted-C fixtures and bootstrap, and the lvcc CFrontend repin PR (to be opened, targeting published `main`), then a later repin to the frontend commit that completes milestone 16 (not a gate on this repository's publication or the compiler's first exit) |

`lean-verified-c-compiler` milestone 1 unblocks `lean-verified-asm`'s
integration gate, so it goes first. End-to-end tests of
`lean-c-frontend`'s features belong to `lean-verified-c-compiler`'s
milestones: no
`lean-c-frontend` milestone waits for another repository.
`lean-hardware-float` milestones 3, 6 and 7 unblock the most
work in other repositories, so they take priority within its plan.

## Milestones

1. **Skeleton and integration contract:** Lake project, `LICENSE`, CI, the
   CLI stub, and the pinned external preprocessor invocation. Also the
   header smoke test and this repository's side of `docs/INTERFACE.md`.
   This milestone doesn't depend on any other repository.
2. **Lexer and parser:** the full accepted C17 grammar and GNU extensions,
   with source positions and parser-level round-trip tests. The robustness
   fuzzing harness. The two-translation-unit integration fixture, with
   its hand-built AST, for `lean-verified-c-compiler`'s skeleton to run (see *Integration
   with the compiler core*).
3. **Target, types and declarations:** the `Target` record and its x86-64
   instance, types with standard kinds, declarations, scopes, linkage,
   inline semantics and layout. The layout proofs. The layout and enum
   cross-checks passing.
4. **Expressions:** typing and explicit conversions, sequencing, constant
   evaluation and float literal conversion via `lean-hardware-float`. The
   `WellTyped` judgement and the checker, with its soundness proof. The
   integer constant typing and float literal proofs.
5. **Statements, functions and initialisers:** including lifetimes, both
   initialiser forms and K&R parameters. `--emit=c`, the hand-written corpus
   differential tests, the static-data and cross-translation-unit tests,
   and idempotence.
6. **Semantics:** the interpreter and its libc model, three-way
   differential testing, Csmith and YARPGen with UB screening, and the
   constant-folding and initialiser proofs.
7. **Interfaces and real code:** JSON encoding and decoding with its
   schema, `docs/AST.md`, machine-readable diagnostics and recovery.
   SQLite, Lua, zlib, musl, Redis/Valkey or curl, and c-testsuite all
   pass, and the performance and scaling targets are met.
8. **Dialects:** C17 defect resolutions documented and tested, and the C23
   subset (apart from `#embed`).
9. **Threads and atomics:** `_Thread_local`/`__thread`, `_Atomic` and
   `<stdatomic.h>`, and the atomic builtins. Drop `__STDC_NO_ATOMICS__` and
   `__STDC_NO_THREADS__`. Supply test programs with distinct per-thread
   values in two threads, for `lean-verified-c-compiler` to run once its
   TLS and atomic code paths (which need `lean-verified-asm`) exist.
10. **Variably modified types:** VLAs, pointers to VLAs, VLA typedefs and
    parameters, runtime `sizeof`, and scoped cleanup on every exit. Drop
    `__STDC_NO_VLA__`. (`lean-verified-c-compiler`'s VLA support needs
    `lean-verified-asm`'s dynamic stack area.)
11. **Built-in preprocessor:** including `#embed`. It passes the
    agreement test on the whole corpus and the headers, and becomes the
    default.
12. **Second target:** `Target.aarch64_linux`, with its cross-checks.
13. **Inline assembly:** `Asm` nodes, constraint parsing for the
    documented subset, `--emit=c` round trip of `asm` statements, and the
    differential test programs that `lean-verified-c-compiler`'s inline-asm
    slice runs.
14. **Complex arithmetic:** `float _Complex` and `double _Complex` (C11
    6.2.5, 6.3.1.6–6.3.1.8, Annex G as GCC applies it by default), their
    layout in `Target`, GNU imaginary constants (`1.0i`), `__real__`,
    `__imag__` and `__builtin_complex` (for `CMPLX`), conversions,
    arithmetic, equality, constant evaluation and static initialisers.
    Multiplication and division handle infinities and NaNs exactly as GCC
    does by default, established by black-box tests. `WellTyped`, the
    checker and its proof, the interpreter, `--emit=c`, JSON and the
    complex half of the own `<tgmath.h>` cover them, and `<complex.h>`
    elaborates. Drop `__STDC_NO_COMPLEX__`. Supply test programs for
    calls and returns of complex values, which `lean-verified-c-compiler`'s
    complex slice
    (the SysV and AArch64 conventions for complex values) runs.
15. **`long double`:** values of the target's `long double` format, x87
    80-bit extended on x86-64 (64-bit significand, under Linux's default
    precision control) and IEEE binary128 on AArch64, using the models
    `lean-hardware-float` provides for them (its issue #57). This covers
    literals, the usual arithmetic conversions, conversions to and from
    every arithmetic type, arithmetic, comparisons, constant evaluation
    and static initialisers, `WellTyped`, the checker and its proof, the
    interpreter, `--emit=c` and JSON. Conversions to and from
    `__int128` and `unsigned __int128` are exact (correctly rounded), from
    `lean-hardware-float` primitives, never through `double`. The AST tags
    the new arithmetic and data items explicitly (`docs/AST.md` gives
    their JSON), and the checker verifies them as for `float` and
    `double`. Each is differentially tested against GCC on both targets,
    and literals against `strtold`. `--reject=long-double` keeps its whole
    contract: it rejects `long double` written anywhere in the program,
    including uses that produce no value (`char a[sizeof(long double)];`),
    for consumers that cannot compile them. `long double _Complex` stays
    rejected.
16. **Embedding C in Lean** (see *Outputs*): `include_c`, the pinned
    environment and its record, and the freeze; typedef names as a stable
    AST field; declaration provenance with file hashes; optionally the
    elementwise builtins. Adoption prerequisite (not a release gate:
    the milestone publishes on `main`'s toolchain, and the shared-toolchain
    rule above applies when the packages are built together): `main` is
    on `v4.38.0-rc1`, and the compiler followed
    (kim-em/lean-verified-c-compiler#253, merged, which also aligned its
    `hardwarefloat` with this repository's, so that step is done), while
    `asm_extern` stays on `v4.37.0`; two toolchains ship different
    `lean.h` bytes, so a record generated against one fails against the
    other, and Lake resolves one revision per package. Adoption is per
    package loaded: a build that loads the compiler with this milestone
    still needs the lvcc CFrontend repin PR (to be opened), then a later
    repin to the frontend commit that completes this milestone, whose scope
    kim-em/lean-verified-c-compiler#236 owns (milestone 14,
    *Prerequisites*). A build that loads `asm_extern` with
    this milestone, with or without the compiler, needs `asm_extern`'s
    move (kim-em/asm_extern#121) and a `hardwarefloat` with
    `X87.arithReg`: #121 leaves `asm_extern` on a `hardwarefloat`
    without it, so such a workspace also needs `asm_extern`'s
    `FloatBridge` ported to the frontend-compatible `hardwarefloat` and
    its replay pin aligned, and, since `asm_extern` gets `hardwarefloat`
    through Kraken, a Kraken pin that carries the shared `hardwarefloat`
    revision (#121's still requires `4fb1f870`); one that loads the
    compiler too also needs that to be one Kraken commit shared with
    the compiler, which #121 does not give (verified_extern#5's
    milestone 5 request). These are adoption prerequisites, not
    publication gates. Exit criteria:
    - a file including headers from two roots, and using `__FILE__`,
      freezes to byte-identical literals in two runs and in two checkouts
      at different paths;
    - changing one byte of a header, or adding a file earlier in the
      search list, is reported with that file's name, both on a fresh
      build and on a second incremental `lake build`;
    - a missing expected record is an error, and only the update command
      writes one;
    - the decoded literal's AST equals `elaborateBytes` on the same
      input, its `systemFiles` set equals the classifier's result on
      that input, and its role-tagged occurrence list, with canonical
      identities, equals the saved-environment replay's (a user
      occurrence that leaves no AST node still matters to the
      mixed-role rejection);
    - for each drift case (a header's line endings changed, an earlier
      lookup candidate added), start from a clean tree with no local
      module output and a populated Lake artifact cache, and observe
      that the module is restored from the cache when nothing has
      drifted. Then make the drift and build again in a fresh build
      directory with no local output and the same cache, and check that
      the restore is refused;
    - a provenance fixture asserts the actual system-header bit and
      digest of each `DeclLoc`: a declaration produced by a macro defined
      in a system header and expanded in user code, and a `#line` name
      that differs from the file that supplied the bytes;
    - JSON round-trips typedef names and provenance, and a parameter
      written with a typedef is distinguishable from one written as its
      expansion, including an array typedef adjusted to a pointer and a
      function redeclared with different spellings;
    - with the elementwise builtins, each is differentially tested
      against the Clang bundled with the pinned Lean toolchain (the
      reference for programs that use them), and the `--emit=c` round
      trip runs under GCC (except the refused cases, *Outputs*,
      which assert their diagnostic and round-trip through JSON), with
      the AST round trip of Testing 6 and the textual fixed point (emitting the emitted C again gives identical
      text, helpers included, with either preprocessor), both under
      Testing 6's profile scope: under the verified profile with
      `--reject=stmt-expr` the wrapper's rejection on readback is the
      expected outcome, and there is no second emission to compare. Signed
      zeros and NaNs are asserted against `lean-hardware-float`'s IEEE
      results and flags directly. Where that Clang departs from IEEE
      (it can return a signaling NaN unquieted, and raise invalid for a
      quiet NaN), the test follows IEEE and `docs/` records the
      discrepancy (Testing 2).
    - **Open for the implementing PRs** (implementation decisions, not
      design; each is settled in the PR of the issue named):
      - #195 (builtins): a parameter bound the printer moves into a
        function body, inline-only or ordinary (`docs/AST.md`), keeps
        the file-scope `FENV_ACCESS` state, which the body can override;
        how the emitted entry evaluation keeps its state apart from the
        user body, with fixtures of both kinds where they differ;
      - #195 (Testing 2, 3 and 4): the bundled Clang oracle for units using
        the builtins also covers their unrelated GNU constructs, where
        the compilers disagree (`sizeof((0, s.f))` for an
        `unsigned f : 3` bit-field: GCC 1, as `docs/AST.md` specifies,
        Clang 4); either those constructs keep the GCC expectation or the
        Clang-backed fixtures are limited to constructs both agree on;
      - #195: elaboration reconstructs a bare generated-helper call in a
        declarator bound (not only inside the wrapper), and the bound
        fixture asserts the returned AST's flag and the textual fixed
        point;
      - #192 (round 21): the sidecar resolver's input is a module-to-source
        mapping, since a package's targets can have several roots;
      - #192 (round 21): which intake checks run before pruning (today
        `Driver.frontendSlice` also runs the for-loop declarator,
        folded-remainder and static-initialiser checks before
        `Slice.prune`), agreed with the compiler;
      - #192 (round 21): the static-initialiser check is a token
        allowlist (it rejects `int x = E;`), so the facts keep the
        initialiser's tokens or the policy changes with the compiler;
      - #192 (round 21): a quoted include resolved beside its includer
        inherits the includer's role, apart from the pragma's bit;
      - #192 (round 21): `__has_embed` checks unsupported parameters
        (`NOT_FOUND`) before the resource's bytes, and replay keeps that
        order;
      - #195 (round 21, scoped in round 22): in a definition that may
        reference a static helper, a moved flagged bound tagged `bare`
        whose result could be folded uses the `volatile`-result helper,
        not the wrapper, and reads back as `bare`, keeping the call's
        sequencing; a bound already tagged `wrapped` or `inPlace` keeps
        its own template (Outputs); the inline-only case keeps the
        in-place lowering, and its fixture checks the flag survives;
      - #195 (round 22): the Testing 6 readback keeps dialect, target and
        feature settings but not forced includes and other preprocessing
        inputs already applied (`-include pre.h` defining a static would
        be redefined);
      - #192 (round 22): which context controls dialect leniency (the
        pragma's per-token bit) and which controls pruning and profile
        exemptions (the occurrence role), with the pragma fixture
        checking `sizeof(void)` after the pragma under `-std=c17`;
      - #192 (round 22): the update command writes a record for any unit
        that preprocesses, even if elaboration fails, so the case-range
        precedence can be exercised;
      - #195 (round 24): template helpers are dropped by the normalization
        only when every reference to them was reconstructed; a helper also
        called through a function pointer stays;
      - #195 (round 23): an ordinary body's discarded bare flagged call
        uses the `volatile`-result helper, reading back as `bare`, or the
        plan states why it takes the wrapper;
      - #195 (round 21): the Testing 6 round-trip options where emission
        loses a profile exemption (a system-header asm label under
        `--reject=asm-label`), keeping same-profile checks for the
        builtin templates;
      - #195 (round 25): a moved bound that already carries an `inPlace`
        tag keeps the in-place lowering in every function kind; the
        helper-call form applies only where the printer may strengthen a
        tag, never where it must preserve one; and the tag also constrains
        placement, so a reconstructed `inPlace` outer bound (from a
        `__vla_bound_paramK` assignment) stays in the body rather than
        returning to the declarator (round 34);
      - #195 (round 25): same-option readback of a GNU case range in a
        system header under `-std=c17` either keeps the dialect allowance
        in the output (`__extension__`) or reads back under a GNU dialect,
        keeping the strict checks for the builtin templates;
      - #195 (round 26): the Testing 6 printed-C normalization drops the
        pruning origins (synthetic globals included), which JSON and the
        frozen literal keep;
      - #192 (round 28): whether an include suppressed after lookup by
        `#pragma once` or an include guard counts as an occurrence (so a
        header reached through a system root and then a user alias is
        mixed-role), with a freeze fixture for that case;
      - #195 (round 29): the fallback fixture's NaN case reads payload
        bits, which the interpreter reports as `unsupported nan-payload`;
        either the interpreter gains that read or the case has a separate
        oracle (GCC and the core's agreement);
      - #192 (round 35): the volatile-initializer check scans tokens
        conservatively (a C23 attribute inside a `sizeof` struct can
        trigger it), so the facts keep enough token evidence to replay it,
        or the check changes on both paths with the compiler;
      - #192 (`include_c` and the freeze): the C normalization of
        Testing 6 drops the source-only intake facts, which JSON and the
        frozen literal keep exactly;
      - #192: a fixture with an independent expected result for a
        construct elaboration erases (an empty GNU case range), checking
        that its fact survives freezing.

17. **Source fidelity** (see *Pipeline*): tokens with spelling ranges
    and expansion chains from the built-in preprocessor, preprocessed-text
    ranges and presumed lines from the external one, first and last
    tokens on every concrete syntax tree node, and `paren` nodes. Exit
    criteria: the reconstruction test passes on the corpus and real code
    with both preprocessors (the source-text checks with the built-in one
    only), including pasted, stringised and `__LINE__` tokens, mixed
    macro and file pieces, and an `#include` inside an initialiser; the
    structural round trip still passes; and Testing 11's per-phase time
    limits and the `sqlite3.c` RAM cap still hold.

18. **Staged elaboration** (see *Pipeline*): typing and lowering as
    separate stages, `typeSource`, and `--emit=typed-json`. Exit
    criteria: on the whole corpus and real code, every accepted input
    gives byte-identical AST JSON before and after the split (but for
    decision 56's deliberate change: no `__initv` temporaries, each
    initialiser value at its own step, and the later temporaries and
    objects numbered without them; and decision 77d's, the only other
    exception: the generated names numbered within their owner and role,
    issue #405, a renaming that `tests/staged/bijection.py` checks keeps
    every reference bound to its definition, inside types too, with
    everything else, declaration order, positions, diagnostics and exit
    status, equal, on every oracle entry re-recorded for it; the
    comparison is of the split itself, so an output change a later
    issue makes on purpose, recorded in an oracle note naming it, is not
    a difference, decision 90), and every
    rejected or warning fixture gives the same diagnostic IDs, severities
    and locations (with the same reading, decision 90); lowering reports no source diagnostics; and the typed
    source tree's JSON round-trips and keeps typedef names, spans and the
    constructs as written, with the temporaries above (*Staged
    elaboration*) made and named by lowering;
    `TypedSource.Program` and `lower` are public
    Lean API, and a theorem states, for every elaboration entry point,
    that a successful result's program `p` satisfies `lower t = .ok p`
    for the `t` that `typeSource` gives on the same input, with the
    diagnostics as described in *Staged elaboration* for the entry points
    that return diagnostics (`elaborateOpts` returns only the program,
    docs/INTERFACE.md).

## Definition of done

- Every item in Testing passes in CI on main, and every theorem in Proofs
  is proved.
- `docs/AST.md` fully describes the elaborated AST, its sequencing rules
  and its JSON encoding. `docs/INTERFACE.md`, `docs/PREPROCESSING.md` and
  `docs/DIALECTS.md` are complete. `README.md` explains how to build, run
  and test.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]`, apart from the
  `IO` primitives from core.
- Every exclusion from a test suite is listed with its reason. None of
  them hides a bug in a supported feature.

## Non-goals

- `_Imaginary`, GNU integer complex types, and `long double _Complex`
  values (`float _Complex` and `double _Complex` arrive in milestone 14).
- `_BitInt`, decimal floating point, and the C23 features not listed under
  *Dialects*.
- Concurrency semantics. The interpreter runs a single thread, and the
  frontend's job for atomics is to pass the memory orders through
  faithfully.
