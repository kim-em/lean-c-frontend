# Dialects

`-std=c99|c11|c17|c23` selects an ISO dialect. `-std=gnu99|gnu11|gnu17|gnu23`
selects the same dialect plus the GNU extensions. The default is `gnu17`.

| Option | `__STDC_VERSION__` | GNU extensions |
|---|---|---|
| `-std=c99` (`c9x`, `iso9899:1999`, `iso9899:199x`) | `199901L` | no |
| `-std=gnu99` (`gnu9x`) | `199901L` | yes |
| `-std=c11` | `201112L` | no |
| `-std=c17` | `201710L` | no |
| `-std=c23` | `202311L` | no |
| `-std=gnu11` | `201112L` | yes |
| `-std=gnu17` | `201710L` | yes |
| `-std=gnu23` | `202311L` | yes |

In the ISO dialects, a GNU extension (empty initialiser braces before C23,
for example) is an error, except:
- after `__extension__`;
- in a system header (a file that the line marker that included it flags
  with 3: not a program's file that merely expands a system header's
  macros; `docs/INTERFACE.md`, *Elaboration profiles*).

GCC's `-pedantic-errors` behaves the same way. So does `return e;` with
a `void` expression `e` in a function returning `void` (#231; docs/AST.md,
*Statements*), which GCC accepts in every `-std` without
`-pedantic-errors`. The tests in `tests/elab`
check every such rejection against GCC.

A string literal in parentheses that initialises a character array
(`char s[3] = ("ab");`, in braces or as a member's or an element's
initialiser too) is an extension (C11 6.7.9p14 names the literal,
"optionally enclosed in braces"): an error in the ISO dialects outside
system headers (`init.string-paren`, "array initialized from
parenthesized string constant", reported at the start of the initialiser,
or at the brace around it), as with GCC 14's `-pedantic-errors`
(black-box tests, #349; docs/AST.md, *Arrays initialised from an
expression*). An `__extension__` that the initialiser begins with does not
make it an exception (`char s[3] = __extension__ ("ab");` and `(__extension__
"ab")` are errors, `__extension__ "ab"` is not); one before the declaration,
or before an enclosing expression, does.

The rule applies in the built-in preprocessor's directives too (#626,
#603): a binary constant before C23 and a GNU escape in a character
constant in an `#if` operand, and a GNU escape in a `#line` file name,
are errors in the ISO dialects outside system headers. `--cpp=external`
runs the host without `-pedantic-errors`, so it accepts them
(docs/PREPROCESSING.md, *Differences from GCC*).

## Escape sequences

GCC 14's escape sequences beyond C11 6.4.4.4 are accepted in string
literals and character constants as GCC 14 accepts them, in every dialect,
and in the ISO dialects they are GNU extensions as above (`lex.bad-escape`
outside `__extension__` and system headers, as with `-pedantic-errors`):

- `\e` and `\E` (ESC), and `\(`, `\[`, `\{` and `\%`, their characters;
- the delimited escapes `\o{...}` (octal), `\x{...}` (hexadecimal) and
  `\u{...}` (a universal character name), with one or more digits
  (#600). An empty or unterminated one, and `\o` without `{`, is an error
  in every dialect (`lex.bad-escape`; `lex.bad-ucn` for `\u{`), as in GCC;
  a value out of range for the code unit is as for `\x`
  (`const.escape-out-of-range`).

A named universal character, `\N{...}`, which GCC 14 also accepts, is
refused (`unsupported.named-escape`: it needs the names of Unicode). In an
identifier or pp-number, GCC 14 reads a delimited or named universal
character name only in the GNU dialects (`a\u{e9}` is `aé`), and so does
the frontend (docs/PREPROCESSING.md, *Tokens*). The diagnostics about an
escape, the GNU extension diagnostic among them, are where GCC 14 reports
them (#625): in a character constant, at the constant; in a string
literal, at the token after it and the string literals concatenated with
it (also when the literal comes from a macro, or has a line splice in it).
So are a character constant's other diagnostics (empty, multi-character,
too long for its type) and `const.escape-out-of-range`, which the
elaborator reports (#634: `char s[] = "\x123";` at the `;`, as in an
`asm` template or operand). Where that place is a token produced by a
function-like macro's invocation, it is, as in GCC 14, the closing `)`
where the outermost invocation ends (`ID('\q')`, `FIRST("\q")` with
`#define FIRST(x) x[0]`, and `F('\q')` with `#define F ID`: the latest
`)` read from the file, of an invocation in its chain, when the token is
written; its line too, for an invocation over several lines); for an
object-like macro whose replacement invokes none, the macro name (#634).
In `#if`, GCC 14 evaluates the condition as its tokens are produced: the
`)` is the latest one read when the constant is produced (`#if H('\q')(1)`
with `#define H(x) x + ID`: `H`'s, #642).
The diagnostic keeps the macros' notes. This needs the built-in
preprocessor's provenance (`InternalCpp.Provenance.ends`); from the text
alone, a token from a macro is where the text has it.

In a system header, an unknown escape is its character, without a
diagnostic, as in GCC 14 (#591); so is `\` followed by a character from
0x80 (`"\é"` is `"é"`) in a literal without a prefix or with `u8` (#626).
With another prefix GCC 14 rejects it there too, and so does the frontend.
Whether a literal is in a system header is, as GCC 14 decides it, whether
the place where its diagnostics are reported (above) is in one: the
character constant, or the token after a string literal and the literals
concatenated with it (#634). With the built-in preprocessor's provenance
(the frontend's own run, `Syntax.parseTextFullWithProvenance`), a token's
place is its expansion site, where the outermost macro name is, not the
file the macro is defined in (#628): a system header's `"\e"` used in
`-std=c17` code is an error, and the program's `"\q"` used in a system
header is `q`. A string literal at the end of a system header followed by
the program's `;` is the program's, and the program's literal followed by
a system header's first token is the header's (#634).

From the text alone (`--cpp=external`, `Syntax.parseTextFull`), a token's
place is the file and flag that the line markers give it, and the rule is
the same: the frontend reads the text as GCC 14 reads its own preprocessed
output (`gcc -fpreprocessed`, black-box, #634), which is not always as it
reads the source. GCC 14 writes a token from a system header's macro with
a line marker with flag 3, and a token of the program after it with
another without, so a system header's string literal used in the program
(followed by the program's `;`) is still the program's, as in the source.
A character constant from a macro has the flag of the macro's definition:
a system header's `'\e'` used in `-std=c17` code is accepted, and the
program's `'\q'` used in a system header is an error, where GCC 14 reading
the source does the opposite and GCC 14 reading its preprocessed output
does the same (`tests/cpp/agree.sh`, `ELAB_BY_DESIGN`). The text has no
more: the line markers do not say where a token was used.

A universal character name above U+10FFFF (up to U+7FFFFFFF) in a literal,
`"\U00110000"` or `"\u{110000}"`, is outside the UCS codespace: GCC 14
accepts it in the GNU dialects with a warning, enabled by default and not
among the frontend's (PLAN.md, *Diagnostics*), encoding the value beyond
Unicode, and rejects it with `-pedantic-errors`. The frontend rejects it in
every dialect (`lex.bad-ucn`, "outside the UCS codespace", #628); U+10FFFF
is accepted.

## Pointers to character types of different signedness

In every dialect, a conversion as if by assignment between pointers to two
distinct types among `char`, `signed char` and `unsigned char`, with the
same `const` and `volatile` qualifiers and neither `_Atomic`, is accepted
with the warning `conv.char-pointer-sign` (#418), as GCC accepts it with
-Wpointer-sign (C17 6.5.16.1p1 forbids it; 5.1.1.3 requires only a
diagnostic). It applies to simple assignment, a fixed parameter of a
prototyped call, `return` and a scalar initialiser (also an aggregate's
subobject, and with static storage, where the initialiser must still be
a constant expression), and converts as the cast to the target type does
(`docs/AST.md`, *Conversions*). GCC 14, black-box, with `-std=gnu17
-Wall -Wextra -pedantic`, accepts more, and these stay errors here (GCC's
`-pedantic-errors` rejects them all; `-fpermissive` makes the first three,
conversions as if by assignment, warnings, as it did before, but not the
comparisons):

| Program | GCC 14 | The frontend |
|---|---|---|
| `char *` to `const unsigned char *` or `volatile unsigned char *` (so `strlen(ubuf)`) | -Wpointer-sign | `conv.incompatible-pointer` |
| `const char *` to `unsigned char *` | -Wdiscarded-qualifiers | `conv.incompatible-pointer` |
| `int *` to `unsigned *`, `short *` to `unsigned short *` | -Wpointer-sign | `conv.incompatible-pointer` |
| `p == q`, `p < q` for `char *p; unsigned char *q;` | -Wcompare-distinct-pointer-types | `conv.incompatible-pointer` |

Like the frontend, GCC 14 rejects `char **` to `unsigned char **`,
pointers to arrays and to functions of such types, an `_Atomic char *`,
`c ? p : q` (6.5.15p3) and `p - q`, and passes a variadic or unprototyped
argument without a diagnostic; and in `_Generic` neither matches a
`char *` with an `unsigned char *` association.

The warning options (#473; docs/INTERFACE.md, *Warning options*) treat
these diagnostics as GCC's warnings: `-Wno-pointer-sign` silences
`conv.char-pointer-sign` and `-Werror=pointer-sign` makes it an error;
`-Wno-error=incompatible-pointer-types` makes the `conv.incompatible-pointer`
errors of the table warnings (GCC 14's default error
-Wincompatible-pointer-types), except for those of the last row (GCC's
-Wcompare-distinct-pointer-types, a warning the frontend does not give),
and `-Werror=pointer-sign` keeps those of the rows GCC diagnoses with
-Wpointer-sign errors.

## Empty parameter lists

In C23 (`c23`, `gnu23`), `()` in a function declarator is `(void)`
(C23 6.7.6.3p13): the function has a prototype with no parameters, and an
identifier list is `decl.identifier-list`. Before C23, `()` is an empty
identifier list, without a prototype (C17 6.7.6.3p14): a call with
arguments is accepted, and if the arguments, after the default argument
promotions, do not match the parameters of the definition it reaches
(none, for a definition with `()`), it is undefined behaviour if it runs
(6.5.2.2p6).

The option `--empty-params-as-void` (#430, #460; `Options.emptyParamsAsVoid`;
docs/INTERFACE.md, *Empty parameter lists*), off by default, only refuses
programs, in the dialects before C23: a call with arguments whose callee
designates a function whose definition has `()` (`void f() { ... }`), as
`f(1)`, `(f)(1)`, `(&f)(1)` or `(*f)(1)`, before or after the definition,
is `expr.call-args`, as it is in C23. The definition keeps its C17 type,
without a prototype, so every construct that compares function types
(`_Generic`, `__builtin_types_compatible_p`, composite types) means what it
means without the option, and a program without such a call elaborates to
the same AST. A call through a pointer object is not traced and is
accepted. In C23 the option changes nothing.

## C99

C99 is accepted as GCC accepts it, which is C11 with C11's additions
diagnosed by `-pedantic` (so `-pedantic-errors` rejects them, and
`__extension__` silences them):

- the C11 keywords `_Alignas`, `_Alignof`, `_Atomic`, `_Generic`,
  `_Noreturn`, `_Static_assert` and `_Thread_local` are accepted in
  `gnu99`, and in `c99` after `__extension__` or in a system header;
  otherwise each is an error, `dialect.c11-keyword`;
- likewise anonymous structure and union members
  (`dialect.c11-anonymous-member`) and the redefinition of a typedef
  (`dialect.c11-typedef-redefinition`);
- in `c99`, `u`, `U` and `u8` are not string or character literal
  prefixes (`u8"x"` is the identifier `u8` and a string), and
  `__STDC_UTF_16__` and `__STDC_UTF_32__` are not predefined; in `gnu99`
  both are as in C11. This holds for both preprocessors. Clang reads the
  prefixes only from `gnu11`, so with a Clang host the external
  preprocessor runs it in `gnu11` for `gnu99` (every macro, and so
  `__STDC_VERSION__`, comes from the frontend, which is otherwise all the
  difference makes).

Everything else is as in C11 (`__STDC_VERSION__` aside): the C17 defect
resolutions below apply, and the headers are the same (they test
`__STDC_VERSION__` and use `__extension__` where needed). The
`--emit=c` output for `c99` puts `__extension__` on the C11 forms it
prints (static assertions, anonymous members, `_Thread_local` objects,
`_Atomic` types), so it elaborates again in `c99`. Implicit function
declarations and implicit `int`, which C99 removed, are errors as in the
other dialects (`-fpermissive` makes them warnings, as it does integer
from pointer conversions without a cast and out-of-range escapes, PLAN.md,
*Diagnostics*). Tests: the C99 cases
in `tests/cli/run.sh` (macros with both preprocessors, the keywords, the
prefixes, the `--emit=c` round trip) and the dialect loops of
`tests/cli/predefined.sh` and `tests/headers`.

## C17: defect resolutions

C17 is C11 with its defect reports resolved. As in GCC, the resolutions
apply in every dialect, C11 included: they correct C11 rather than change
it. The resolutions that change what a frontend accepts or computes are
listed below. Each is tested in `tests/elab/ok/c17-defects.c`, which
elaborates in `-std=c17` (the elaborator tests) and in `-std=c11` (a CLI
test).

| Defect report | Rule | Behaviour |
|---|---|---|
| DR 481 | The controlling expression of `_Generic` undergoes lvalue conversion, array-to-pointer and function-to-pointer conversion (C17 6.5.1.1p2) | `_Generic(ci, int: 1)` matches `int` for a `const int ci`. An array matches its element pointer type, and a function matches its pointer type |
| DR 423 | A cast, and a call's result, have the unqualified type (C17 6.5.4p5, 6.5.2.2p5) | `_Generic((const int)0, int: 1)` matches `int`. A function declared as returning `const int` has type `int (void)` |
| DR 466 | The body of a `for` statement is a block nested inside the scope of the clause-1 declaration (C17 6.8.5p5) | `for (int i = 0; ...) { int i = 5; }` declares a new `i` |

The other resolutions in C17 affect only:
- the library;
- the floating-point environment;
- the functions of `<complex.h>` (the complex types and `CMPLX` follow C17);
- wording, with no change in behaviour.

DR 476, on what counts as a volatile access, concerns code generation. In
the elaborated AST, every read of an lvalue is an explicit lvalue
conversion and every write is an assignment node, and both carry the
qualified type (`docs/AST.md`). A backend can therefore honour it.

## C23: the subset

Each feature below is accepted in `-std=c23`/`gnu23`. In earlier dialects
it is rejected with a diagnostic. Before C23, the C23 keywords (`bool`,
`true`, `false`, `alignas`, `alignof`, `static_assert`, `thread_local`,
`typeof`, `typeof_unqual`, `constexpr` and `nullptr`) are ordinary
identifiers. A syntax error at one of them, or the use of an undeclared
`true`, `false` or `nullptr`, carries a note saying that it is a C23
keyword.

The acceptance tests are `tests/elab/ok/c23.c` and
`tests/elab/ok/constexpr.c`. The rejection tests are
`tests/elab/fail/c23-*-c17.c` and `tests/elab/fail/constexpr-*.c`.

| Feature | Notes |
|---|---|
| `bool`, `true`, `false`, `alignas`, `alignof`, `static_assert`, `thread_local` as keywords | `thread_local` objects are milestone 9 |
| `static_assert` without a message | |
| `nullptr` and `nullptr_t` (`typeof(nullptr)`, and `<stddef.h>` on every host: where the host's header has no `nullptr_t`, as with GCC 11 and Clang 15, the frontend's `<stddef.h>` declares it) | |
| `va_start(ap, ...)` (glibc's `<stdarg.h>`: `__builtin_va_start(ap, 0)`) | arguments after the `va_list` are ignored, with no warning |
| `[[deprecated]]`, `[[fallthrough]]`, `[[maybe_unused]]`, `[[nodiscard]]`, `[[noreturn]]`, `[[unsequenced]]`, `[[reproducible]]`, and `[[gnu::...]]` | `gnu::` attributes go through the GNU attribute handling |
| `typeof`, `typeof_unqual` | `typeof` is also a GNU keyword, `__typeof__` before C23; in `c23` and `gnu23`, as in GCC, `typeof` and `typeof_unqual` (not `__typeof__`) drop the qualifiers of a qualified function type and of a pointer to one (docs/AST.md, *Qualified function types*) |
| binary constants, digit separators, `u8` character constants | binary constants are also GNU |
| `= {}` | also GNU |
| unnamed parameters in function definitions | |
| `constexpr` objects | see below |
| enumerations with a fixed underlying type, and enumerator values outside `int` | see `docs/AST.md`, *Enums* |
| `#embed` | needs the built-in preprocessor (milestone 11) |

### `constexpr` (C23 6.7.1)

A `constexpr` object behaves as follows:
- It is `const`. At file scope it has internal linkage.
- At block scope it is automatic, unless it is also `static`, in which case
  it is lifted like any block-scope static object.
- It may be combined only with `static` or `register`. `extern`, `typedef`
  and `_Thread_local` are errors (`decl.constexpr-storage`). So is C23
  `auto`, because type inference is not supported.

Its declaration must meet these constraints:
- It has an initialiser (`decl.constexpr-uninitialized`), whose every
  element is a constant expression (`decl.constexpr-not-constant`).
- The conversion to each member's type preserves each scalar's value
  exactly (`decl.constexpr-value`). That rules out
  `constexpr unsigned u = -1;`, `constexpr float f = 0.1;` and
  `constexpr bool b = 2;`.
- An integer member's initialiser is an integer constant expression, not
  a floating value.
- A pointer member's initialiser is a null pointer constant.
- No part of the object is `volatile` or `restrict` qualified
  (`decl.constexpr-qualifier`), and its type is not variably modified
  (`decl.constexpr-variably-modified`).
- The declaration is *underspecified* (6.7.1p12): it defines no structure,
  union or enumeration, and its initialiser declares none either (GCC:
  "defined in underspecified object initializer"; statement expressions
  and compound literals included) (`decl.constexpr-tag-definition`). It may not
  redeclare an identifier already declared in the same scope
  (`decl.constexpr-redeclared`).

A `constexpr` object and the members of one are *named constants* (6.6p7).
They may appear in integer and arithmetic constant expressions, in array
sizes, `case` labels, bit-field widths, enumerator values and static
initialisers; a floating one may be the operand of a cast in an integer
constant expression (C23 6.6p8: `int a[(int)cd];`). Every read of the value
of a named constant of arithmetic or `nullptr_t` type other than a
bit-field member, wherever it occurs, is replaced by its value
(`docs/AST.md`, *Conversions*). Array elements of a `constexpr` array are
not named constants, nor are the members of an empty-initialised
`constexpr` union other than the first named one (C23 6.6p16). Other uses
of the object (its address, a `constexpr` pointer's value) are ordinary
uses of a `const` object.

One deliberate difference from GCC 15: `constexpr unsigned char c = 256;`
is an error here, while GCC only warns ("changes value"). The value is not
representable, so C23 6.7.1p5 requires a diagnostic. An error is the
consistent choice, because GCC itself rejects `constexpr unsigned u = -1;`.

## GNU extensions

The GNU dialects accept the extensions that glibc's headers and common code
use. Each is listed, with its semantics, in `docs/AST.md`. PLAN.md, *GNU
extensions*, lists the ones that are deliberately rejected.
