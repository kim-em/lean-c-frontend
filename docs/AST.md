# The elaborated AST

This document describes the elaborated AST that `lean-cfront` produces, for
backend authors. It grows with each milestone. The Lean definitions are in
`LeanCFrontend/Ast/`. This version covers types, the composite and enum
tables, declarations (milestone 3), expressions and their sequencing
(milestone 4), statements, function bodies and initialisers (milestone 5),
the `--emit=c` output, and the JSON encoding (milestone 7, *JSON encoding*
below).

## Programs

A `Program` (`Ast/Program.lean`) has:

- `target`: the name of the `Target` it was elaborated for: `x86_64-linux`
  or `aarch64-linux` (see *Targets* below);
- `composites`: the composite table (structures and unions);
- `enums`: the enum table;
- `globals`: every object with static storage duration: those with
  linkage, block-scope `static` objects (lifted, with a generated symbol
  `name.f.N`, qualified by the function `f` they are in, and linkage
  `none`), and file-scope compound literals (symbol
  `__compound_literal.p.N`, qualified by the declarator `p` they are in,
  linkage `none`). Generated symbols contain a `.`, so they never collide
  with a C identifier, and are opaque (*What typing makes*, the generated
  names);
- `functions`: every function declared or defined;
- `strings`: the anonymous read-only arrays that hold string literals;
- `typedefs`: the file-scope typedef names with their types, sorted by
  name;
- `fileAsms`: the file-scope basic `asm` statements (GNU), in source order,
  each its assembler text (`template`) and position (*Inline assembly*).
  Their order relative to the function definitions and the objects is
  that of the positions in the translation unit (*Source positions*
  below: by `sections`, then offset): a defined function's `loc` is its
  definition's, and where GCC outputs an object or function among them is
  `outputLoc`, when present, else `loc` (*Objects*, *Functions*);
- `builtins`: the embedder's builtins the program was elaborated with
  (`Env.builtins`), which its `embedder` builtin nodes name (*Builtins*);
- `pragmas`: the pragmas outside function bodies (*Pragmas* below), in
  source order. Their positions place them among the declarations as for
  `fileAsms`: in the order of the unit, against the positions of the
  objects, functions (`loc`, `declLocs`) and composites (`defRange`);
- `sharedGlobals` and `sharedFunctions`: the other C identifiers of the
  objects and functions of `globals` and `functions`, which share their
  symbols through `__asm__` labels (*Objects*, *Functions*), in the order of
  their first declarations;
- `usedExternals`: the symbols of the objects and functions with external
  linkage that the unit uses in the sense of C11 6.9p5, each once, sorted
  (*Used external identifiers* below);
- `sections`: the order of the unit's positions (*Source positions*).

### Used external identifiers

C11 6.9p5 (C17 6.9p5, C23 6.9.1p5) requires exactly one external
definition, somewhere in the program, of every identifier with external
linkage that is *used in an expression*, other than in an operand the
paragraph exempts. The AST does not keep every such use: constant folding
drops some references (`extern int missing; int x = 0 && &missing;` is
the data item 0), and so do the operands that are typed but not
evaluated. `usedExternals` lists them all, by symbol (after `__asm__`
labels), whether or not the AST keeps the reference, so that a link check
can require their definitions (#335, decision 78). What counts as a use
depends on the dialect:

- in `c11`, `c17`, `gnu11` and `gnu17`, C11's rule: every identifier in
  an expression is a use, except in the operand of `sizeof`, `_Alignof`
  or GNU `__alignof__` whose result is an integer constant (not of a
  variable length array). So a generic selection's controlling expression
  and its other associations, the operand of `__builtin_constant_p`, the
  size expressions in the types of `__builtin_types_compatible_p`, the
  arms a constant condition does not select (`1 ? 7 : !&x`, `0 ? x : 0`)
  and the operands `&&` and `||` do not evaluate are all uses;
- in `c23` and `gnu23`, C23 6.9.1p5's rule, which also exempts the
  operand of a `typeof` or `typeof_unqual` whose result is not variably
  modified, a generic selection's controlling expression, and the
  expression of each association but the selected one;
- GNU `__typeof__` (and `typeof` in the GNU dialects before C23) has
  C23's `typeof` exemption in every dialect: its operand is a use only
  when the result is variably modified.

An identifier is a use wherever it is written in such an operand: in a
static initialiser, a function body, an enumerator's value or any other
constant expression, a statement expression inside an operand. A block-
scope `extern` declaration's object is listed (it has external linkage);
objects and functions with internal linkage, and block-scope objects with
none, are not (C11 6.9p3 is a constraint within the unit, which the
frontend checks where it does). Functions that the frontend calls on the
program's behalf, which no identifier of the program names (the
`libatomic` functions of *Atomic operations*, the C library functions of
the builtins of *Calls the lowering generates*), are not listed unless the
program names them too. The call of an undeclared function that
`-fpermissive` declares implicitly is a use of it. A block-scope `extern`
declaration inside an operand that is typed but not kept (a statement
expression in the operand of `__builtin_constant_p`) denotes the entity
that its name has linkage to at the end of the unit (C11 6.2.2p4), and is
listed by that entity's symbol; with none, by its own symbol, unless it is
weak.

The link check (`Link.checkUses`; `Link.link`, and `lean-cfront --run`,
with one file or several, `docs/INTERP.md`) rejects a use that nothing
resolves: a symbol some unit uses that no unit defines (strongly, weakly
or as a common symbol; an inline definition is not an external one, C11
6.7.4p7), and that the using unit does not define under another name (an
`__asm__` label naming its `static` object); that the linked program's
AST does not refer to (function bodies, flattened initialisers, after the
choice of definitions, so not the body of a weak definition another unit
overrides, and not another unit's object with internal linkage: those
references reach the linker, as an object file's do, and the C library
may define them); that is not weak (the symbol's attributes, `attrs`: a
weak name of the symbol that nothing uses does not make it weak); that no
unit declares in system-header context (`DeclProvenance.system`), which is
taken to be the C library's declaration; and that is not a name of the C
standard library (C23 Annex B, `Link.libraryNames`): a program may declare
a library function itself, without its header (C11 7.1.4p2). The error is `link.error`,
`undefined reference to 'missing'`. GCC 14 compiles and links every such
program, in every dialect, at `-O0` and `-O2`: its output keeps no
reference to the symbol. The frontend is deliberately stricter, as C
requires the definition all the same. A consumer with a link check of its
own reads `usedExternals` (and the references the AST keeps, for the
functions of the previous paragraph). `--emit=c` does not reproduce the
uses the AST does not keep, so the output's own `usedExternals` may be
fewer.

### Source positions

A position (`SrcPos`) is a presumed file, line and column, as the line
markers give them (what diagnostics print), and an `offset`: the token's
byte offset in its file's text (#402). A file's text is the lines of the
preprocessed translation unit that the line markers assign to it, one
after another, without the line markers themselves and without the blank
lines (those of nothing but white space). So the offset does not depend on
what precedes the file in the unit, on the length of other files' names or
on the blank lines a preprocessor writes to keep the line numbers (which
depend on what it wrote before): a header that is preprocessed alike in two
units gives its declarations, composites and every other position the same
positions in both, so that a unit's program extends the header's
(`Check.Extends`, docs/INTERFACE.md, *Proofs by reduction*) whatever the
unit's name or the text before the `#include`. The same holds for the
main file after different headers: a multi-line `#define`, which one unit's
preprocessed text gives as blank lines and another's as a line marker, is
in neither's text (`tests/cli/run.sh`, `multi-line-define-positions`;
`KernelExtends.multiLineDefine`).

The offset is a byte offset in the file's preprocessed text, not in its
source file: the preprocessor has removed comments, directives and line
splices (a backslash-newline counts no bytes) and expanded macros, as it
writes the text. It is not a source byte offset because the external
preprocessor gives none: its line markers give presumed lines (which
`#line` changes), and its columns are those of its output. What it gives is
deterministic in the file's text and the macros in force, which is what a
header's identity needs. A file's source bytes are located by its presumed
line and column (the built-in preprocessor's columns count the source's
bytes on the physical line, after a splice from its start).

A file entered several
times (a header without a guard, or `#line` naming a file again) continues
its text where it stopped, so in one unit a file and an offset identify a
token, and the offsets of one file are in the order of its tokens. An
offset is 0 also for a position that is not a token's.

The frontend's own headers are presumed to be in `<cfrontend-include>`
(`<cfrontend-include>/stddef.h`; #290), with both preprocessors, wherever
they are cached (`$XDG_CACHE_HOME`, `$HOME`): no position, file name or
offset depends on the cache's path.

Positions of different files are ordered by `sections` (`Program.sections`,
`SectionIndex`): the runs of consecutive tokens of one presumed file, in
the order of the unit, each its file and the offset of its first token.
A position is in the last section of its file that starts at or before its
offset (the file's first, for one before it), and positions compare by
section, then offset (`SectionIndex.key`); for tokens that is their order
in the preprocessed unit. In one file, offsets alone compare. The parser
records the sections of the tokens it parses (`TranslationUnit.sections`),
so the elaborator orders positions by them however it is called. Each
file's sections start at strictly increasing offsets, and two consecutive
sections are of two files (the decoders reject others). A program without
sections orders only the positions of one file. The sections are the only
part of a program that depends on the rest of the unit: `WellTyped` and the
checker do not read them, and `Check.Extends` does not compare them.
Linking (`Link.link`) keeps the sections of a single unit; a program
linked from several has none, its positions coming from several units.

### Pragmas

Every `#pragma` directive (C11 6.10.6), and every `_Pragma` operator
(6.10.9), which the preprocessor turns into one, that reaches the
elaborated program is a `Pragma`: its `text`, the tokens after `pragma` as
the preprocessor spells them (single spaces where there was white space,
none at the ends: `GCC diagnostic ignored "-Wformat"`), and its position
`loc`. The frontend does not tell the two spellings apart, since an
external preprocessor writes a `_Pragma` as a directive too. The pragmas
the preprocessor carries out (`once`, `push_macro`, `pop_macro`, `GCC
poison`, `GCC system_header`, `GCC dependency`, `GCC warning`, `GCC
error`) do not reach it, as with GCC's `-E`; every other pragma does,
whether the frontend gives it a meaning or not:

- the pragmas it rejects, those that would change the meaning of the
  program in a way it does not model (`pack`, `scalar_storage_order`,
  `weak`, `redefine_extname`, `GCC visibility`, and `STDC FENV_ROUND`
  with a constant mode other than to nearest: `unsupported.pragma`), leave
  no program;
- those it accepts silently (`GCC diagnostic`, `GCC optimize`,
  `push_options` and `pop_options`, the loop pragmas `GCC unroll`, `GCC
  ivdep` and `GCC novector`, the `STDC` pragmas it supports, and its own
  `lean_cfront inert` pragmas, below) are kept, with whatever effect they
  have on the elaboration already in the program (`GCC diagnostic` only
  changes diagnostics, the optimisation pragmas none, and `STDC
  FENV_ACCESS` gives the operations in its scope their `fenvAccess` flags,
  *The floating-point environment*);
- those it does not know, and the other GCC pragmas, are kept too, after a
  warning (`pragma.ignored`), so that an embedder can give its own pragmas
  a meaning.

A pragma among the statements of a function body (a block item, or before
a sub-statement, `if (c) #pragma GCC unroll 4 for (...)`, where the pragma
and the statement become a `block` without objects holding both) is a
`Stmt.pragma` at its place; one among the members of a structure defined
in a body (in a declaration, or in a type name in an expression, as in
`sizeof (struct S { ... })`) is a `pragma` statement before the
statements of the block item (or of the statement expression's value)
that holds it. Every other pragma, between external
declarations or inside one (among the members of a structure at file
scope), is in `Program.pragmas`. A pragma that GCC ignores wherever it is
(`Syntax.positionalPragma` says which are not) is kept at the first
boundary between items after it (a member, a block item, an external
declaration), as the parser places it.

`--emit=c` (*The C output*, below) prints as written only the pragmas
whose effect the frontend models, or that are harmless where it prints
them (`Pragma.emitKind`): the `STDC` pragmas (which GCC ignores) other
than `FENV_ACCESS`, which it prints from the flags instead (*The
floating-point environment*), its own
`lean_cfront` pragmas, and a loop pragma directly before the loop it
applies to. Every other pragma, which the output's reordering could move
out of its scope (`GCC diagnostic`), or whose effect the frontend does not
model (an unknown pragma, `GCC optimize`), is printed inert, as `#pragma
lean_cfront inert T` for the pragma with text `T`: GCC ignores it, and the
frontend accepts it silently and keeps it, as a pragma with that text, so
that the output's own output is the same.

(Design note, AST version 1, decision 22: the pragmas in bodies are a new
statement, added before version 1 is declared stable, rather than an
optional member, because their place among the statements is the fact to
record, and statements have no positions that a list of pragmas beside
them could be placed by. At file scope the declarations have positions,
so an optional list placed by them, as `fileAsms` is, suffices.)

A program elaborated under an elaboration profile (`docs/INTERFACE.md`,
*Elaboration profiles*) contains none of the types and nodes of the
rejected classes: for example, under `--reject=vla` no variably modified
type and none of the statements and nodes of *Variably modified types*,
under `--reject=atomics` no atomic type and none of the nodes of *Atomic
operations*, and under `--reject=complex` no complex type.

Entry 0 of the composite table is the structure behind
`__builtin_va_list`. On x86-64 this is `struct __va_list_tag { unsigned
gp_offset; unsigned fp_offset; void *overflow_arg_area; void
*reg_save_area; }` (24 bytes, alignment 8), and the type
`__builtin_va_list` is `struct __va_list_tag [1]`. On AArch64 it is the
AAPCS64 structure `struct __va_list { void *__stack; void *__gr_top; void
*__vr_top; int __gr_offs; int __vr_offs; }` (32 bytes, alignment 8), and
`__builtin_va_list` is that structure itself, not an array. Each member
has the alignment it has in the written-out structure (`Member.align`).
User code cannot name either tag.

## Targets

Every target fact comes from the `Target` record (`LeanCFrontend/Target.lean`)
named by the program's `target`. There are three, selected with `--target=`:
`x86_64-linux` and `aarch64-linux` below, and `x86_64-linux-ldbl64`
(*The 64-bit `long double` target* below).

| | `x86_64-linux` | `aarch64-linux` |
|---|---|---|
| ABI | System V AMD64, LP64 | AAPCS64, LP64 |
| plain `char` | signed | unsigned |
| `wchar_t` | `int` | `unsigned int` |
| `wint_t`, `char16_t`, `char32_t` | `unsigned int`, `unsigned short`, `unsigned int` | the same |
| `size_t`, `ptrdiff_t`, `intptr_t`, `intmax_t` | `unsigned long`, `long`, `long`, `long` | the same |
| `long double` | 16 bytes, aligned to 16, x87 extended | 16 bytes, aligned to 16, IEEE binary128 |
| `__int128`, `unsigned __int128` | 16 bytes, aligned to 16, rank above `long long` | the same |
| `__builtin_va_list` | `struct __va_list_tag [1]` (24-byte structure) | `struct __va_list` (32 bytes) |
| minimum alignment of an array object (`arrayObjectAlign`) | 16 from 16 bytes | none |
| enum compatible type rule (`enumRule`) | `gcc` | `gcc` |
| composite layout rule (`compositeLayout`) | `sysv` | `aapcs64` (unnamed and zero-width bit-fields count towards the alignment) |
| lock-free atomic sizes | 1, 2, 4, 8 | 1, 2, 4, 8 (16-byte `__sync` compare-and-swap only) |
| byte order | little-endian | little-endian |
| host compiler (`--cc`) | an `x86_64-*-linux-*` GCC or Clang | an `aarch64-*-linux-*` one, such as `aarch64-linux-gnu-gcc` |
| `asm` register classes (`asm.regClasses`) | `r`, `q`, `a`, `b`, `c`, `d`, `S`, `D`, `x` | `r`, `x` |

All other scalar sizes are the same on both (below). Values of `long
double` are rejected on both targets, whatever their format. The external preprocessor refuses a host compiler
whose triple or ABI macros do not match the target
(`docs/PREPROCESSING.md`).

**The 64-bit `long double` target.** `x86_64-linux-ldbl64`
(`Target.x86_64_linux_ldbl64`) is `x86_64-linux` as GCC's
`-mlong-double-64` changes it, and is selected with
`--target=x86_64-linux-ldbl64` or with `-mlong-double-64`: `long double`
is IEEE binary64, 8 bytes aligned to 8, and `long double _Complex` 16
bytes aligned to 8; the predefined `__LDBL_*__` macros, `__SIZEOF_LONG_DOUBLE__`
and `__DECIMAL_DIG__` are those of binary64, and `__LONG_DOUBLE_64__` is
1; the host compiler is run with `-mlong-double-64` (`Target.ccFlags`).
All its other facts are `x86_64-linux`'s. On this target values of type
`long double` are accepted (*Floating constants*); `long double _Complex`
values are still rejected. There is no AArch64 form: GCC has no
`-mlong-double-64` for AArch64.

## Types

`QualType` is an unqualified type (`CType`), plus qualifiers (`const`,
`volatile`, `restrict`, the alignment of an aligned typedef and GCC's
`may_alias`, below), plus the typedef name the type was written with.
Typedefs are always fully expanded, and the typedef name never takes part
in type identity: two types are the same type (`QualType.same`) exactly
when they agree apart from it.

**Typedef names** (#193). The typedef name (`QualType.written`) is a stable
field, for tools that read the spelling, such as a lint that tells
`b_lean_obj_arg` from `lean_obj_arg`, two typedefs of one type. It is the
outermost typedef name the type was written with: `T` for `T x` and
`const T x`, none for `T *p` (whose pointee has `T`) and for `typeof(e)`;
`typedef T U` gives `U`. It is kept on the types of declared objects, of
members, of parameters and of function results, at every scope. A
parameter keeps the name it was written with before the adjustment
(6.7.6.3p7–8): after `typedef int A[4]; typedef int F(int); void f(A a,
F g);`, the parameters' types are `int *` written `A` and `int (*)(int)`
written `F`, both in the function type and on the definition's
parameters; a typedef name on a pointer type can therefore name an array
or function type, and diagnostics print such a pointer as a pointer
(`int *`), as GCC does, telling it from a pointer typedef of the same
name declared in another scope by the typedef in scope and by the
pointee. Within a translation unit, each declaration of an
object or function keeps its own names (`DeclLoc.spelling`, *Objects*),
and the entity's type has those of its definition (the declaration with
the initialiser or the body, or an alias), or else of its first
declaration: so after `long f(L a); L f(long a) { ... }` the function's
type has the result written `L` and the parameter without a name, and
after `extern int x; extern T x;` the object's type has none. For the
parameters, a first declaration without a prototype gives way to the
first one with a prototype; an old-style definition gives its names to
the parameters of the type composed with a prototype whose type is the
one it declares (after `typedef int I; int f(int); int f(x) I x {...}`,
`I`), not to one its promotion changes (`short` to `int`). A `mode`
attribute that gives the type it applies to (`I a
__attribute__((mode(SI)))`) keeps the name; one that changes the type
drops it. Only the outermost name is the stable field:
names deeper in a type (a pointee's, the parameters' of a function
pointer) are those of the type the entity's type is composed from, the
earlier declaration's first. Linking (`Link.link`) is unchanged, so a lint
that compares the declarations of several translation units reads the
unlinked units.

**Aligned types.** GNU `__attribute__((aligned(N)))` on a typedef, or at a
pointer declarator (`int *__attribute__((aligned(16))) p`, C23 `[[gnu::
aligned(16)]]` too), gives the type the alignment N without changing its
size, as GCC does: after `typedef int T __attribute__((aligned(16)))`,
`sizeof (T)` is 4 and `_Alignof (T)` 16. The qualifiers record it
(`Quals.align`, in bytes; 0 for none, otherwise a power of 2 larger than
the type's own alignment). It is kept through qualification and typedef
names (`const T`, `typedef T T2`, `typeof`, `_Atomic T`), is part of
`QualType.same`, and is dropped with the qualifiers: an rvalue has none
(the value of `(T)1`, of `a + b`, of `1 ? a : b`, of `(0, a)`, of `a =
b` and of a call of a function declared with the result type `T`; GCC
keeps it for most but the first, so their `typeof` differs from GCC's,
and `__alignof__` follows GCC or rejects the query, *Operators*,
`alignofType`), and C23 `typeof_unqual` drops it when it drops
a qualifier (it keeps `typeof_unqual (t)` for an unqualified `t`, as GCC
does). Compatibility ignores it: `T *` and `int *` are compatible, and
`_Generic` does not tell them apart. The alignment of an object, member,
parameter or compound literal of the type, and of an array type whose
elements have it (`typedef int A4[4] __attribute__((aligned(16)))`;
`A4 a[2]` is aligned to 16), includes it; so every object and member
records it in its own alignment (`GlobalVar.align`, a local's `align`,
`Member.align`), and the
composite table's layouts include it. A bit-field of an aligned type
starts at a multiple of the alignment, as with `aligned` on the member,
unless the member or the structure is packed (packing ignores the
typedef's alignment as it does the type's own); a zero-width one aligns
the next member to it without aligning the structure. An array whose
element type's alignment is larger than its size, or does not divide it,
is an error (`decl.array-alignment`), as in GCC. Which `aligned` of a
typedef counts follows GCC 11: in the specifiers (every declarator's) or
before a declarator other than the first (that one's), the first run of
consecutive attributes that has one, and in it the last; otherwise the
last of the declarator's own (inside it and after it), so
`typedef int __attribute__((aligned(32))) T __attribute__((aligned(16)))`
is aligned to 32. A typedef may be redefined with a type that differs
only in the alignments of aligned typedefs, at any depth (GCC accepts
it): the name keeps its first type, with the larger of the two
alignments at the top (a plain redefinition keeps an aligned typedef's
alignment). Not supported (`unsupported.attribute`): an alignment below
the type's own (GCC allows lowering it on a typedef), and an alignment on
a typedef of an incomplete or variably modified type. An untagged structure
or union that only the aligned typedef declares gets the alignment in the
composite table instead (*Attributes*).

**May-alias types** (#480). GNU `__attribute__((may_alias))` (also spelt
`__may_alias__`, and C23 `[[gnu::may_alias]]`) exempts the accesses
through an lvalue of the type from the aliasing rules of C11 6.5p7, as
GCC does: such an access may access an object of any type, as one
through a character type may. The x86 intrinsic headers' unaligned
vector types (`__m128i_u`) and many libraries' `typedef uint32_t
__attribute__((may_alias)) u32_alias` rely on it. The qualifiers record
it (`Quals.mayAlias`) on a scalar, pointer or `void` type; a structure
or union defined with it records it in the composite table instead
(`Composite.mayAlias`, *The composite table*). Where it applies follows
GCC 14 (checked black-box, by whether GCC at `-O2` lets the access alias
an object of another type):

- on a typedef, in any position, the typedef's type
  (`typedef double D __attribute__((may_alias))`,
  `typedef __attribute__((may_alias)) double D`); in the specifiers, or
  before or after a declarator, the declared type of each declarator it
  applies to (`typedef double __attribute__((may_alias)) *P, Q;` makes
  both the pointer type `P` and `Q` may-alias, as GCC does); the same on
  the declaration of an object or a member, whose type then has it, and
  of a parameter, whose type after the adjustment has it (`double a[2]
  __attribute__((may_alias))` is a may-alias `double *`, and so is the
  pointer a parameter of function type becomes);
- at a pointer declarator (`double *__attribute__((may_alias)) p`), that
  pointer type; at the start of a parenthesised declarator (`double
  (__attribute__((may_alias)) *p)`), and in C23 after the type
  specifiers (`double [[gnu::may_alias]] *p`), the type the declarator
  derives from (here the pointee);
- in a type name (of a cast, `sizeof`, `typeof`, ...), the whole type;
- on the definition of a structure or union (`struct
  __attribute__((may_alias)) S { ... }`, or after the closing brace),
  the composite: the accesses of the structure or union, and those of
  its members, may alias, also through a pointer to it formed before the
  definition. On a reference to a structure, union or enumeration
  (`struct __attribute__((may_alias)) S *p`, whether or not `S` is
  defined before or after) it is ignored silently, as GCC ignores every
  GNU attribute before the tag of a specifier without a body (the C23
  form, `struct [[gnu::may_alias]] S *p`, is a syntax error, as in GCC 14
  and 15: standard attributes there are allowed only in a declaration of
  the tag alone, `struct [[...]] S;`, C23 6.7.2.1, 6.7.2.3; #565);
  on a typedef or declaration of a structure, union or enumerated type
  (`typedef struct S T __attribute__((may_alias))`) it is ignored with
  GCC's warning ("ignoring attributes applied to 'struct S' after
  definition"), and on a function type with a warning (`attr.ignored`;
  GCC ignores it silently). On an enumerator or a statement it
  is ignored with a warning (`attr.ignored`).

It is kept through qualification and typedef names (`const D`,
`typedef D E`), `typeof` of a type or of an lvalue (`typeof (d)`, also
`typeof_unqual`), `_Atomic D` and `_Atomic (D)`, `__auto_type` from an
lvalue, members and parameters, and the composite type of two
declarations (`extern D *p; extern double *p;` keeps `*p` may-alias; GCC
keeps it from either). It is part of `QualType.same`,
and compatibility ignores it, as GCC's does: `D *` and `double *` are
compatible, `_Generic` does not tell them apart, and
`__builtin_types_compatible_p` is 1. A typedef may be redefined with a
type that differs from the first only by `may_alias`, at any depth (GCC
accepts it): the name keeps its first type. Like the alignment, it is
dropped with the qualifiers, so an rvalue has none: lvalue conversion,
the result of an operator or a call, and the value of a cast to a
may-alias type have an unqualified type, with no `may_alias`. `typeof`
and `__auto_type` of an rvalue give it where GCC 14 does
(`Elab.rvalueMayAlias`): GCC keeps the variant of the type the value was
read, cast, assigned or declared with along the expression, so for `D d`
and `double x`, `(D) x`, `+d`, `-d`, `(0, d)`, `d = e`, `d += e`, `d++`,
`++d` and `c ? d : d` are may-alias, and `(double) d`, `c ? d : x`, `!d`
and `&d` (a pointer to a may-alias `double`) are not.

Not supported (`unsupported.attribute`): `may_alias` on an array type
(`typedef int A[4] __attribute__((may_alias))`, and on an array
declarator), and on the definition of an enumeration (GCC applies them
in ways the AST does not represent: on an array, to its elements only
in part; on an enumeration, not through the pointers formed before the
definition); and a redeclaration of an object that adds it to the
object's or function's type at any depth (`extern double x;` then
`extern D x;`, `extern double *p;` then `extern D *p;`, and `double *f
(void);` then `D *f (void);`), since GCC honours it for the uses before
the redeclaration, which the AST has typed with the earlier type. Not
supported (`unsupported.may-alias-rvalue`): `typeof` or `__auto_type` of
an rvalue where the frontend does not know whether GCC gives it a
may-alias type: arithmetic on a may-alias value (GCC gives `d + d` none,
but `l + 1` the may-alias `long` for a may-alias `long l`), a conversion
that changes the type of one (the promotion in `-s` for a may-alias
`short s`), a call whose result type is that of a function declared with
a may-alias result (which the function type does not record), and any
other expression that involves a may-alias type in a way not listed
above.

The interpreter honours it: an access through a may-alias lvalue, or
through a member of a may-alias structure or union, is exempt from the
effective-type check, and a store through one to allocated storage
gives it no effective type (`docs/INTERP.md`, *Effective types*).
Linking units where a structure or union is may-alias in one and defined
without it in another is not supported (`link.error`): the linked
composite table has one entry for it.
`--emit=c` prints it back (*`--emit=c`*, *Types and layout*).

`CType` is one of:

| constructor | meaning |
|---|---|
| `void` | `void` |
| `int k` | an integer type of kind `k` (a standard kind, or GCC's `__int128`) |
| `enum id` | the enumerated type at entry `id` of the enum table |
| `float k` | `float`, `double` or `long double` |
| `complex k` | `float _Complex`, `double _Complex` or `long double _Complex` |
| `pointer q` | pointer to `q` |
| `array q len` | array of `q`: `fixed n`, `incomplete` (`T[]`), `variable b` (a variable length array whose length is held by the hidden local `b`) or `unspecified` (`[*]`, only in the parameter types of function types the types of lifted block-scope statics, and casts in their static initialisers; see *Variably modified types*) |
| `function f` | a function type |
| `composite id` | the structure or union at entry `id` of the composite table |
| `nullptr` | C23 `nullptr_t` |
| `atomic base size align` | the atomic version of `base` (C11 6.2.5p27), with its own size and alignment |

The integer kinds are `bool`, `char`, `schar`, `uchar`, `short`, `ushort`,
`int`, `uint`, `long`, `ulong`, `llong` and `ullong`, plus GCC's `int128`
(`__int128`, `signed __int128`, `__int128_t`) and `uint128`
(`unsigned __int128`, `__uint128_t`), whose integer conversion rank is
above `long long`. A kind's size,
alignment and signedness come from the target, never from the kind itself.
Kinds with the same representation are still different types: on x86-64,
`long` and `long long` are both 64-bit signed but distinct. `char` is
distinct from both `signed char` and `unsigned char`.

One more kind, `bits signed width` (a width below 128 other than 8, 16,
32 and 64: `IntKind.bitsWidthOK`), is GCC's integer type of exactly that
width, which no standard type is: the type of the value of a bit-field of
that width narrower than its declared type (*The composite table* below),
and, as in GCC, of the objects declared with `typeof` or `__auto_type` of
such a value. It ranks among the integer types by its width: below `int`
for a width below 32 (so it promotes to `int`), between `int` and `long`
below 64 and between `long long` and `__int128` above (so it does not
promote). Its values are stored in its *carrier*, the standard type of the
next width and its signedness (`signed char`, `short`, `int`, `long` or
`__int128`, or the unsigned type), whose size and alignment it has; an
object whose bytes hold a value outside its range (padding bits that do
not extend the value, written through a character type) is a trap
representation, which the interpreter reports (`docs/INTERP.md`).
Arithmetic in one wider than `int` (`arith`, `cmp`, `ArithKind` `signed
width` or `unsigned width`) is done at its width: unsigned wraps modulo
`2^width` and signed overflow is undefined. A `bits` kind of another width
is ill-formed (`Check.tyOK`).

Qualifiers on an array type are kept on its element type (C11 6.7.3p9).

**Qualified function types.** A function type may carry `const` and
`volatile` (`QualType.quals` of a `function` type), written through a
typedef or `__typeof__` (`typedef int FT(int); const FT *p;`). C17
6.7.3p9 makes such a type undefined; GCC accepts it (with `-pedantic`,
"ISO C forbids qualified function types") and reads `const` as
`__attribute__((const))` and `volatile` as `__attribute__((noreturn))`.
The frontend types these programs as GCC 14 does (black-box tests at -O0
and -O2, on x86-64 and on AArch64, in every dialect; #384):

- The qualifiers are part of the type: `const FT *` and `FT *` are
  different types, not compatible (`__builtin_types_compatible_p` is 0,
  and redeclaring an object or parameter with the other is
  `decl.conflicting-types`); `const FT` and `FT` are compatible, as other
  types differing only in their qualifiers are.
- A designator of a qualified function type (`*p`) has it, and decays to
  the pointer to it: the decay (`functionDecay`, to the pointer to the
  unqualified type, which `ConvOK` requires) is converted
  (`pointerToPointer`) to the pointer to the qualified type.
- A function declared with a qualified function type (`const FT f;`,
  `extern const FT f; int f(int x) { ... }`) records the qualifiers, those
  of all its declarations merged, as GCC merges them (one declaration
  `const`, another unqualified or `volatile`: both, in either order,
  before or after the definition, also those of a declaration in a block
  or in an operand not evaluated), in `FunctionDecl.typeQuals`, so that a
  consumer sees them and can refuse them: `FunctionDecl.type` is the
  unqualified type, and so is the type of its designator (`varFunction`
  requires none); as in GCC, its decay and its address (`&f`) point to the
  qualified type (converted, `pointerToPointer`, as above), and
  `__typeof__(f)` is the qualified type. Its decay converts silently to a
  pointer to the unqualified type (`int (*p)(int) = f;`).
- A call through a pointer to a qualified function type is a call through
  the pointer to the unqualified one: the callee is converted
  (`pointerToPointer`) to it, or, for a designator's decay, is the decay
  itself (`CallOK` requires the pointer to the unqualified type). The
  qualifiers do not change the call: it is the ordinary call, which is
  what GCC does when the callee keeps the attributes' promises. GCC's
  code for one that does not is not modelled: through a `const` pointer,
  GCC drops a call whose value is not used even at -O0, and at -O1 and
  above merges equal calls; through a `volatile` one, GCC does not return
  from the call (the program crashes or runs on into other code, even at
  -O0). The frontend makes the call and returns from it (as it does for a
  `_Noreturn` function that returns).
- Between pointers to function types, the conversion as if by assignment
  (6.5.16.1, also of an argument and a return value) may drop the
  function type's qualifiers silently; one that adds a qualifier is GCC's
  warning (-Wdiscarded-qualifiers, "makes '__attribute__((const))'
  qualified function pointer from unqualified"),
  `conv.qualified-function-pointer`. Only the function type's own
  qualifiers: a `const FT **` does not convert to an `FT **`
  (`conv.incompatible-pointer`). Between `void *` and a function pointer
  (a GNU extension), GCC compares no qualifiers, so neither does the
  frontend (`const void *` converts to `FT *`, and `const FT *` to
  `void *`, silently).
- The second and third operands of `?:`, pointers to compatible function
  types, give the pointer to the function type with the qualifiers both
  have (`c ? pc : pu` is an `FT *`), not, as for other pointees, those of
  either. A function pointer and `void *` give, as for an object pointer,
  `void *` with the qualifiers of both (`const void *`).
- The controlling expression of `_Generic` and the C23 `typeof` and
  `typeof_unqual` (but not `__typeof__`, nor `typeof` in the GNU dialects
  before C23, where it is `__typeof__`) give a qualified function type
  without its qualifiers, and a pointer to one as the unqualified pointer
  to the unqualified type: `typeof` of a `const FT *const` is an `FT *`,
  and `_Generic(pc, FT *: 1, const FT *: 2)` is 1. A pointer to a pointer
  to one keeps them.
- `--emit=c` prints a qualified function type as the qualified
  `__typeof__` of the unqualified type (`const __typeof__(int (int)) *p`),
  in every dialect, so that the output has the original's types and GCC
  reads the same attributes; `--emit=decls` prints the qualifiers on the
  function type (`*const fn(int) -> int`). A function with `typeQuals`
  is declared with them, `const __typeof__(int (int)) f;` (its definition
  is printed as written, unqualified: GCC merges the two), and the
  conversion of its decay or address to the pointer to the qualified type
  is printed as the decay or address (as is that of a qualified
  designator `*p`), so that the output is a fixed point; `--emit=decls`
  and `--emit=summary` list them (`type-const`, `const
  __typeof__(int (int))`).
- GCC with `-pedantic` (an error with `-pedantic-errors`) reports "ISO C
  forbids qualified function types" at each declaration or use of such a
  type (in every dialect), and `-pedantic-errors` makes the
  -Wdiscarded-qualifiers warning above an error too. The frontend has no
  pedantic mode and gives no such diagnostic; its warning is GCC's
  default one.
- `restrict` (`decl.restrict`) and `_Atomic` (`decl.atomic-function`) on
  a function type are errors, also through `__typeof__`, as in GCC.

**Atomic types.** `_Atomic` is not a qualifier in this AST: both
`_Atomic(T)` and the `_Atomic` qualifier give `atomic base size align`,
where `base` is the unqualified non-atomic type, and the other qualifiers
stay outside (`const _Atomic int` is `atomic (int int) 4 4` with `const`).
`base` is an object type, not an array, function, `void` or atomic type
(6.7.2.4p3, 6.7.3p3). The size is that of `base`; the alignment is the
target's (`Target.atomicAlign`): on x86-64, as in GCC, an atomic type of
size 1, 2, 4, 8 or 16 is aligned to its size (so `_Atomic struct { char
c[8]; }` has alignment 8, and `_Atomic double _Complex` 16), and any other
keeps the alignment of `base`. `base` may be a structure or union that is
still incomplete where `_Atomic` is applied (`struct S; _Atomic struct S
*p;`): GCC then gives the atomic type, once `S` is completed, the size
and alignment of `S` itself, not the atomic alignment (so with `struct S {
int a, b; }`, `_Atomic struct S` formed before the completion has
alignment 4, and formed after it 8). GCC keeps one such type per set of
`const` and `volatile` qualifiers and typedef name (that of the type the
qualifiers or `_Atomic` are applied to: `volatile A`, for a typedef `A`,
is another type than `volatile _Atomic struct S`, and `_Atomic(T)` forms
the unqualified one before its qualifiers are added), laid out when it is
first formed, and the frontend does the same: so `volatile _Atomic struct
S` formed after the completion is 8-aligned even when `_Atomic struct S`
was formed before. Two such types with the same qualifiers and different
alignments (one through a typedef name, formed after the completion,
another before) are not supported (`unsupported.atomic-variant`). Atomic
types of one base with different alignments are compatible, as in GCC
(`Check.Compatible`: atomic versions of compatible types of the same
size), and are different types (`CType.same` compares the size and
alignment), so a pointer to one converts to a pointer to the other by
`pointerToPointer`. The composite type of `?:` on pointers to two such
types is the variant for the union of the qualifiers, without a typedef
name (an existing one reused, as GCC does) (`1 ? pe : pv`, with
`pe` an `_Atomic struct S *` formed before the completion and `pv` a
`volatile _Atomic struct S *` formed after it, points to the 8-aligned
`volatile` one, as in GCC). While `S` is incomplete such a type records size and
alignment 0; at the end of the translation unit (and, for a structure
another unit completes, when the units are linked) they become those of
`S`. A type whose base is never completed keeps 0 (it is incomplete, as
its base is), as does one of a structure that several other units
complete differently (its base is a linked entry with `linkedForward`, *The
composite table*, compatible with each completion, and so is its atomic
version with theirs). `_Atomic` of an incomplete enumeration (a GNU forward
declaration) is rejected (`unsupported.atomic-incomplete`). An object of
atomic type is *lock-free* when its size is one of the target's lock-free sizes (1, 2, 4 and 8 on x86-64) and its
alignment is at least its size (`Target.isLockFreeObj`). `CType.nonAtomic`
gives `base`, and `QualType.valueType` the type of an atomic object's value:
`base`, unqualified. Atomic types are compatible only with atomic types of
compatible bases (6.2.7), whatever their alignments. A function type keeps an atomic parameter or
return type (as GCC does: `void f(_Atomic int)` and `void f(int)`
conflict), but the value of a call has the non-atomic type. An atomic
parameter type is unchanged by the default argument promotions exactly
when its base is, as GCC reads it, so `int f(); int f(_Atomic short);`
conflict and `int f(); int f(_Atomic int);` do not (6.7.6.3p15). GCC lays out
arrays of an atomic type more aligned than its base with the base's
alignment, which is not supported (`unsupported.atomic-array-alignment`);
nor is an atomic member that packing leaves less aligned than its type
(`unsupported.atomic-packed`).

A function type (`FunType`) records:

- the return type, unqualified;
- the parameter types after adjustment (arrays and functions become
  pointers, and top-level qualifiers are removed; C11 6.7.6.3p7, p8, p15);
- whether the function is variadic;
- whether it is prototyped. An unprototyped type (`int f()` before C23)
  has no parameter list. In C23, `()` means `(void)`; the only
  unprototyped type there is `int ()`, of an implicit declaration (with
  `-fpermissive`, as GCC 14 gives it) and what `__typeof__` makes of it,
  which `--emit=c` prints as a typedef, `typedef __typeof__ (h)
  __lcf_noproto;`, after an implicit declaration of a function `h` whose
  type is compatible with it, made in `_Static_assert (sizeof (h ()),
  "...");` at file scope (`Emit.noprotoWitness?`, #425); without such a
  function, of one of its own, `__lcf_noproto_fn`, which elaborating the
  output lists as one more declaration.

Sizes and alignments (both targets): `_Bool` and the character types are 1
byte; `short` is 2; `int` is 4; `long`, `long long` and pointers are 8; the
128-bit kinds are 16, aligned to 16; `float` is 4; `double` is 8; `long
double` is 16 (x87 extended precision on x86-64, IEEE binary128 on
AArch64, aligned to 16 on both; binary64, 8 bytes aligned to 8, on
`x86_64-linux-ldbl64`). Values of type `long double` are supported on
every target (*Floating constants*).

**`__int128`.** GCC's `__int128` (also `signed __int128` and the type name
`__int128_t`) is the kind `int128`, and `unsigned __int128` (the type name
`__uint128_t`) is `uint128`, on both targets. They are integer types like
the others, as GCC defines them: 128 bits wide with no padding, two's
complement, with an integer conversion rank above `long long`. So they take
part in the integer promotions (they promote to themselves) and the usual
arithmetic conversions (`long long` with `__int128` gives `__int128`,
`unsigned long long` with `__int128` gives `__int128`, `__int128` with
`unsigned __int128` gives `unsigned __int128`), and every operator, `arith`
and `cmp` node may be at width 128 (`signed 128`, `unsigned 128`). They
may be bit-field types (any width up to 128), enumeration underlying types,
`_Generic` associations, `typeof` operands and the result of the integer
`mode(TI)` attribute. Integer constant expressions are evaluated exactly at
128 bits. There are no 128-bit integer constants: a constant too large for
`unsigned long long` is an error (`const.too-large`), as in GCC with
`-pedantic-errors`. A decimal constant without `u` that fits no type of its
list but fits `unsigned long long` has type `__int128` (C11 6.4.4.1p6;
GCC's choice), with GCC's warning `const.decimal-unsigned`. The predefined
macro `__SIZEOF_INT128__` is 16.

**Complex types.** `complex k` is the complex type whose *corresponding
real type* is `float k` (C11 6.2.5p11): `float _Complex`, `double
_Complex` (also spelled `_Complex double`, `__complex__ double`, and plain
`_Complex` or `__complex__`, which GCC takes as `double _Complex`), and
`long double _Complex`. A complex value is an array of two elements of the
real type, the real part first (6.2.5p13), so `float _Complex` is 8 bytes
aligned to 4, `double _Complex` 16 aligned to 8, and `long double _Complex`
32 aligned to 16, on both targets (16 aligned to 8 on
`x86_64-linux-ldbl64`; `Target.complexLayout`). Complex types
are arithmetic and scalar types but not real types (6.2.5p17, p18, p21).
Values of type `long double _Complex` are rejected, as for `long double`
(also on `x86_64-linux-ldbl64`), but declarations and `sizeof` are
accepted. Not supported: `_Imaginary`
(Annex G imaginary types, which GCC does not implement), GCC's integer
complex types (`_Complex int`), and `__real__` and `__imag__` of an atomic
complex object, which GCC accesses as a plain object
(`unsupported.complex`). Atomic complex types are supported: `_Atomic
float _Complex` is 8 bytes aligned to 8 (lock-free), `_Atomic double
_Complex` 16 aligned to 16 (accessed through `libatomic`).

## The composite table

Each entry (`Composite`) has:

- `tag`: the tag, or none for an anonymous structure or union;
- `isUnion`;
- `members`, in declaration order;
- `size` and `align` in bytes;
- `complete`: false for a declared but not yet defined tag;
- `hasFlexibleArray`;
- `packed`: whether `__attribute__((packed))` applies to the type;
- `defRange`, optional: the definition, from the `struct` or `union`
  keyword to the closing brace, whose position (`defRange.stop`) is where
  the type is completed, so that a nested definition comes before the one
  around it; none while incomplete (and for entry 0). After linking it is
  that of the unit whose entry was kept;
- `transparentUnion` (default false): GCC's `transparent_union`
  (*Transparent unions*, below);
- `mayAlias` (default false): GCC's `may_alias` on the definition
  (*Types*, *May-alias types*). Linking refuses units that define it with
  and without the attribute;
- `linkedForward` (default empty; set by linking only, `Link.link`): for
  an incomplete tagged entry of a linked program that stands for forward
  declarations of the tag, when other units define it differently, the
  entries of those definitions: complete, not local to a function, of the
  same kind and tag, and none of the forward declarations' own units (a
  unit's own definition of the tag is another type, as one of prototype
  scope is). The entry is compatible with each of them
  (`Program.linkedTagCompat`; `Compatible.linkedTag` and, of their atomic
  versions whatever their sizes, `Compatible.atomicLinkedTag`), as C11
  6.2.7p1 makes the incomplete type of one translation unit compatible
  with the completion of its tag in each other unit; the completions stay
  incompatible with each other (compatibility across units is not
  transitive). A pointer type derived from such an entry has the generic
  pointer tag in the interpreter's effective types (docs/INTERP.md). The
  table of one translation unit has none;
- `linkedCompatible` (default empty; set by linking only, `Link.link`;
  decision 95a): for a complete entry of a linked program, the entries of
  other units' definitions of the same kind and tag (or both untagged)
  that are compatible with it as C11 6.2.7p1 makes definitions in separate
  translation units compatible, though they are not the same type, so that
  linking keeps them apart (each unit's members keep that unit's types).
  They are complete and not local to a function, of the same size and
  alignment, and their members correspond, by position (for a union, by
  name, in any order, and its unnamed members, anonymous structures and
  unions and unnamed bit-fields, in their order among those), with the
  same names, offsets, bit-field widths and qualifiers, and with
  compatible types: compatible as `Compatible` makes types compatible
  within a program (an array of unknown length and one of a constant
  length, a function type without a prototype and a prototype whose
  parameter types the default argument promotions leave unchanged, an
  enumerated type and its compatible integer type), with two composites
  compatible when they are one entry or the table relates them
  (`linkedForward` or `linkedCompatible`: a structure whose member points
  to a tag one unit leaves incomplete, or to two such compatible
  definitions). Each entry of a pair lists the other. The two entries are
  compatible (`Program.linkedTagCompat`; `Compatible.linkedTag` and
  `Compatible.atomicLinkedTag`); nothing else is: compatibility across
  units is not transitive, so two entries that list a third need not list
  each other, and are then incompatible (a unit that leaves `struct H`
  incomplete and two units that complete it differently, each with a
  `struct S { struct H *h; }`: the first unit's `S` is compatible with
  each of the others', which are not with each other). Definitions that
  are the same type (identical, a composite they reach incomplete in one
  unit only when it is in the other) share one entry, as before; a
  structure or union with a flexible array member and one with an array of
  constant length there are of different sizes and are not linked, nor
  are alignment specifiers compared (only the members' offsets and the
  composite's alignment). In the interpreter's effective types, an object
  of a pointer type derived from one entry of such a pair may be read
  through the corresponding pointer type derived from the other, and
  through nothing else that its own type does not allow
  (docs/INTERP.md). The table of one translation unit has none.

Each `Member` has a name (none for unnamed bit-fields and anonymous
members), a type, a byte offset and an alignment (`align`): the alignment
it was placed at, which is what GNU `__alignof__` gives for it. Apart from
it, a member records the alignment specifiers its own declaration has
(#117), as `DeclLoc` does for an object (*Objects*): `alignas`, the largest
of its `_Alignas` (C23 `alignas`) specifiers, with `_Alignas(type)` giving
the type's alignment (none without one, for `_Alignas(0)` alone, and always
for a bit-field, C11 6.7.5p2), and `gnuAligned`, the largest of its GCC
`aligned` attributes (`aligned` without an argument is the target's largest
alignment; an aligned typedef in the member's type is not one). Each is
optional in JSON, omitted when none, and at most `align` (the decoder
checks both, and that `alignas` is at least the alignment of the member's
type, C11 6.7.5p4). An anonymous structure or union member has the
`_Alignas` of its declaration; GNU attributes among its declaration
specifiers (`__attribute__((aligned(16))) struct { int q; };`) are
ignored, as GCC ignores them, both here and in the layout (those of the
structure or union type itself are the type's).

A member also has `declRange`, optional: the range of the member
declaration (struct-declaration, C11 6.7.2.1p1) it comes from, from its
first declaration specifier to its `;` (`declRange.stop` is the `;`'s
position; a leading `__extension__` is not in it). The members that the
declarators of one declaration declare share it (`int a, b;` gives `a` and
`b` the same range), and an anonymous structure or union member has the
range of its own declaration. It places the structures, unions and enums
defined in a member list: a definition inside a member's declaration, as
`inner` in `struct outer { struct inner *p; struct inner { int a; } in; };`
(where `in` has the range of `struct inner { int a; } in;` and `p` that of
`struct inner *p;`), has its `defRange` inside that member's
`declRange`. Inside is in the order of the unit (*Source positions*: by
`offset` in one file, else by `sections`), of both ends: compare positions
so, not by lines and columns, which need not order the declarations (with the built-in
preprocessor, the declarations of one macro invocation, such as one that
expands to `int a; int b;`, all have the invocation's file, line and
column at both ends; the external preprocessor gives columns in the
expanded text). By offset, the member declarations of a list do not
overlap, so a definition directly inside a member list is inside the
`declRange` of the members of exactly one declaration, unless that
declaration declares no member: a tagged definition alone (`struct inner {
int a; };` in the list, which declares nothing, `decl.does-not-declare`)
or a `_Static_assert` gives no member, and so no range. This holds in the
table of one translation unit: after linking, a composite's `defRange` and
its members' `declRange`s are those of the unit whose entry was kept, and
the entries of a nested type and of the type around it may be kept from
different units, whose positions are not comparable. It is none when typing
had no tokens to place the `;` (a syntax tree typed without them,
`Elab.DeclSource`, as `scopeStart` of a `DeclLoc`), and for the members of
the structures the frontend declares itself, such as `__va_list_tag`,
which have no source. `WellTyped` and the checker do not constrain it.

A bit-field also has a `BitFieldLayout`:

- `unitOffset` and `unitSize`: the storage unit, in bytes. This is the
  naturally aligned unit of the declared type that contains the field, when
  that unit lies inside the composite, is aligned in every object of it
  (the composite's alignment is at least the declared type's, which a
  packed composite's may not be: GCC then accesses the bytes that hold the
  field, on AArch64 too) and shares no byte with another
  memory location of a structure (C11 3.14: an ordinary member, or a
  bit-field outside the field's run of adjacent nonzero-width bit-fields;
  a member of size 0 has no bytes, except the last one, such as a flexible
  array member, which counts as reaching the end of the structure).
  Otherwise it is the smallest run of bytes that covers the field. All the
  units of a composite are computed in one linear pass
  (`Layout.bitFieldUnits`), and `Layout/Theorems.lean` proves these
  properties for exactly the units it computes. A volatile access reads and writes exactly this unit,
  so it never touches another member, as GCC does. In a union every member
  shares the storage, so only the first three conditions apply.
- `bitPos`: the position of the field's least significant bit within the
  unit, counting from the least significant bit of the unit read as a
  little-endian integer;
- `width` and `signed` (the signedness of the declared type).

The member offset of a bit-field is the offset of the byte that holds its
first bit. Members of anonymous structures and unions are reached through
the anonymous member (whose name is none); the elaborator resolves such
accesses to a chain of member accesses.

A bit-field read promotes (C11 6.3.1.1p2) by its width, as in GCC and for
every declared type: to `int` when `int` represents every value of the
field, to `unsigned int` for an unsigned field as wide as `int`. A field
wider than `int` keeps its declared type when it is as wide; otherwise,
as in GCC, it has a type of exactly its width and signedness, in which
arithmetic on it is done: `long` or `unsigned long` for a 64-bit field of
a 128-bit type, and otherwise the kind `bits signed width` (so `s.f + 1`
on an `unsigned long f : 40` holding `2^40 - 1` is 0, and `s.f == -1` is
true for it when it holds `2^40 - 1`). The promotion is a `conv
intPromotion` to that type. The usual arithmetic conversions treat it as
an integer type of its width (an `unsigned long f : 40` with a `long`
gives `long`, a `long g : 48` with it the 48-bit signed type), and a
default argument promotion passes its value as one of its carrier.

The values of an assignment, compound assignment, increment or decrement
of a bit-field, and of a comma expression or statement expression whose
value is one of these, are bit-field values too (they promote by the
field's width, as in GCC: `(0, s.f) - 4` is `-1` for an `unsigned f : 5`
holding 3). The type `_Generic`, `sizeof`, `__alignof__`, `typeof` and
`__auto_type` see for a bit-field value is GCC's type of the field: the
declared type when the field is as wide, otherwise the standard integer
type of exactly its width and signedness if there is one (an `unsigned
long f : 8` is an `unsigned char`, a `long f : 32` an `int`, an `__int128
f : 64` a `long`), and otherwise the `bits` kind of its width and
signedness (an `int f : 5`, an `unsigned long f : 40`), so `sizeof ((0,
s.f))` is 1 for the first and `typeof (s.x + 1)` declares a 40-bit object
for the second. A statement expression whose value is a bit-field value
and which frees variable length arrays keeps it in a temporary of that
type. `typeof` of a bit-field lvalue itself is an error
(`expr.typeof-bitfield`, C23 6.7.2.5p2), as in GCC, and so is
`__auto_type` initialised by one.

### Layout rules

The backend takes every layout from the table and never recomputes one.
The table is produced by `LeanCFrontend.Layout.layout`, which implements the
System V AMD64 ABI §3.1.2 rules and the AAPCS64 rules as GCC applies them
(the target's `compositeLayout` rule, `sysv` or `aapcs64`). Both place
members alike; they differ only in what unnamed bit-fields contribute to a
composite's alignment (below). The properties PLAN.md lists are proved, for
both, in `LeanCFrontend/Layout/Proofs.lean` and restated in
`LeanCFrontend/Layout/Theorems.lean`.

A member is packed when the structure is, or when it has
`__attribute__((packed))` itself.

- An ordinary member starts at the next multiple of its alignment. That
  alignment is the larger of its type's alignment and any explicit
  alignment (`aligned`, `_Alignas`). For a packed member it is the
  explicit alignment alone, so 1 when there is none.
- A bit-field of nonzero width starts at the next free bit, unless it would
  cross a boundary of a unit of its declared type (units are aligned to the
  type's alignment). In that case it starts at that boundary. A packed
  bit-field always starts at the next free bit. A bit-field with an
  explicit alignment (even `aligned(1)`) first has its start rounded up to
  that alignment, so to a byte at least.
- A zero-width bit-field moves the position to the next boundary of the
  larger of its declared type's alignment and its explicit alignment, and
  occupies nothing. Its explicit alignment does not raise the composite's.
- A flexible array member is placed like an ordinary member of size 0, and
  must be last.
- The alignment of a composite is the largest of:
  - the alignments of its ordinary members;
  - the type alignments of its named nonzero-width bit-fields (only their
    explicit alignments, for packed ones);
  - any `aligned` attribute on the type;
  - on AArch64 only (`aapcs64`): the type alignments of unnamed
    nonzero-width bit-fields, like named ones (only their explicit
    alignments, for packed ones), and the type and explicit alignments of
    zero-width bit-fields, *even in a packed structure*.

  On x86-64 (`sysv`), unnamed and zero-width bit-fields don't contribute.
  For example `struct { char a; int : 0; char b; }` has size 5 and
  alignment 1 on x86-64, but size 8 and alignment 4 on AArch64.
- The size is the smallest multiple of the alignment that covers every
  member. In a union every member starts at offset 0.

GNU extensions accepted in GNU dialects, in system headers, and inside
`__extension__` (the declaration, or the expression, that follows it) in
every dialect:

- zero-length arrays;
- empty structures and unions, of size 0, and structures and unions with
  no named member, only unnamed bit-fields (C11 6.7.2.1p8 leaves them
  undefined; `decl.no-named-members` outside these, where GCC's
  `-pedantic` diagnoses them too; an anonymous structure or union member
  counts as named, as in GCC);
- a structure with a flexible array member (or a union containing one) as
  a member of another structure, or as an array element;
- enumeration values outside `int`, and forward references to enum tags;
- `sizeof` and `_Alignof` of `void` and of function types, and pointer
  arithmetic on them.

Outside these, the ISO rules apply. A flexible array member must also be
the last member of a structure (not a union) with another named member;
its declaration declares nothing else. An `_Alignas` on a member, like one
on an object, cannot reduce the alignment its type requires
(`decl.alignas-too-small`).

## The enum table

Each entry (`EnumInfo`) has:

- the tag;
- the compatible integer type (`compatible`), which also gives the size;
- whether a C23 fixed underlying type was given;
- the enumerators with their values;
- whether the constants have the enumerated type (`constantsHaveEnumType`);
- `complete`;
- `defRange`, optional: the definition, from the `enum` keyword to the
  closing brace of the enumerator list; none without one (C23 `enum E :
  T;` is complete but has none).

The rules follow GCC, which `tests/layout/enums*.c` cross-check in every
dialect.

**C11 and C17, and GNU dialects, without a fixed type.**

- While the enum is being defined, each enumeration constant has type `int`
  if its value fits `int`. Otherwise it has the type of the expression that
  gave its value, or for an implicit value (the previous one plus 1) the
  previous constant's type. If the implicit value does not fit that type,
  it is widened to the first of `int`, `long`, `long long` and `__int128`
  (or of `unsigned int`, `unsigned long`, `unsigned long long` and
  `unsigned __int128`, when that type is unsigned) that holds it, keeping its signedness as GCC 13 and later
  do; if none does, it is an error (`enum.overflow`).
- In C11 and C17, a value outside `int` is a constraint violation
  (`enum.value-out-of-range`). In GNU dialects it is accepted with a
  warning (GCC's with `-pedantic`), and in C23 it is accepted. In a system
  header and after `__extension__` it is accepted without a diagnostic, in
  every dialect; `--emit=c` prints the definition of such an enum after
  `__extension__`, so that the output of glibc's `enum EPOLL_EVENTS`
  (`EPOLLET` is `1u << 31`) elaborates again without one.
- After the definition, if every value fits `int`, the constants have type
  `int`. The compatible type is then `unsigned int` if no value is
  negative, and `int` otherwise.
- If some value does not fit `int`, every constant has the enumerated type.
  The compatible type is then the smallest unsigned type of
  `unsigned int`, `unsigned long`, `unsigned long long` and
  `unsigned __int128` that holds every value, when no value is negative.
  Otherwise it is the smallest signed type of `int`, `long`, `long long`
  and `__int128`. (Values beyond 64 bits need GCC 13 or later as the
  oracle; GCC 11 rejects them.) (So `enum { A = 1, B = 0x100000000 }`
  is compatible with `unsigned long`.)
- An enum with `__attribute__((packed))` (after `enum` or after the closing
  brace) considers `unsigned char` and `unsigned short` (or `signed char`
  and `short`) first, so its compatible type is the smallest that holds
  every value. `packed` with a fixed underlying type is rejected
  (`unsupported.attribute`).

**C23 with a fixed underlying type** (`enum E : T`).

- The compatible type is `T` without its qualifiers.
- The type is complete from the `:` on.
- The constants have the enumerated type, both during and after the
  definition.
- Every value must be representable in `T`.

Completing an enum declared with a fixed underlying type without one, or
the reverse, is an error (`decl.enum-underlying`). An enumeration constant
whose name is already declared in the scope is an error, and the earlier
declaration stays in force.

In GNU dialects, a reference to an `enum` tag that has not been defined
declares an incomplete enumerated type, as GCC does. In ISO dialects it is
an error. The compatible type of a GNU enum follows GCC (the target's
`enumRule`, `gcc`), as above. An incomplete enumerated type is compatible
with no integer type: only once it is complete is it compatible with its
compatible type (so `void f(enum E *); void f(unsigned *);` conflicts
before the definition of `enum E`, as in GCC). A conversion to an
enumerated type that is incomplete at that point, by a cast or as if by
assignment (an argument for a parameter of that type), is an error
(`conv.incomplete`; GCC: "conversion to incomplete type"), also when the
enum is completed later in the unit: no conversion in the AST is to an
enumerated type that was incomplete where it occurs, although the enum
table gives each enum's final state. An argument is converted to its
parameter's type after all the arguments of the call are evaluated, as
in GCC, so a later argument may complete the type (`g(1, sizeof(enum E {
A }))`, where `enum E` and `g` were declared in the same block).

### Erasing enumerated types

`Ast.Program.eraseEnums` (module `LeanCFrontend.Ast.EraseEnums`, which
imports only the AST; issue #374) is the program with every complete
enumerated type `enum id` replaced by `int k`, `k` being the entry's
`compatible` (the C23 fixed underlying type, when there is one), for
consumers whose semantics of types has no enum table. `lean-cfront
--emit=json --erase-enums` writes it (`--emit=json-roundtrip`,
`--emit=data` and `--run` accept the flag too, for the round trip and the
cross-checks), after checking it.

- It replaces the type wherever a type occurs: nested in pointer, array,
  function and atomic types; in the member types of the composite table;
  in the types of objects, functions, parameters and locals; in the type
  of every expression and in the types the nodes carry (the operands of
  `sizeof` and `_Alignof`, casts, compound literals, a call's function
  type, the computation types of compound assignments, increments and
  atomic read-modify-writes, a `vmStatic` declaration's type); in static
  initialisers; and in the typedef table.
- An incomplete enumerated type (a GNU forward declaration never
  completed) stays as it is, and so does a C23 enumerated type with
  underlying type `bool` (`enum E : bool`): `_Bool` has conversion rules of
  its own where an enumerated type has those of the other integer types
  (`e += p` tests a pointer for `_Bool`, and takes its value for any other
  integer type), so erasing it would change the program. The enum table
  stays as it is, so that these still resolve; nothing else changes
  (names, values, positions, the written typedef names of `QualType`, the
  flattened static data).
- An enumeration constant (an `intConst` node) keeps its value. Its type is
  `int` when the frontend gives it `int` (C17 6.7.2.2p3), and the
  compatible type where it gives it the enumerated type (a C23 fixed
  underlying type, or GNU values outside `int`: `constantsHaveEnumType`).

`Check.WellTyped.eraseEnums` proves that the erasure of a well-typed
program is well typed, given `Check.EnumsErasable p`: the compatible type
of each complete enum is a valid integer kind (`IntKind.wf`), which the
checker asks of `int k` but not of `enum id`; the elaborator gives every
enum a standard integer type or a valid `_BitInt` as its compatible type,
and the CLI checks the erased program again in any case. The erasure
keeps the size and alignment of every type on every target
(`Check.sizeOfTy_eraseEnums`, `Check.alignOfTy_eraseEnums`,
`Check.sizeofValue_eraseEnums`, `Check.alignofValue_eraseEnums`; and the
erased program's tables give the same answers, `Check.sizeOfTy_pe`), so
the static data are the same bytes. The erasure is plain structural
recursion; the compiled code runs `Program.eraseEnumsFast` (`@[csimp]`,
proved equal), which erases each node of the program's shared types once,
through one memo for the whole program, and keeps a type that mentions no
complete enumerated type as the same value: so a type exponentially larger
as a tree than in memory (#258) costs no more to erase than to store, and
the erased types are shared as the original ones are. The walk over types
uses an explicit stack, and the walks over lists are tail recursive, so a
type as deep as a long typedef chain, or a program with many declarations,
does not use the native stack.

The erasure keeps what the elaborator and the checker decide, not what the
interpreter decides at run time from the identity of types. Two distinct
enumerated types with the same compatible type are not compatible (C11
6.2.7p1): a call through a function pointer whose type differs from the
function's only in them is undefined (6.5.2.2p9), and so are a `va_arg`
of one for an argument of the other and an access to a stored `enum E *`
through an lvalue of type `enum F *` (6.5p7). `--run` reports these, and
`--run --erase-enums`, in which the two types are the same, runs on. A
program without such undefined behaviour gives the same results.

## Declarations

### Objects

Each `GlobalVar` records:

- the C name and the symbol name. The symbol is the `__asm__` label if one
  was given, on this declaration or an earlier one. A label on a later
  declaration renames an earlier unlabelled one, as in GCC, for references
  made before it too. Several C names may share a symbol through labels
  (glibc's `__REDIRECT`). Each C identifier with linkage is one entity,
  with its own declarations, type, label and attributes, as in GCC (#153,
  decision 39): every declaration of the identifier with external linkage
  is of it (C11 6.2.2p2), a block-scope `extern` one included when a local
  declaration hides the file-scope one (6.2.2p4, #363). `globals` has one entry per symbol: the entity that defines
  it, or else the first declared. The others are in `sharedGlobals`, each
  with that entry's `symbol` (so a consumer finds the entry by the symbol),
  status `declaration`, no initialiser, and its own `attrs`; its name is
  not that of an entry of `globals` with linkage or of `functions`
  (`WellTyped` requires all of this, `sharedGlobalOK`). A reference has
  the type the identifier has where it is made (C11 6.2.7p4): the
  composite of the types of the declarations of the chain visible there
  (each the composite with the visible prior one's, if that has linkage,
  else its own), compatible with the entity's `type`, the composite of all
  its declarations. So a block-scope `extern int a[4];` completes `a` in
  its block only, and one whose prior declaration a local hides has its
  own type (#363, #369). Where two such declarations differ in the
  alignments of aligned types (`Quals.align`, which compatibility
  ignores), the composite has those of the visible prior declaration for
  an entity with external linkage, and those of the later one, with its
  typedef names, for one with internal linkage, as GCC 14 keeps the
  latest declaration's type there (#550): after `static L *p; static long
  *p;`, with `typedef long L __attribute__((aligned(16)))`, a reference
  to `p` has the type `long *` and `__alignof__ (*p)` is 8 (16 for `L *p;
  long *p;`), also through `extern long *p;` and, in its block, a
  block-scope `extern long *p;`; and so for a function (`__alignof__ (*f
  ())`), but for an old-style definition (without a prototype), which
  keeps the prior declaration's (`static L *f (void); static long *f ()
  { ... }` gives 16). Two pointer types that differ make, whatever the
  linkage, a pointer type without an alignment, as GCC makes a pointer
  type of its own (`static long *p; static P p;`, `P e; long *e;` and `P
  e; P2 e;` give `__alignof__ ((0, p))` 8 for `typedef long *P
  __attribute__((aligned(32)))` and another such `P2`; `P e; P e;` 32;
  and so for a call's result, `P f (void); long *f (void);`). Where the
  alignments differ, the typedef names below the top are the preferred
  declaration's alone (no `L` on the pointee after `static L *p; static
  long *p;`). The entity's `type` is the composite as before, with the
  first declaration's alignments. (A call `h(1)` through an object `h` whose
  declarations are all out of scope, which GCC 14 makes, has the entity's
  `type`: *Functions*, #398.) A reference
  records the C identifier it was made through: `var (global s none)`
  through the entry's own name, and `var (global s (some n))` through the
  other name `n`, with the type it was made with, compatible with `n`'s
  own (which need not be compatible with the entry's: glibc declares `stat`
  with the label `stat64` under `_FILE_OFFSET_BITS=64`). So a call `g()`
  after `int g(void) __asm__("f");` is a call through `g`, which is not
  inline, even when `f` is an inline definition. Two definitions of
  one symbol are an error (`decl.redefinition`), and so is a symbol shared
  by an object and a function (`decl.redeclared`).

  Two C identifiers that share a symbol through `__asm__` labels (`int a
  __asm__("s"); extern int b __asm__("s");`) are distinct objects, as in
  GCC 14 (black-box tests, x86-64 and AArch64; #382), though they name
  one storage. A static initialiser folds `&a == &b` to 0 and `&a != &b`
  to 1, as it does for the addresses of any two objects at the same
  offset unless both may be null, as two undefined weak symbols' may
  (`Elab.ptrCompare`, which refuses those), also through
  integers (`(unsigned long)&a == (unsigned long)&b`) and in a
  conditional's condition (`&a == &b ? &x : &y` is `&y`). Like the
  comparison of any two objects with static storage, `&a == &b` is not
  constant for `__builtin_constant_p` (*Builtins*), which is 0 for it, as
  in GCC 14. Each has its own definition status: after the declarations
  above, `__builtin_constant_p(&a == 0)` is 1 (`a` is a tentative
  definition) and `__builtin_constant_p(&b == 0)` is 0 (`b` is not
  defined, and GCC 14 folds that comparison only after other comparisons
  of `&b`; the frontend follows a unit without them). At run time the
  program keeps the comparison, of one address with itself: the
  interpreter gives 1, as GCC does for the two addresses passed through
  pointers, but GCC folds a comparison written `&a == &b` in a function
  to 0, even at `-O0`; `--emit=c` writes both declarations with the
  label, so the C it emits behaves as the source does under GCC.

  The entry's `attrs` are the symbol's (GCC 11, 13 and 15 as a black box).
  When an entity defines the symbol, they are its own, and `weak` also
  when another name with `weak` is referenced: `extern int wx
  __asm__("x") __attribute__((weak)); int x = 1;` is a strong definition
  of `x`, and a weak one once a function body or static initialiser
  refers to `wx` (`sizeof wx` does not, nor does the body of an inline
  definition, which GCC does not output at `-O0`, unless it is
  `always_inline` and called from a body that counts, since GCC inlines
  it there at `-O0`). The `section`,
  visibility and `used` attributes of the other names have no effect on
  the definition. When no entity defines the symbol, its attributes are
  those of the names that are referenced, combined (`weak` and `used`
  when one has them, the first section and visibility); when none is,
  those of the names used in the sense of C11 6.9p5 (*Used external
  identifiers*: GCC outputs nothing of the symbol then, but the link check
  reads whether it is weak), combined in the same way; or the entry's own
  when none is used either. GCC also drops a reference in code it removes at
  `-O0` as unreachable (`if (0) return wx;`), where the frontend counts it.
  When the symbol's attributes are not the entry's own, those are
  `ownAttrs` (optional; absent when they are the same);
- the type: the composite type of all its compatible declarations (C11
  6.2.7). An incomplete array becomes complete from an initialiser or a
  later declaration;
- the linkage (`external`, `internal` or `none`), by C11 6.2.2;
- the status:
  - `definition`, when there is an initialiser;
  - `declaration`, when every declaration is `extern` without an
    initialiser;
  - `tentative`, otherwise.

  A tentative definition is a definition with a zero initialiser at the end
  of the translation unit (6.9.2). A tentative definition of an array of
  unknown size gets one element, with a warning;
- `common`, optional (absent means false): whether the object is a common
  symbol, as GCC's `common` attribute makes it (GCC manual, *Common
  Variable Attributes*; GCC 11, 13 and 15 as a black box). It is true when
  the status is `tentative`, the linkage `external`, the object is neither
  weak nor in a named section, and its *last* tentative definition has the
  attribute: `int x; int x __attribute__((common));` is a common symbol,
  `int x __attribute__((common)); int x;` is not, and `extern`
  declarations do not count. A common symbol has no section: the linker
  merges the common symbols of one name into one object of the largest
  size and alignment, a strong definition of the name prevails over them,
  and they prevail over weak definitions (`Link.link` does the same). With
  an initialiser, `static`, at block scope, or with `weak` or `section`,
  the attribute has no effect, as in GCC; on a thread-local object (which
  GCC makes a TLS common symbol) it is `unsupported.attribute`. `readOnly`
  is still the type's (`const int x __attribute__((common));`), but a
  common symbol is never in a read-only section. `nocommon` is the default
  without `-fcommon` (below), and has no other effect than `nocommon`
  (below): `common` after `nocommon` on the same object, in one attribute
  list or an earlier declaration, is ignored with a warning,
  and so is `nocommon` after `common` (`attr.ignored`, as GCC); both are
  ignored with a warning on a function or a typedef. Within one
  declaration, "after" is GCC's order: the declarator's attributes and
  those after it, then those before the declarator, then the specifiers'
  (`__attribute__((nocommon)) int x __attribute__((common));` is a common
  symbol). A GNU alias of a common symbol is an error (`decl.alias-common`;
  GCC's assembler rejects it), and a common symbol that shares its symbol
  with another definition, tentative or not, through assembler names is
  `unsupported.common-symbol` (GCC's result depends on their order), as
  is one that another declaration of its symbol makes weak (GCC's
  assembler rejects it). The value is settled in three steps:
  - **Eligibility, per declaration.** While a declaration is elaborated,
    `common` is set from that object's own declarations by the rule above,
    with `weak` and `section` counted only as far as those declarations
    give them. Each `__asm__` name of a symbol is its own entry at this
    point: in `int c __attribute__((common)); extern int wc __asm__("c")
    __attribute__((weak));`, `c` is common and not weak, and `wc` is weak
    and not common.
  - **Resolution by symbol.** Symbol resolution (`Elab/Symbols.lean`,
    `resolveSymbols`, `symbolAttrsOf`) then computes each symbol's
    attributes on its owner. It does not merge every declaration's
    attributes:
    - For a defined symbol (a common tentative definition counts as
      defined), the owner keeps its own attributes. It gains `weak` only
      if another name that is weak is referenced; `section` is never taken
      from another name.
    - For a symbol without a definition, the attributes of the referenced
      names are combined. If none is referenced, those of the used names
      are; failing that, the owner's own.

    If the result makes a common object weak or puts it in a section, the
    program is refused (`unsupported.common-symbol`, as for `return wc;`
    in the example above), and that result is not written to the object.
    A `nocommon` object that becomes weak or sectioned loses `nocommon`.
    So no stage of elaboration stores `common` together with `weak`.
  - **The invariant.** A program that passes the checker satisfies
    `GlobalWT` (Check/WellTyped.lean):
    - `common` implies `tentative` status, `external` linkage, not
      thread-local, `attrs.weak` false and no `attrs.sectionName`;
    - `nocommon` implies the same, and `common` false.

    The public `LeanCFrontend.elaborate` and the CLI check before
    returning a program, so their results satisfy it. An AST returned with
    errors by the low-level `Elab.elaborate` need not. Neither need one
    decoded and re-emitted with `--decode-json --no-check`: the JSON
    decoder does not check this combination.

  With
  the option `-fcommon` (`Options.fcommon`, docs/INTERFACE.md, *Tentative
  definitions*), a last tentative definition without the attribute (or
  whose `common` or `nocommon` is ignored) counts as having `common`, so
  every such object but a thread-local one (an ordinary definition then,
  as in GCC) is a common symbol. Every other tentative definition is an
  ordinary zero-initialised definition, never a common symbol;
- `nocommon`, optional (absent means false): whether the object is a
  tentative definition that would be a common symbol under `-fcommon` but
  for the attribute `nocommon` on its last tentative definition (not
  ignored): the status is `tentative`, the linkage `external`, the object
  is neither thread-local, weak nor in a named section (by its symbol's
  attributes, which another name of the symbol may make weak), and it is
  not `common`. It is recorded with or without `-fcommon`
  (`int x __attribute__((nocommon));`, but not `int x
  __attribute__((nocommon)); int x;`), and changes nothing in this
  translation unit; `--emit=c` writes the attribute, so that its output
  means the same with `-fcommon`;
- whether it is thread-local (`_Thread_local`, `thread_local`, `__thread`;
  only at file scope, or at block scope with `static` or `extern`, C11
  6.7.1p3), and its TLS model when `tls_model` gave one (`none` means the
  default for the object; `tls_model` on an object that is not thread-local
  is ignored with a warning). All declarations of an object agree on
  whether it is thread-local (6.7.1p3, `decl.thread-local-mismatch`);
- its alignment in bytes: the largest of the type's alignment (of the
  final type, so a tentative definition of a structure completed later has
  that structure's alignment), any `_Alignas` and any `aligned` attribute,
  except that, as in GCC 14 (#350), `aligned` on a declaration where the
  type is complete may lower the alignment below the type's (`_Alignas`
  may not, 6.7.5p4): the type's alignment counts only when a declaration
  has no `aligned` attribute or has one where the type is incomplete
  (before an initialiser gives an array its bound, and after an earlier
  declaration has: `long b[] __attribute__((aligned(2))) = {1};` is
  aligned to 8, at any scope, `extern long c[2]
  __attribute__((aligned(2))); long c[] __attribute__((aligned(2)));` to
  2), so
  `long a __attribute__((aligned(4)));` is aligned to 4, and to 8 with
  `extern long a;` before or after it, and `struct S s
  __attribute__((aligned(2))); struct S { double d; };` to 8 (not on a
  variable length array, `unsupported.attribute`; on a member `aligned`
  never lowers the alignment, as in GCC); and, on x86-64, for an object of array type of at least 16 bytes that
  no declaration gives an explicit alignment, 16 (System V AMD64 ABI
  §3.1.2, `Target.arrayObjectAlign`; with `_Alignas` or `aligned`, GCC uses
  that alignment instead, so `_Alignas(4) char a[16]` is aligned to 4;
  AAPCS64 has no such minimum; the array type's own alignment, which `_Alignof` gives and
  array members use, is unchanged);
- `explicitAlign`, optional: the alignment its declarations give the
  object explicitly, the largest of their `_Alignas` (other than
  `_Alignas(0)`, which has no effect, 6.7.5p6) and `aligned` attributes on
  the object, even when it is the alignment the object would have anyway:
  so `_Alignas(16) char g[16];` (16 is the x86-64 minimum for that array)
  has 16 and `char h[16];` none. An aligned typedef in the type is not one
  (it is the type's, `Quals.align`). With one, the ABI's array minimum
  does not apply (above, block-scope `static` objects included); `align`
  is at least `explicitAlign`, and more when the type's alignment counts
  and needs more (`extern int k __attribute__((aligned(2))); int k;` has
  `align` 4 and `explicitAlign` 2, while `int k
  __attribute__((aligned(2)));` alone has `align` 2, #350);
- its `section`, `alias`, `weak`, `visibility` and `used` attributes
  (`section` on a parameter, a member, a typedef or an automatic object
  is an error, `attr.section-not-allowed`, as in GCC; a C23
  `[[gnu::section]]` after the type specifiers appertains to the type and
  is ignored with a warning, `attr.ignored`, as GCC ignores it). A
  `section` or assembler name that conflicts with one an earlier
  declaration gave is ignored with a warning (`attr.section-conflict`,
  `decl.asm-label-conflict`): the first is kept, as GCC keeps it. An alias
  chain must end at a symbol defined here other than as an alias
  (`decl.alias-undefined`, `decl.alias-cycle`);
- its position `loc`: that of its definition, when it has one with an
  initialiser, else of its first declaration; and `outputLoc`, optional,
  where GCC (at `-O0`) outputs the object among the file-scope `asm` and
  the function definitions, when that is not `loc`: at its first
  declaration that is a definition (tentative or not), is of a
  thread-local object, or has a `section` attribute (an `extern`
  declaration without either does not count). A declaration at block
  scope stands for the position of the function definition it is in: GCC
  outputs the object before that function. So `int t; asm(...); int t =
  1;` outputs `t` before the `asm`, and `extern int e; asm(...); int e =
  1;` after it. A lifted block-scope static has no `outputLoc`: GCC
  outputs those at the end of the translation unit;
- `declLocs`: all its declarations, at file and block scope, definitions
  (tentative or not) included, in source order; none for a compound
  literal. Each is a `DeclLoc`: the position `loc` of its identifier; its
  `scope`, `file` or `block`; its own `status`, that of this declaration
  alone (`definition`: with an initialiser, or an alias; `tentative`
  (6.9.2p2): at file scope, without an initialiser, with `static` or no
  storage-class specifier; `declaration`: otherwise, so an `extern`
  without an initialiser, at either scope), where the object's `status`
  combines them all; and its storage-class specifier as written,
  `storage`: `extern`, `static` or `none` (`_Thread_local` and C23
  `constexpr` are not storage classes here, so `constexpr int c = 1;` at
  file scope has `none`). These are the facts that decide linkage (6.2.2)
  and the definition (6.9.2), so a consumer need not reread the source: in
  `extern int x; int x; int x = 3;` they are `(file, declaration, extern)`,
  `(file, tentative, none)` and `(file, definition, none)`. A lifted
  block-scope `static` object has the one `(block, definition, static)`.
  Each also records the alignment specifiers of that declaration alone
  (#111), apart from the object's effective `align` and its
  `explicitAlign` (the largest over all declarations): `alignas`, the
  alignment it specifies with `_Alignas` (C23's `alignas` is the same
  specifier), the largest of its specifiers (6.7.5p6), `_Alignas(T)` giving
  `T`'s alignment, none without one (and for `_Alignas(0)` alone, which
  has no effect); and `gnuAligned`, the alignment it specifies with GCC's
  `aligned` attribute on the declared object (`__attribute__((aligned(N)))`
  or `[[gnu::aligned(N)]]`, the largest; `aligned` without an argument is
  the target's largest alignment, 16), none without one. A declaration that
  has both records both (`_Alignas(8) int m __attribute__((aligned(16)));`).
  An aligned typedef in the type is neither (it is the type's,
  `Quals.align`). So a consumer can tell apart `_Alignas(16) int a;`
  (`alignas` 16) from `int a __attribute__((aligned(16)));` (`gnuAligned`
  16): C11 6.7.5p7 requires the declarations of an object that have an
  alignment specifier to specify equivalent alignments where the
  definition has one, while GCC treats `aligned` as a minimum and accepts
  `aligned(4)` on a declaration against `aligned(16)` on the definition;
  `_Alignas(4) struct s g;`, where `struct s` has alignment 4, from `struct
  s g;` (`alignas` 4 against none; both have `align` 4, and `explicitAlign`
  tells them apart too, 4 against none); and, in
  `_Alignas(4) extern int a[4]; int a[4] = {3};`, the definition's own
  specifier (none) from the redeclaration's (4), where the object's
  `explicitAlign` is 4.
  Each also records `spelling`, the typedef names that declaration alone
  was written with (#193; *Types*, *Typedef names*): `type`, the outermost
  one of its declared type (`I` for `extern I x;`, and `A` for `A z = {1,
  2};` with `typedef int A[];`, completed to `int[2]`), none without one.
  The object's own type has its definition's, or else its first
  declaration's.
  Each also records its `provenance` (#194, *Declaration provenance*
  below), so that a declaration in a system header and a definition in a
  program's file are both identified.
  Each declaration that a declarator declares also records where the
  scope of its identifier begins and ends (#117). `scopeStart` is the
  position of the last token of that declarator (the whole declarator of
  an init-declarator or of a function definition): the scope begins just
  after it (C11 6.2.1p7), so in `int x[4]; void f(void) { extern int
  x[sizeof x / sizeof(int)]; }` the `x` of `sizeof x` is the file-scope
  declaration's. A block-scope one also records `scopeEnd`, where the
  scope ends (6.2.1p4): the position of the last token of the innermost
  block that contains the identifier, the `}` of a compound statement (a
  function body or a statement expression's included), or the last token
  of a selection or iteration statement or of one of their sub-statements
  (6.8.4p3, 6.8.5p5). A reference whose `loc` is after `scopeStart` and
  (at block scope) not after `scopeEnd`, in the order of the unit
  (*Source positions*: by offset in one file, else by `sections`), is in
  the declaration's scope, unless an inner declaration hides it; so after
  `{ extern _Alignas(8) int x; ... }`, a reference to `x` resolves to the
  file-scope declarations again. An implicit declaration of a function has
  neither: no declarator declares it, its binding is at file scope (as in
  GCC: later calls anywhere resolve to it), and its scope begins at the
  call. Typing gives both as it declares each declaration (*The typed
  source tree*); they are none only in a program elaborated from a
  syntax tree without its tokens (`Elab.elaborate` without a
  `DeclSource`; *The typed source tree* lists what each caller gives).
  The object's `loc` is among them, and so is `outputLoc`,
  except for the one position that is not a declaration of the object: a
  thread-local object (or one with a `section`) first declared at block
  scope has the enclosing function definition's position as its
  `outputLoc`. A declaration in code that is checked but not part of the
  program (the operand of `sizeof`, an unselected `_Generic` association,
  the operand of `__builtin_constant_p`) counts when it redeclares an
  object or function declared before it.

GCC's `__auto_type x = e;` declares `x` with the type of `e` after lvalue
conversion and decay (so without qualifiers or atomicity), plus the
declaration's qualifiers; it needs a single plain declarator and an
initialiser (`decl.auto-type`). It leaves no trace in the AST beyond the
object's type. C23's `auto` type inference is not supported.

**Declaration provenance** (#194). Every `DeclLoc` of an object or a
function has a `provenance` (`DeclProvenance`), which the frontend's entry
points (`elaborate`, `elaborateBytes`, `elaborateFile`, `include_c`, and
`lean-cfront --emit=json`) have typing set from the preprocessor's record
of the identifier's token as it declares it (*The typed source tree*); it
is none only in a program elaborated from a syntax tree without its
tokens or without the provenance (`Elab.elaborate` without a
`DeclSource`, or with one whose `provenance?` is none), and in the
outputs of `lean-cfront` that do not show it. It describes the identifier's
*expansion site*: the identifier itself, or for one produced by macro
replacement the outermost invocation that produced it. Its presumed file
and line are those of `loc`. It records:

- `system`, whether the expansion site is in system-header context. This
  is not the token's own system-header flag, which follows the token's
  spelling and is unchanged: with `#define D int d` in a system header,
  `D;` in a program's file declares `d` outside system-header context,
  though its tokens are a system header's. With the built-in preprocessor
  it is the include context of the file being read at the expansion site:
  a file found through a system directory of the search list, a file
  included with quotes from a system header and found in its directory (a
  sibling, which inherits its context), and the rest of a file after
  `#pragma GCC system_header` or after a line marker with flag 3 in it, as
  it was when the identifier's line (or the outermost invocation's name)
  was read, before any lookahead past it; a header found through `-I` is
  not one otherwise. With the external
  preprocessor, which leaves only line markers, it is the flag 3 of the
  marker that governs the identifier, the last one before it, whatever an
  earlier marker said of the same file (so after `# 1 "h.h" 1 3` and then
  `# 10 "h.h"`, a declaration is not in system-header context); GCC writes
  such a marker after `#pragma GCC system_header`. The markers cannot tell an expansion site from a
  spelling, so this route can differ from the built-in one for an
  identifier spelled in a macro of the other kind of file;
- `origin`, how `system` was decided: `include` (the built-in
  preprocessor's include context) or `marker` (line markers);
- `sha256`, the SHA-256 of the bytes of the physical file read at the
  expansion site, as 64 lower-case hexadecimal digits: the bytes the
  preprocessor read there (the buffer given for the main file, even when
  a file of the same name is also read, or the file read through its
  host), whatever `#line` or a line marker in it says the
  presumed file is, and its raw bytes, before trigraphs and line splices
  are removed. It is none when the preprocessing route has no bytes for
  that file: with the external preprocessor, and for the standard input.
  In a pinned environment it is the record's hash of the file
  (`LeanCFrontend.Pinned`, *Embedding C in Lean*), so a consumer can tell
  which declarations came from which pinned header. SHA-256 is a pure Lean
  implementation (`LeanCFrontend.Sha256`).

So with `-I inc` and `inc/u.h` holding the lines `int a;`, `#pragma GCC
system_header` and `int b;`, `a` has `system` false and `b` true, both
with `u.h`'s hash; after
`#line 50 "other.h"` in `main.c`, a declaration is at `other.h:50` with
`main.c`'s hash. A program's JSON encoding and its frozen literal keep the
provenance exactly; `--emit=c` cannot carry it, and its round trip ignores
it (*Idempotence*).

### Functions

Each `FunctionDecl` records the name, the symbol, the composite type, the
linkage, `inline`, `_Noreturn`, `always_inline` and `noinline` (passed on as
hints), the symbol attributes, and the alignment from an `aligned`
attribute (`align`, none without one; `_Alignas` cannot apply to a
function), and the qualifiers of a qualified function type it is
declared with (`typeQuals`, `const FT f;`, merged over its declarations;
*Qualified function types*). As for objects, each C identifier is one entity: `functions`
has one entry per symbol, the entity that defines it (an external or
internal definition, or else an inline definition), or else the first
declared, with the symbol's attributes (`attrs`, and its own as
`ownAttrs` when they differ, *Objects*); the other names of the symbol
are in `sharedFunctions`, each with its own type, `isInline`, `noreturn`,
`attrs` and declarations, and with the entry's `symbol`; each is a
declaration only or an inline definition (`definition` `none` or
`inlineOnly`), and its name is not an entry's (`sharedFunctionOK`). So in `int main(void) __asm__("foo"); _Noreturn
int main(void); int foo(void) { return 0; }` the entry is `foo`, and
`main`, declared `_Noreturn`, is in `sharedFunctions`. The kind of
definition (below) is that of each name's own declarations: in `int
g(void) __asm__("f"); inline int f(void) { return 1; }`, `f` (the entry)
is an inline definition only, and `g` an ordinary declaration, of which
a call is a call of the external definition of `f` (GCC as a black box).
An inline definition of one name and an external definition of another,
of one symbol, keep their bodies: the external definition is the entry,
and the inline definition, in `sharedFunctions`, is one that a call of its
name may use (C11 6.7.4p7). Its position `loc` is its definition's, or else its first
declaration's; `outputLoc`, optional, is where GCC (at `-O0`) outputs a
defined function among the file-scope `asm` and the objects, when that
is not `loc`: an earlier declaration with a `section` attribute; and
`declLocs` all its declarations, the definition and an implicit
declaration (at the call) included, in source order (none for a libatomic
function the frontend declares itself), with `loc` and `outputLoc` among
their positions and those in unselected `_Generic` associations counted as
for objects. Each `DeclLoc` records the scope, the status (`definition`
for the one with the body, or an alias; `declaration` for the others),
the storage-class specifier as for objects, `gnuAligned`, the
alignment of that declaration's `aligned` attribute (`align` is the
largest; `alignas` is always none, 6.7.5p2), and `spelling`, the typedef
names that declaration was written with (*Types*, *Typedef names*): `ret`,
its result type's outermost one; `params`, each parameter's, written
before the adjustment, empty when no parameter has one and for a
declaration without a prototype, except an old-style definition, whose
`params` are its parameter declarations' names in the order of its
identifier list; and `type`, the typedef name of
function type the declarator is, for `F f;` (whose `ret` and `params` are
then those `F`'s type was written with), and `provenance`, as for objects
(*Declaration provenance*), and `scopeStart` and `scopeEnd`, as for objects. The function's type has the
definition's names, or else the first declaration's (*Types*); an implicit declaration, which
writes none, is a `declaration` with no storage-class specifier and
`implicit` true, at block scope, or at file scope for a call in a type at
file scope (`__typeof__(f()) x;`, with `-fpermissive`). An implicit
declaration is made for a callee written as an identifier alone, `h(1)`,
not `(h)(1)`, which is `expr.undeclared`, as in GCC 14 (C90 6.3.2.2). It
declares `h` in the innermost block only, as GCC 14 does: after the block,
`(h)(1)` and `&h` are `expr.undeclared`. A later call of `h` written alone
where no declaration of it is visible, when the latest declaration of `h`
with linkage is an implicit one, declares `h` again in its own block,
with that declaration's type and without a diagnostic or a `DeclLoc` (GCC
14 warns once); after a later declaration of `h` with linkage, it is an
implicit declaration again (#398). An
implicit declaration of a function whose earlier declaration with linkage
is no longer in scope (`extern int h(char *);` in another block, C11
6.2.1p4) is a declaration of that function (6.2.2p4), as in GCC 14
(black-box tests, #398): one of a type incompatible with its type (`double
h(int)`, `int h(char)`) is `decl.conflicting-types`, with `-fpermissive`
too; otherwise its type, `int ()`, is the function's type where it is
visible (6.2.7p4: no earlier declaration of it is), so that the call and
the later ones have no prototype (`h(1, 2)`), and the function's `type`
keeps the block's prototype. Of one of GCC's built-in library functions
(`abs`), to which GCC gives the built-in's type, it is not supported
(`unsupported.implicit-redeclaration`). A call `h(...)` whose callee,
written alone, is undeclared but names an object with linkage whose
declaration is no longer in scope (`extern int (*h)(int);` in another
block) is a call through that object, with its `type`, without a
diagnostic, as GCC 14 compiles it (an object of a type other than a
pointer to a function is `expr.call`); elsewhere `h` is undeclared. After linking, an
entity's positions are those of the unit whose entry was kept. It also records what this translation
unit provides (C11 6.7.4p7):

- `none`: no definition;
- `internal`: a definition with internal linkage (`static`, including
  `static inline`);
- `external`: an external definition. This is the case when the function
  is defined and some file-scope declaration of it uses `extern` or lacks
  `inline`;
- `inlineOnly`: an inline definition only. Every file-scope declaration is
  `inline` without `extern`. No symbol is emitted: a call may use this
  definition, or an external definition from another translation unit.

With `__attribute__((gnu_inline))` on a definition, the GNU rule applies to
it instead: `extern inline` gives an inline definition only, and plain
`inline` gives an external definition. Other declarations don't change
this. As in GCC, every `inline` declaration must agree on `gnu_inline`
with the definition (`decl.gnu-inline-mismatch`), and a function declared
`inline` with external linkage must be defined in the translation unit
(`decl.inline-undefined`, outside system headers).

An `alias` attribute makes the declaration a definition of its symbol: the
target must be defined in the translation unit (`decl.alias-undefined`),
and a function or object with an alias cannot also be defined
(`decl.alias-definition`, or `decl.redefinition` for a function). `weak`
requires external linkage (`decl.weak-internal`).

An old-style definition (`int f(a) long a; { ... }`) gives the function a
type without a prototype. A prototype declared before or after it must
have the same number of parameters, each compatible with the promoted type
of the old-style one (C11 6.7.6.3p15). A definition with empty
parentheses has no parameters. An identifier list in a declaration that is
not a definition is an error (`decl.identifier-list`).

*Old-style definitions of GCC's built-in functions.* GCC 14 (as a black
box, #389) treats an old-style definition (an identifier list, or empty
parentheses before C23) of one of its built-in library functions
(`Elab.builtinTypeTable`, generated by `scripts/probe-builtin-types.sh`,
with the dialects each is known in) specially when it has external
linkage, its result type is the built-in's and it is the function's first
declaration:

- it warns (`decl.builtin-mismatch`) for each parameter, over the common
  prefix with the built-in's prototype, whose promoted type is not the
  built-in's parameter type, and then once if the numbers of parameters
  differ;
- and it forgets the definition's parameters: a later prototype need only
  be compatible with the function's type without a prototype (`int abs()
  { ... } int abs(int);` is accepted), and is then checked against the
  composite of the later declarations. The function keeps the
  definition's type (a call with arguments the definition does not take
  remains undefined, 6.5.2.2p6).

For 24 of them (the `__*_chk` functions, `__clear_cache`, the
`__gcc_nested_func_ptr_*` functions, `isinf`, `isnan` and `signbit`: the
table's last field) GCC does not forget the parameters. Those
whose built-in has no prototype (`isinf`) get the usual check of a later
prototype (6.7.6.3p15); for the others GCC checks a later prototype
against the built-in's prototype instead, and types a use of the function
with it, which is not modelled: a prototype after such a definition, and a
use of the function, are not supported (`unsupported.builtin`).
GCC also checks a later prototype against the built-in's when the
old-style definition follows earlier declarations of the function, all
without a prototype (after the same warnings; `int abs(); int abs() {
... } int abs(int);` is accepted, and rejected with `int abs(void);`), so
a prototype after such a definition, or a use of the function, is not
supported either. A
`static` definition, one with another result type, or one after an
earlier declaration with a prototype keeps its parameters as for any
function.

## Function bodies

A defined function's `FunctionBody` has:

- `params`: each parameter as an object of the body (`var`, with a unique
  name and its declared type after adjustment, C11 6.7.6.3p7–8) and the
  type the caller passes (`incoming`). They differ only for a K&R
  definition (`knr`), where `incoming` is the promoted type
  (6.5.2.2p6: `float` becomes `double`, small integers `int`; an atomic
  type, the atomic version of its base's promotion, as GCC promotes it:
  `_Atomic short` becomes `_Atomic int`, and the caller passes an `int`
  value, while `_Atomic enum E`, whose compatible type does not promote,
  stays as it is, GCC not treating it as `_Atomic unsigned int`); on entry the
  incoming value is converted to the declared type as if by assignment,
  a floating-point operation in the scope of `#pragma STDC FENV_ACCESS ON`
  when the parameter's `fenvAccess` is set (*The floating-point
  environment*). A parameter declared as an array with a length, `T
  a[n]` (and `T a[static n]`, `T a[3][m]`), records the outermost bound,
  which the adjustment drops, as `outerBound` (optional, none for `T a[]`
  and for a parameter not declared as an array; its type is then a
  pointer, possibly atomic): `len` is `fixed n` when `n` is an integer
  constant expression, and otherwise `variable b`, the hidden bound that
  the body's entry sets with `vlaBound b n` (*Variably modified types*),
  so that a value that is not positive is undefined (6.7.6.2p5), or a
  `vlaBound` in a statement expression of the parameter's own size
  expressions (`__typeof__ (*(int (*)[n++])p) a` has the cast's bound).
  The checker requires `b` to be set by the body's entry
  (`Check.bodyEntryBounds`): its leading statements of the kinds an entry
  has (a `vlaBound`, a `(void)` expression statement, a declaration point
  without an initialiser or a `vmDecl`, and an assignment `a = (T)a_in`
  of a parameter to an object so declared, the last two from `--emit=c`
  output), at the top, in `vlaBoundExpr`s or in statement expressions,
  each referring only to parameters, to bounds set before it, to such
  assigned objects, and to the locals it binds itself. The pointee is a type that can be an
  array element (a complete object type or a variable length array type,
  never `void` or a function type). `static`
  says it was declared `T a[static n]`: a call is undefined unless the
  argument points to the first element of an array of at least `n`
  elements (6.7.6.3p7; the interpreter checks it on entry, `ub
  static-array`). Without `static`, the length is only what
  the programmer states the argument provides (GCC warns about calls that
  contradict it). An array length larger than `PTRDIFF_MAX` is rejected
  (`decl.array-too-large`, as by GCC) even when the element is a variable
  length array, so a constant `n` always fits in a `long`. A parameter
  whose outermost array type is another declaration's (`__typeof__ (*p)
  a`, its bound set by `p`'s) has none, and so has the second of two K&R
  parameters declared with one specifier that sets their outermost bound
  (`__typeof__ (int[n]) a, b;`): a bound is one parameter's;
- `locals`: every other automatic object of the function, those made in
  code that is not evaluated included (a compound literal in the operand
  of `sizeof`, `sizeof ((int){n})`, or in a size expression that is not
  evaluated, `sizeof (int (*)[(int){n}])`, `int (*fp)(int
  (*)[(int){n}]);`, #509: never initialised nor used), each with a name
  unique within the function (shadowing is resolved: a second `x` is
  `x.N`, numbered within the function, an opaque key, *What typing
  makes*), its type and alignment, `explicitAlign` (optional), the
  alignment its declaration gives it explicitly, as for objects with
  static storage (*Objects*; none for a parameter), for a GCC explicit
  register variable its register (`asmRegister`, *Explicit register
  variables*), and `notRegisterable` (below);
- for each parameter and local, `notRegisterable`: whether the object
  could not have been declared `register` (C17 6.3.2.1p2, 6.5.3.2p1,
  6.7.5p2), which is what makes reading it uninitialised undefined or not
  (6.3.2.1p2). It is set when the source takes the object's address
  anywhere in its scope, or when its declaration has an alignment
  specifier, `_Alignas(0)` included (which `explicitAlign` does not
  record: it has no effect, 6.7.5p6). The address is taken by `&`, or by
  the decay of an array (a subscript included), whose operand designates
  the object or a part of it: through member selections, `__real__` and
  `__imag__`, parentheses, a generic selection's result and the result of
  a statement expression; a compound literal designates its own object.
  This holds in every operand, evaluated or not, so also where the tree
  keeps no trace of the use: in the operands of `sizeof`, `_Alignof` and
  `typeof`, `__builtin_constant_p`'s operand, a generic selection's
  controlling expression and each of its associations, and integer
  constant expressions that fold to a constant (array bounds, `case`
  labels, enumerators, `_Alignas`, the bounds of block-scope static
  objects); for a parameter, also in a later parameter's declarator
  (`int f(int n, char (*p)[sizeof &n])`). An `asm` operand whose
  constraint allows memory only (`"m"`, `"=m"`, `"+m"`) takes the address
  of the object it designates (as `&` does) and sets it too, in an `asm`
  evaluated or not: one in a statement expression that is not evaluated
  (`sizeof ({ __asm__ ("" : "=m" (x)); 0; })`) leaves no trace in the
  tree, but does in the flag (#312). A constraint that allows a register
  as well (`"rm"`, `"=rm"`, `"+rm"`) does not set it by itself, even when
  the operand is in memory because it is too big for a register (GCC
  accepts such an operand of a `register` object), but evaluating the
  operand still can: `"rm" (a)` of a local array `a` is its decay, which
  sets it (GCC rejects that operand of a `register` array; this
  elaborator accepts it, #319). An object declared `register` never has
  it: `&` of (a part of) one is rejected (`expr.register-address`, in
  unevaluated operands too, as GCC rejects it), and so is a memory-only
  `asm` operand that designates one through member selections, the
  real and imaginary parts and statement-expression results (but not
  through a subscript: `"=m" (a[0])` of a `register` array `a` is
  accepted, which GCC rejects, #319), as is an alignment specifier on its
  declaration (`decl.alignas-register`), and the decay of a `register`
  array, which is undefined (6.3.2.1p3) and which GCC accepts outside
  `asm` operands, does not set it. The elaborator sets it while typing, before anything is folded;
  `--emit=c` does not print it (*Idempotence*);
- `body`: a `block` statement. Reaching the closing brace of `main`
  returns 0 (5.1.2.2.3); this is an explicit `return 0` at the end.

### Statements

`Stmt` keeps every C statement form:

- `expr e` (`e` an rvalue: an lvalue there has its lvalue conversion,
  6.3.2.1p2, as the left operand of `comma` has), `null`;
- `block locals body`: `locals` are the automatic objects whose lifetime
  the block bounds (6.2.4p6). They begin on entry to the block and end on
  every exit: falling off its end, `break`, `continue`, `return` and
  `goto` out of it. Selection and iteration statements and their bodies
  are blocks too (6.8.4p3, 6.8.5p5); they appear as `block` nodes only
  when they bound some object, such as a compound literal or a `for`
  declaration;
- `init name steps`: the declaration point of the automatic object
  `name` (6.8p3). Every declaration of an automatic object that is not a
  variable length array becomes the object in its block's `locals` plus
  this statement, after the declaration's `vlaBound` and `vmDecl`
  statements, if any. The object is one of the `locals` of the innermost
  enclosing block or statement expression (never a parameter; the
  checker checks it, `Env.blockLocals`). With an initialiser, `steps` initialise the object
  each time the statement is reached; an initialiser always has at least
  one step (a wholly zero one is `zero []`). Without one, `steps` is
  empty, and each time the statement is reached the object's value
  becomes indeterminate (6.7.9p10), as on entry to its block. A backward
  `goto` that reaches the declaration again therefore makes the value
  indeterminate, and reading it then is undefined. A `goto` or `switch`
  that jumps past the statement into the object's scope skips it, and the
  object keeps its value, which is indeterminate unless the object was
  stored to since its block was entered. For one with an initialiser the
  frontend warns (`stmt.jump-past-init`). A variable length array has its
  `vlaAlloc` instead (*Variably modified types*), and a block-scope
  `static` object (a lifted global) has no statement: its declaration is
  never reached at run time;
- `ite c t e` (a missing `else` is `null`), `while c body`,
  `doWhile body c`, `for cond step body init` (below);
- `switch e body`, where `e` is the promoted controlling expression, with
  `case lo hi s` (`lo = hi` except for GNU ranges; the values are
  converted to the promoted type) and `default s` anywhere inside `body`
  outside nested `switch`es;
- `label name s`, `goto name`, `break`, `continue`, `ret e`, with `e`
  converted to the return type. In a function returning `void`, `return
  e;` with an expression `e` of type `void` (`return g();`, a GNU
  extension that GCC accepts, a pedantic error; #231) is `block []
  [expr e, ret none]` (with `ret none` in its `vlaExit`, if any), in the
  GNU dialects, in system headers and under `__extension__`; in the ISO
  dialects, and for an `e` of any other type in every dialect, it is
  `stmt.return-value`, as GCC 14's `-Wreturn-mismatch` and
  `-pedantic-errors` make them;
- `computedGoto e`: GNU's computed `goto *e;`, with `e` converted to
  `void *` (*Labels as values*, below);
- `asm info outputs inputs`: a GNU `asm` statement (below);
- `pragma directive`: a `#pragma` in the body, at its place (*Pragmas*); it
  does nothing.

Conditions are scalar rvalues, compared with 0.

A `for` statement is a block (6.8.5p5) whose first clause (6.8.5.3) is
evaluated, or declares, before the loop. The `for` node holds the loop
(`for (; cond; step) body`); its first clause, when it has one, is in the
loop's own block, and `init` (`ForInit`) says what it is:

- `none`: there is none, `for (; cond; step)`. The `for` is a statement
  like any other (in a `block` only when the loop bounds objects, such as
  compound literals in `cond`);
- `expr`: an expression. The `for` is the last statement of a `block`
  whose other statement is the expression's, `expr e`, just before it;
- `decl objects`: a declaration, of the automatic objects `objects` (their
  unique names, in order: each is a local of the block, or a variable
  length array its `vlaAlloc` allocates). The `for` is the last statement
  of a `block`, or the last before its final `vlaFree`, and the
  statements before it are the declaration's: initialisations,
  allocations and variably modified declarations of the declared objects,
  bounds of variably modified types (and pragmas among the members of a
  structure it defines). It declares at least one object (C11 6.8.5p3; a
  declaration of only a tag is rejected, `stmt.for-decl`). The block's `locals` are the declared objects and
  the compound literals of the clause, the condition and the step.

So `for (int i = 0, j; i < n; i++) s` is `block [i, j] [init i ..., for
(i < n) (i++) s (decl [i, j])]`, and `for (i = 0; i < n; i++) s` is `block
[] [expr (i = 0), for (i < n) (i++) s expr]`. `init` does not change what
the statement does: a backend can ignore it, and run the block as any
other. The checker checks the placement (a `for` with a first clause
nowhere else, not even as the body of a statement expression), the single
expression statement of `expr`, and that the `decl` objects are distinct
objects of the block.

(Design note, AST version 1, decision 22: the clause is recorded by a
field of `for` that the other statements' shape does not depend on, rather
than by moving the clause into the `for` node or by a new statement, so
that every statement keeps its meaning, the scopes and lifetimes of the
declared objects stay their block's, and the rules for jumps into the
scope of variably modified declarations, which read the block's
statements in order, see the clause's statements as before. In JSON the
field is an optional member.)

### Labels as values

GNU C's labels as values (the GCC manual, "Labels as Values"), in the GNU
dialects, in system headers and under `__extension__` (otherwise
`parse.gnu-extension`, as for the other GNU syntax):

- `labelAddr function label`: `&&label`, an rvalue of type `void *`
  (unqualified), the address of the label `label` of the function whose
  symbol is `function` (`FunctionDecl.symbol`, which linking renames as
  every reference to the function). The label is one of the enclosing
  function's (`stmt.undefined-label` otherwise, and
  `expr.label-outside-function` outside every function), not one in a
  statement expression (`unsupported.label-address`: a jump from outside
  could not enter it). It may be used in an expression, and in the
  initialiser of a block-scope `static` object of the function (Lua's
  `static const void *const disptab[] = { &&L_OP_MOVE, ... };`), there as
  an address constant of its own (*Static and thread storage*): a
  pointer, an integer of pointer width (`(long)&&L`) or `_Bool` (always
  1: a label's address is never null), and a condition (always true);
  other operations on it in a static initialiser, which GCC folds (an
  offset, `&&a - &&b`), are `unsupported.label-address`.
  Such an object records the C name of the function definition that
  declares it, `GlobalVar.labelOwner : Option String` (JSON
  `"labelOwner":S`, omitted when none; set exactly when the initialiser
  takes a label's address), and every label address of the initialiser is
  one of that definition's labels. The interpreter gives two labels on
  one statement (`A: B:`) the same address; GNU C does not guarantee
  this, and GCC's choice varies with version and flags.
- `computedGoto e`: `goto *e;`. `e` is any pointer (GCC accepts every
  pointer type, including pointers to functions and qualified ones),
  converted to `void *` (`pointerToPointer` unless it has that type); an
  integer null pointer constant (`goto *0`, which GCC accepts) converts to
  a null pointer; an operand of another type is `stmt.computed-goto-type`
  (GCC's "computed goto must be pointer type"). The
  jump goes to the label whose address `e` is; the program must have
  taken it (`&&L`) in the same function, in any activation of it (the jump
  continues in the current one), or in a static initialiser of the
  function (`docs/INTERP.md`, *Labels as values*). Since it may go to any label whose address is taken, a
  computed `goto` in a function with any variably modified declaration
  (an object, typedef, type name, parameter, or declaration without
  declarators that sets bounds, `__typeof__ (int[n]);`) is refused
  (`unsupported.computed-goto`, recoverable: the rest of the unit is
  still checked), rather than checked against the scopes as a `goto` is
  (6.8.6.1p1): the checker requires that neither the computed `goto` nor
  any label of the body is in the scope of a variably modified
  declaration (`WellTyped.ComputedGotoOK`).
- `--emit=c` prints `&&label` and `goto *e;`. A lifted block-scope static
  whose initialiser takes the address of a label, and the lifted statics
  whose initialisers refer to one, are printed at the start of the body
  of the label's function (its `labelOwner`), as with file-scope `asm`
  (*Declarations*): `&&label` means the label only inside its function.
  Linking keeps a weak definition that another unit's overrides, under its
  unit's name, when a static of its unit takes one of its labels, and
  renames the unit's label addresses of it to match (as for an alias).

The checker's rules: `ExprWT.labelAddr` (`LabelAddrOK`: type `void *`,
an rvalue; in a function body, the function is the body's own and the
label one of its labels outside statement expressions; in a static
initialiser, which must be that of a block-scope static, `linkage
none`, the label is one of the function definition named by its
`labelOwner` (an inline definition among `sharedFunctions` included:
`GlobalWT.scalarAddrs`, `staticLabelsOK`) and
`StmtWT.computedGoto` (`ComputedGotoOK`: an rvalue of type `void *`, in
a function body, outside the scope of every variably modified
declaration, with no label of the body in such a scope).

### Variably modified types

A variable length array type (C11 6.7.6.2p4) is `array q (variable b)`:
the length is not stored in the type but in `b`, a hidden automatic object
of type `size_t` (a `locals` entry of the function, bound by the block of
the declaration, named `__vla_bound.N`). Types derived from one (pointers
to it, arrays of it, functions returning such pointers) are variably
modified (6.7.6p3). The frontend lowers everything C evaluates for them
into statements and expressions; the AST has no type-dependent evaluation
left:

- `vlaBound b size`: evaluates `size` (the declarator's size expression, a
  promoted integer rvalue) once, where the declarator is reached
  (6.7.6.2p5, 6.8p3), and stores it in `b`. A value that is not positive
  is undefined behaviour (6.7.6.2p5), and so is one whose product with the
  element size exceeds the target's limits. Every variably modified
  declaration has its bounds set by such statements just before it: an
  object, a typedef (whose size is fixed when its declaration is reached,
  not when the typedef name is used), and a parameter (on entry to the
  body: the leading statements of the body block). A type name inside an
  expression has its bounds set by `vlaBoundExpr` nodes instead (below).
  The order of the bounds of one declarator is GCC's: innermost dimension
  first.
- `vlaBoundExpr b size rest`: the bound `b` of a variable length array in
  a type name inside an expression (that of a `sizeof`, a cast, a compound
  literal or a `va_arg`; GCC evaluates it with the expression, before the
  operand, which C leaves unspecified, 6.7.6.2p5). It evaluates `size` and
  stores it in `b` as `vlaBound` does (with the same undefined behaviour
  for a value that is not positive), then evaluates `rest`, the expression
  that uses the type, whose value, type and category (an rvalue) are the
  node's: `sizeof (int[e])` is `vlaBoundExpr b e (vlaSizeof (int[b])
  size)`, `(int (*)[e])p` is `vlaBoundExpr b e (conv … p)`, and a compound
  literal `*(vlaBoundExpr b e &lit)`. The bounds of one type name are
  nested, the first set outermost. The evaluation of `size` and the store
  are sequenced before `rest`, as the left operand of a `comma` is (as at
  the end of a full declarator, C11 6.7.6p3); with respect to the rest of
  the enclosing expression, the node is an ordinary subexpression (6.5p2,
  p3), not a statement expression: in `sizeof (int[i++]) + i` the
  increment and the read of `i` are unsequenced, and in `sizeof
  (int[f() + g()]) + h()` the call of `h` may come between those of `f` and
  `g`. A `typeof` operand of variably modified type in such a type name,
  which is evaluated (below), is `(({ (void) y; })), rest`.
- `vlaAlloc x size align`: allocates the variable length array object `x`
  (a `locals` entry not bound by any block) of `size` bytes and alignment
  `align`, where its declaration is reached (6.2.4p7). `size` is the
  canonical size expression of `x`'s type (below); `align` is a multiple
  of the element type's alignment.
- `vmDecl x`: the declaration of the automatic object `x` of variably
  modified type other than a variable length array (a pointer to one, say)
  is reached. It does nothing at run time; its scope begins here, after
  the bounds it sets, if any: `typedef int A[n]; A *p;` sets none.
- `vlaFree names`: the last statement of a block or statement expression
  body that allocated variable length arrays: their lifetimes end, the
  innermost first. A statement expression whose value is computed in that
  scope stores it in a temporary first (unless it reads an object that
  outlives the arrays).
- `vlaExit names j`: the jump `j` (`goto`, `break`, `continue`, `return`)
  leaves the scope of the arrays `names` and frees them, after evaluating
  a returned value.
- The size of a variable length array type is the canonical expression
  `len * elemSize` (an `arith mul` at `size_t`), where `len` is the lvalue
  conversion of `b` (or the constant length, for an array of a variable
  length array) and `elemSize` is the element's size computed the same
  way, or a constant. `sizeof` of such a type or object is a `vlaSizeof
  operand size` node, whose `size` is that expression (6.5.3.4p2),
  evaluated at run time, and `operand` the type (*Operators*); the operand of `sizeof expr` is
  evaluated (as `(void)` in a comma before the size) unless it is a named
  object, or `*(0 ? x : 0)`, `(*(0 ? x : 0))[0]`, `(*(*(0 ? x : 0)))` and so on, a null
  pointer constant a conditional with a constant condition selects, whose
  evaluation reads nothing (the `--emit=c` output's form of a dimension
  behind a pointer, *The C output*). `*p` for a named pointer `p` is
  evaluated, and so reads `p` (6.5.3.4p2; decision 55, #219): in `int
  (*p)[n] = malloc(sizeof *p)`, `p` is read before its initialisation,
  which is undefined behaviour (an indeterminate read, *docs/INTERP.md*).
  An operand
  of `typeof` of variably modified type is evaluated (as a `(void)`
  statement), with the declaration's bounds (C23 6.7.2.5p2), unless it is
  a named object or such a designator through null pointers only,
  `*(0 ? x : 0)` (`VLA.nullDesignator`; the `--emit=c` output's form of a
  bound shared with an earlier parameter). `_Alignof` and `_Alignas` of a type
  name are constant and evaluate nothing; at file scope, such a type name,
  or one in a `sizeof` of a type of constant size (`sizeof (int (*)[n])`),
  may be variably modified (6.7.6.2p2 constrains identifiers only).
- `vmPtrAdd ptr idx elemSize subtract` and `vmPtrDiff lhs rhs elemSize`
  are pointer arithmetic on pointers to a variable length array, scaled by
  the canonical size expression of the pointee (6.5.6p8, p9). `p += n` and
  `p -= n` on such a pointer lvalue `p` are `vmPtrCompoundAssign p n
  elemSize subtract`, and `++` and `--` `vmPtrIncDec pre inc p elemSize`:
  as `ptrCompoundAssign` and `ptrIncDec`, one read-modify-write of `p`
  (evaluated once), a single evaluation with respect to an indeterminately
  sequenced call (6.5.2.4p2, 6.5.16.2p3), scaled by `elemSize`, the
  canonical size expression of the pointee, which is unsequenced with the
  operands. On an atomic pointer they are an
  `atomicRMW` with `ptrAdd 1 subtract` (pointer arithmetic) of the byte
  offset `n * elemSize` computed at run time and converted to
  `ptrdiff_t`; `__atomic_fetch_add` and friends on a pointer to a
  variable length array, which GCC does not scale, are `ptrAdd 1
  subtract address` of their operand. (`--emit=c` prints the former as
  the operator on `n`, which elaborates to it again.)
- A block-scope `static` object of variably modified type (a pointer to a
  variable length array, a pointer to a function returning one, an array
  of such pointers, or an atomic one of these) is a global of linkage none
  whose type has every bound replaced (through `_Atomic` too, which keeps
  its layout): each variable length array by an incomplete one (`int (*)[]`,
  compatible with it) when every one is the pointee of a pointer and of
  constant-size elements, and otherwise every bound by `unspecified`
  (`int (*)[*][*]`, a type with `[*]` that only such a global has). In the
  function, the name refers to it as declared, `*(int (**)[n])&g`. Its
  bounds are those of its declaration: set by the declaration's own
  `vlaBound`s, or by the typedef's, for `typedef int Row[n]; static Row
  *p;`. In the initialiser of any object with static storage, which is
  constant, a cast to a variably modified type evaluates no bounds (GCC
  does not, even when they have side effects), so its type name is
  allowed at file scope too (`void *p = (int (*)[n])a;`, where a variably
  modified type is otherwise `decl.vla-file-scope`): it is a cast to the type
  with its variable length arrays incomplete (`(int (*)[n])a` is
  `(int (*)[])a`), or, when the type has no such form, to the type with
  every bound `unspecified` (`(int (*)[2][n])a` is `(int (*)[2][*])a`).
  `--emit=c` prints a conversion to such a `[*]` type in a static
  initialiser, from a pointer or an integer, as a cast to `void *`
  (`(void *)16`), which converts to it implicitly. The declaration is reached at its `vmStatic g T` statement
  (below); its initialiser is a constant (the object is initialised before
  the program starts, 6.2.4p3), and refers to other objects without their
  views. A `va_arg` or compound literal of a pointer to a variable length
  array sets its bounds as a cast does.
- `vmStatic g T`: the declaration of the lifted block-scope `static`
  object `g` (a global of linkage none) of variably modified type `T` (not
  a variable length array) is reached. `T` is the type as declared, with
  bounds set before it, and is compatible with `g`'s type. It does nothing
  at run time; the scope of the declaration begins here, as for `vmDecl`,
  so no jump enters it. Every global of variably modified type has
  exactly one `vmStatic` statement in the program's bodies
  (`WellTyped.vmStatics`).
- A statement expression whose result's type has bounds set inside it
  (`({ int n = 2; (int (*)[n])a; })`) keeps those bounds in the
  enclosing block, where the result is used.

The scope of a variably modified declaration begins at its `vlaBound`,
`vlaAlloc`, `vmDecl` or `vmStatic` statement, a direct statement of a block's or
statement expression's body (never under a label or nested in another
statement), and ends at the end of that body. A type's bounds are in
scope wherever it is used, and those of an allocated array set. `WellTyped` follows
the declarations in scope at each point, innermost first (`Env.vmLive`):
no `goto` or `switch` label jumps into the scope of one (6.8.6.1p1,
6.8.4.2p2), each jump out of the scope of variable length arrays is
wrapped in the `vlaExit` that frees exactly them, and each body that
allocates them ends with its `vlaFree`.

A typedef of variably modified type that sets no bound of its own
(`typedef Row Alias;`, `typedef Row *P;`, for a variable length array
typedef `Row`) has no statement: it evaluates nothing, and the AST has no
typedefs. The elaborator still rejects a jump into its scope
(`stmt.jump-into-vm-scope`, 6.8.6.1p1 and 6.8.4.2p2 apply to every
identifier of variably modified type), so no program has one.

A declaration without declarators (which declares nothing) evaluates
the size expressions its specifiers write, as in GCC 14 (`__typeof__
(int[n++]);` increments `n`; #447): as an expression statement whose
`vmTypeName` sets them, as a type name's are, since no identifier has the
type (a jump past it is allowed, as in GCC).

#### Size expressions the AST does not keep

A type name in an operand that is not evaluated can still have size
expressions: `sizeof (int (*)[++n])`, `sizeof ((int (*)[++n])0 == 0)`,
`_Alignof (int (*)[n])`. Where a size expression is part of the operand
of a `sizeof` whose result it does not change, whether it is evaluated is
unspecified (C17 6.7.6.2p5); GCC (11 and 14, as a black box, at `-O0`
and `-O2`) does not evaluate it, and neither does the AST, which drops the
operand of a `sizeofType` node, size expression and all. So that a
consumer of a decoded or serialised AST can tell that it did, the node has
`erasedVM` set when the operand as written had, anywhere in it, a size
expression of a variable length array declarator, or a `typeof` operand of
variably modified type (which is evaluated where its declaration is, C23
6.7.2.5p2, above): in the operand's own type name, or in a cast, compound
literal, `va_arg`, statement expression or nested `sizeof` in the operand,
in a prototype in it, or in a `typeof`, generic selection,
`__builtin_types_compatible_p`, `__builtin_constant_p` or
`__builtin_offsetof` in it. The scalar result `sizeof ((int (*)[++n])0 ==
0)` and the pointer result `sizeof (int (*)[++n])` are both marked, as is
the outer `sizeof` of `sizeof (sizeof (int (*)[++n]))`. The marker records
only what the source had: `[*]`, a typedef name, a named object and a
`typeof` of one have no size expression, and `int (*)[n]` has one whether
or not it has side effects. Two forms that evaluate nothing new are not
size expressions either: a bound written as a saved bound object of the
`--emit=c` output (`int (*)[__vla_bound_3]`, which reads a bound already
set, as `variableBound` recognises it), and a `typeof` operand that is
such a designator through null pointers only (`typeof (*(0 ? p : 0))`,
`VLA.nullDesignator`, the output's form of a bound shared with an earlier
parameter, above), which is not evaluated even where its declaration is. It changes neither the node's value nor its
meaning, and `WellTyped` accepts the node with it or without it.
`alignofType` is marked the same way (`_Alignof (int (*)[++n])`,
`__alignof__ ((int (*)[++n])0 == 0)`), although the operand of `_Alignof`
is never evaluated (6.5.3.4p3), so nothing there is unspecified.
The typed source tree keeps the size expressions of the operand's own
type name as written (`unevaluatedBounds`, *The typed source tree*;
those in an expression in the operand are in its `sizeofExpr`'s operand,
and those of a prototype's parameters in `writtenParts`, #508).
`vlaSizeof` has no marker: the bounds of its own type name are evaluated
(`vlaBoundExpr`), and so is its operand expression, except one that
would read nothing (a named object or a designator through null pointers,
above). Such an operand can have a size expression only in the arm of a
conditional that its constant condition does not select (`sizeof *(0 ?
(int (*)[n++])0 : 0)`), which is dropped unmarked. The arm is not
evaluated (6.5.15p4), but its type is the conditional's, and GCC
evaluates the size expression for the `sizeof` (`sizeof *(0 ? (int
(*)[++n])0 : 0)` is `4 * (n + 1)` in GCC 14, as a black box at `-O0` and
`-O2`, and increments `n`; also through a `typeof` of such an operand,
whose declaration GCC gives that size), where nothing in the AST would set
the bound. So the operand of a `sizeof` of variable length array type whose
size reads a bound (not the bound of an array that a pointer in it points
to: `sizeof *(0 ? (int (* (*)[])[++n])0 : &a)` is kept), and of a
`typeof`, whose type has a bound that a size expression sets in an
arm that a constant condition (an integer constant the elaborator folds:
`0`, `1 - 1`) does not select, anywhere in the operand, is refused
(`unsupported.vla-dead-arm`, `Elab.refuseUnsetBound`; #400), whether or
not the operand is evaluated (`sizeof *(0 ? (int (*)[++n])0 : 0 + 0)`
evaluates the conditional). A condition that is not constant (`sizeof *(k
? (int (*)[++n])0 : 0)` with `k` 0) leaves the bound unset at run time, an
indeterminate read that the interpreter reports, where GCC reads an unset
size (24 at `-O0` and 16 at `-O2`, as a black box); so do a pointer
arithmetic and a subscript of such a conditional (`(0 ? (int
(*)[++n])a : 0) + 1`), whose element size GCC 14 also reads unset. The
size of a pointer to such an array (`sizeof (0 ? (int (*)[++n])0 : 0)`)
and a conditional whose value is discarded need no bound, and are kept.

Everywhere else that a size expression is dropped, no node is left to mark,
and C specifies that it is not evaluated at run time, so no implementation
evaluates it there:

- in an integer constant expression the AST folds (an array size, the
  fixed dimension of a variable length array type, `int [n][sizeof (int
  (*)[m++])]`, included; a `case` label; an enumerator; a bit-field width;
  `_Static_assert`; an `offsetof` index) and in a static initialiser,
  which are computed during translation (6.6) and whose `sizeof` operands
  are not evaluated (6.5.3.4p2); a cast there evaluates no bounds either
  (above);
- the operand of `__alignof__` of an object declared with another alignment,
  an `intConst` (*Operators*), and `_Alignas (T)`, which is `_Alignas
  (_Alignof (T))` (6.7.5p3): `_Alignof` evaluates nothing;
- an operand of `typeof` that is not variably modified (C23 6.7.2.5p2);
- a generic selection's controlling expression and its associations that
  are not selected (6.5.1.1p3); an association's type name cannot be
  variably modified (6.5.1.1p2, `expr.generic-type`);
- `__builtin_types_compatible_p`, whose operands are type names, and the
  operand of `__builtin_constant_p`, neither of which GCC evaluates;
- a size expression of a parameter's declarator in a function declarator
  that is not part of a definition (function prototype scope), which is
  treated as `*` (6.7.6.2p5); a bound outside the parameter list
  (`typedef int (*F (void))[n++];`) is evaluated as any other.

The hint of `__builtin_expect` (its second argument), when it has no side
effects or GCC does not evaluate it (*Builtins*), is dropped whole
(`BuiltinLowering`), with any `sizeof` in it, which leaves no node, so no
marker either; a hint with side effects that GCC evaluates is kept and
evaluated (`sequencedArg`).

Each of these inside the operand of a `sizeofType` or `alignofType` node
still marks that node. A compound literal of variably modified type sets
its bounds as a cast does, and one of another type whose type name leaves
a bound to set is not supported (`unsupported.vla`; one whose size
expressions are inside a constant, `(int [sizeof (int (*)[n++])]){0}`, is
an integer constant expression above); the type of `__builtin_offsetof`
is a structure or union, which has no variably modified member
(`decl.vm-member`).

The JSON encoding writes `"erasedVM": true` only when it is set, and every
document the elaborator's program is encoded to declares the capability
`"sizeof-erased-vm"` (*JSON encoding*, *Versioning*): a document without
it, from an earlier commit, may have dropped a size expression without
marking the node, and a program decoded from one is encoded again without
it. `--emit=c` does not
carry the marker (*Idempotence*).

A function type has no bounds: the variably modified parameter types of a
prototype or definition are recorded in the `FunctionDecl.type` with every
bound replaced by `unspecified` (`[*]`, 6.7.6.2p4 and 6.7.6.3p12), and the
body's parameter has the adjusted type with the real bounds, set on entry.
An outermost dimension that the adjustment drops (`int a[n]`) is still
evaluated on entry, and must be positive (6.7.6.2p5; a definition's
parameters have block scope, 6.2.1p4, so the rule that treats it as `*`
in a prototype does not apply): its `vlaBound` sets a hidden bound, which
the parameter keeps as its `outerBound` (*Function bodies*), whether or
not the size has side effects.
Types with `unspecified` lengths are compatible with any length
(6.7.6.2p6); so are variable lengths, and the program is undefined if the
lengths differ when evaluated.

Old-style (K&R) definitions may have variably modified parameters
(their types are adjusted as in a prototype; the bounds are set on entry,
in declaration order). A parameter declarator's size expression may itself
contain a variably modified type name (`int (*a)[sizeof (int[n])]`): its
bounds are hidden locals of the body, set on entry before the parameter's.
A later parameter's type may share an earlier parameter's bounds
(`__typeof__ (*p) *q`).

`va_arg` of a variable length array type is an error (`expr.va-arg-type`):
the type is not the promoted type of any argument, so the call is
undefined (C11 7.16.1.1p2), and GCC 11, 13 and 15 fail on it with an
internal compiler error. `va_arg` of any other array type is not supported
(`unsupported.va-arg-array`). Variable length array compound
literals and initialisers are constraint violations
(`expr.compound-literal-vla`, `init.vla`), as are variably modified
members (`decl.vm-member`) and objects with linkage (`decl.vm-linkage`).
### Inline assembly

A GNU `asm` statement (GCC manual, *Basic Asm* and *Extended Asm*) is
`Stmt.asm info outputs inputs`. `info : AsmInfo` describes the statement
apart from its operand expressions:

- `template`: the assembler text. In an extended `asm` it contains GCC's
  operand references: `%` and an operand number, or `%[name]`, optionally
  with operand modifier letters between (`%w0`, `%k[x]`, `%c1`), and the
  escapes `%%`, `%=`, `%{`, `%|` and `%}`. The backend substitutes them as
  GCC does. Any other `%` sequence is rejected: `%` at the end or before
  whitespace, modifier letters without an operand, and an unterminated
  `%[name` (`asm.template`). `%` followed by other punctuation is one of
  the target's punctuation operands (`AsmTarget.punctuation`), which the
  backend prints as GCC does: on x86-64 `%*` (`*`, the indirect branch
  prefix in AT&T syntax), `%+`, `%;`, `%^` and `%!` (nothing, in GCC 11,
  13 and 15, with or without `-fcf-protection`) and `%~` (`f`, or `i`
  with AVX2); AArch64 has none. x86-64's `%&` (the local-dynamic TLS base,
  which GCC accepts only with local-dynamic TLS references) is
  `unsupported.asm-template`, and any other punctuation `asm.template`
  (GCC: "invalid %-code"). A basic `asm`'s template is passed through as
  written, `%` included. When the template's bytes are not UTF-8,
  `template` is their decoding with every invalid sequence replaced by
  U+FFFD (`String.fromUTF8Lossy`, which keeps every ASCII byte, so the
  references are the same), and the bytes themselves are in `bytes`;
- `bytes`: the template's bytes, exactly as GCC passes them to the
  assembler, when they are not UTF-8 (byte escapes such as `"\377"`), and
  `none` otherwise. A backend emits these bytes, with the operand
  references substituted, when they are present;
- `basic`: a basic `asm` (written without a colon); it has no operands or
  clobbers;
- `volatile`: written `volatile`, or implicitly volatile, as a basic `asm`
  or one without outputs (GCC manual, *Volatile*). A volatile `asm` must be
  kept, and kept in order with the other volatile operations; one that is
  not volatile may be removed when its outputs are unused, or moved;
- `outputs` (`AsmOutput`: `name`, `mode`, `constraint`, `written`) and
  `inputs` (`AsmInput`: `name`, `constraint`, `written`): one entry per
  operand, in order. `written` is the constraint as written when it is not
  `constraint`'s rendering (`renderOutput`, `renderInput`): when the
  elaborator resolved x86-64's `N` (`"Nd"(port)`, below) or dropped an
  immediate from an output (`"=ri"` is `"=r"`); none otherwise (#114).
  Operands are numbered outputs first, then inputs, then one implicit
  input for each `+` output, in order (the value it reads; GCC manual,
  *Extended Asm*); `name` is the `[name]` an operand may have;
- `clobbers`: `memory`, `cc`, and register names of the target, as written
  without a leading `%`;
- `loc`: the position of the `asm` keyword;
- `percentClobbers`: the indices into `clobbers`, increasing, of the
  clobbers written with the leading `%` that GCC accepts (`"%rax"`): with
  it, each clobber's spelling is `"%" ++ clobbers[i]` for a listed `i`,
  and `clobbers[i]` for the others. Empty when none had one.

`outputs[i]` is the lvalue of output `info.outputs[i]`, not `const` (in
any part) and not atomic: a modifiable lvalue when the constraint allows a
register, and any object when it allows only memory (GNU `m` names the
storage: an array, or an object of incomplete type, is allowed). A
write-only output whose constraint allows memory and that is an aggregate
(a structure, union or array) of a known size other than 1, 2, 4, 8 and 16
bytes is in memory even when the constraint allows a register too
(`"=rm"` of a 24-byte structure): GCC has no register for it, and uses
memory at every optimisation level. `mode` is
`write` for `=` (the asm writes it) and `readWrite` for `+` (it reads it,
then writes it). `inputs[i]` is the operand of input `info.inputs[i]`: the
object itself, an lvalue (a *memory operand*), when its constraint allows
memory and no register, or when it allows both and the operand is an
lvalue too big for a register that is not an array (a structure with
`"rm"`); otherwise an rvalue, converted to nothing beyond the usual lvalue
conversion and decay (so it has the type of the C expression; an array
with `"rm"` is its address, as with GCC); and an `intConst` node when the
constraint allows only immediates, or allows immediates and the clobbers
take all its registers, and the operand is an integer constant
expression. On x86-64 (`AsmTarget.symbolicImm`) an immediate-only (`i`)
input may instead be a *symbolic immediate*: a pointer constant, which is
an address constant (`&g`, `ga + 2`, `&s.m`, a function, `"str" + 1`) or an
integer-valued pointer (`(void *)16`), with every conditional's condition
folded as in a static initialiser, and its integer operands and named
constants folded, so that it reads no object (the checker accepts no load
in one: a `const volatile` pointer is not an immediate), or such a pointer
converted to an integer of pointer size (`(long)&g`). A condition on the
address of a weak symbol the unit does not define is not constant: the
address may be null (`asm.immediate`; GCC: "impossible constraint"). GCC prints its symbol and offset
(`g+4`, `.LC0+1` for a string literal) with `%c`, `%P` and `%p`, and with
a `$` for a plain reference. Which symbolic immediates are encodable
depends on code-generation options, which belong to the core: GCC rejects
a preemptible symbol under `-fpic` and an undefined function under
`-fpie` ("impossible constraint"), and a core using those options must
reject them likewise; the frontend accepts what GCC accepts without them. The operands are evaluated, unsequenced
with respect to each other, before the assembly, and the outputs are
stored after it (*Sequencing*).

`asm goto` is rejected (`unsupported.asm-goto`), as are `asm` operands of
atomic type (`unsupported.asm-atomic`). `asm inline` is accepted, and its
size hint is not recorded. An `asm` label on a block-scope object declared
`register` makes it an explicit register variable (below); on any other
block-scope object without linkage (an automatic object, for which GCC
ignores the label with a warning, or a `static` one, for which it sets the
symbol) and on a K&R parameter declaration (which GCC ignores) it is
rejected (`unsupported.asm-label`); `asm` labels on file-scope and
`extern` declarations set the symbol (*Objects*). A file-scope `register`
object with an `asm` label (a GCC global register variable) is
`unsupported.global-register`.

**Explicit register variables** (GCC manual, *Local Register Variables*).
`register long r10 __asm__("r10") = x;` declares an ordinary automatic
object, whose `LocalVar.asmRegister` is the register, by its canonical name
(`AsmTarget.regVarName`; the names a clobber may list, a leading `%`
dropped: `"eax"` and `"al"` are `rax`, `"w0"` is `x0`, `"d0"` is `v0`). The
object is declared `register`, so its address is never taken
(`expr.register-address`; the checker's `ExprWT.addrOf` requires it), it
is never `notRegisterable` (which the checker requires too), and
it is never a memory operand. Its one extra
meaning is for an extended `asm` of which it is itself an operand (an
output that is the variable, or an input that is its value, its lvalue
conversion; `AsmPinOperand`): there the operand is in that register. The
interpreter treats it as any other automatic object (and still reports
`unsupported asm` when it reaches an `asm`). GCC keeps the variable in its
register, and its manual says the register's contents are guaranteed only
at such an `asm`: code between the assignment and the `asm` that uses the
register (a call, for a register the call may clobber, or a libcall for an
operation on other variables) may change it, and GCC at `-O0` reads the
register for every use, so even a plain read after a call may see another
value. A program that relies on the value across such code has no
behaviour GCC guarantees; one that does not (the assignments, then the
`asm`, as musl's system call wrappers do) behaves as the ordinary object
does. A backend that keeps the object in memory, or in any register, and
loads it into the named register for the `asm` (and stores an output back)
therefore implements the guarantee.

The register is one of the target's register classes (`AsmTarget.classRegs`):
on x86-64 a general register other than `rsp` and `rbp`, or `xmm0`–`xmm15`;
on AArch64 `x0`–`x28` and `x30`, or `v0`–`v15`. A variable of an integer
type of at most 8 bytes or of a pointer type is in a general register, one
of type `float` or `double` in an SSE or SIMD and floating-point register
(`AsmTarget.regVarOK`). Diagnostics:

- a name that is not a register name of the target (`"foo"`, `""`, `"x0"`
  on x86-64, `"rax"` on AArch64) is `asm.register-name` (GCC: "invalid
  register name");
- names GCC accepts that are outside the subset are
  `unsupported.asm-register`: the stack and frame pointers (`rsp`, `rbp`,
  `sp`, `x29`), registers of no class of the subset (the x87 stack, MMX,
  `xmm16` and up, `ymm`, `zmm`, `k`, AArch64's `v16`–`v31`, `z` and `p`
  registers), AArch64's `r0`–`r30` names, and registers by number (`"10"`).
  So are types other than those above (structures, arrays, `__int128`,
  `long double`, complex and atomic types, `nullptr_t`), a `float` or `double`
  in a general register or an integer in an SSE register (which GCC
  accepts), a `volatile` variable (GCC warns that optimisation may remove
  its reads and writes), a `const` one (GCC may use its constant value, not
  the register, for an operand) and an alignment of its own (`aligned`, or
  an aligned typedef's: `LocalVar.align` is the type's, `explicitAlign` is
  none, even for the type's own alignment, and the type has no
  `Quals.align`); the label is an ordinary string literal (`asm.string`
  for `L"r10"` and the other prefixes, as for constraints; GCC: "a wide
  string is invalid in this context");
- among the operands of an `asm` (`AsmTarget.pinProblem`; operands numbered
  as in the template): a register variable whose register the clobbers name
  (by any of its names) is `asm.register-clobber` (GCC: "'asm' specifier
  for variable conflicts with 'asm' clobber list"); two outputs in one
  register, an early-clobbered output in the register of an input, a
  matching input that is a register variable in another register than the
  output it matches (when that is a register variable too), and an operand
  whose constraint allows registers only, exactly one of them (`"a"`,
  `"=a"`), where a register variable of the same kind (input or output)
  is, are `asm.register-conflict` (GCC: "invalid hard register usage",
  "impossible constraints"); the following, some of which GCC accepts and
  some of which it rejects depending on its register allocation, are
  `unsupported.asm-register-operand`:
  - an operand that is an expression naming a register variable without
    being it (`"r"((long)r10)`, `"r"(r10 + 0)`, `"r"(!r10)`, which GCC
    treats as the variable, in its register, and `"r"(r10 + 1)`, which it
    does not);
  - a register variable whose constraint does not allow its register
    (`"a"(r10)`: GCC copies the value to `rax`), and a matching input that
    is a register variable whose output is not a register variable in the
    same register and does not have that register as its only one
    (`"=r"(out) : "0"(in13)`: GCC may put both in another register);
  - two inputs with different values in one register (two register
    variables, or a `+` output's implicit input and another variable), and
    an input (or output) that may be only in the register of an input (or
    output) register variable without being required there by a
    register-only constraint: a matching input whose output's constraint
    allows only that register (`"=a"(o) : "0"(y), "r"(rax_var)`), or a
    constraint that allows that register and an immediate or memory
    (`"ai"(x + 1)`).

**Constraints** (`LeanCFrontend/Asm.lean`) are parsed into `AsmConstraint`:
`places`, the places the operand may be in, in the order written, and
`earlyClobber` (`&`: an output written before all inputs are read, which
must not share a register with an input). A place (`AsmPlace`) is a
register class `reg cls` (`r`, `q`, `a`, `b`, `c`, `d`, `S`, `D`, `x`),
memory `mem` (`m`), an immediate `imm` (`i`), an immediate with a known
value `immNum` (`n`), or `matching n` (a digit `0`–`9`, inputs only: the
same place as output `n`). The register classes mean, on x86-64: `r` and
`q` any general register; `a`, `b`, `c`, `d`, `S`, `D` the registers
`rax`, `rbx`, `rcx`, `rdx`, `rsi`, `rdi`; `x` an SSE register. On AArch64:
`r` a general register `x0`–`x30`, `x` a SIMD and floating-point register
`v0`–`v15`; the others do not exist there. The textual form is that of
the GCC manual: an output is `=` or `+`, an optional `&`, then the places;
an input is the places, or one digit. `AsmConstraint.renderOutput` and
`renderInput` print it back (`--emit=c`, `--emit=summary`).

**x86-64's `N`** (`AsmTarget.byteImm`), an unsigned 8-bit immediate (the
port number of `in` and `out`; musl's `<bits/io.h>` uses `"Nd"`), is
resolved by the elaborator and has no place of its own. As GCC 11, 13 and
15 do, it accepts an integer constant expression whose value, as a signed
integer of the operand's width, is from 0 to 255 (`(unsigned short)255`
is one; `(unsigned char)200`, -56 in that width, and 256 are not). For
an input whose operand is such a constant, `N` becomes `n` (unless the
constraint has `n` already); otherwise it is dropped, so the operand is in
the constraint's other places (`"Nd"(port)` is `"d"(port)`, `"Nd"(1000)`
is `"d"(1000)`, `"Nd"(0x80)` is `"nd"(0x80)`, as GCC chooses), and an
input with no other place is `asm.immediate` (GCC: "impossible constraint
in 'asm'"). Deciding this does not read the operand: an lvalue is never
such a constant, so `"Nm"(x)` of an object `x` of any type, `long double`
or incomplete included, is `"m"(x)`. In an output, `N` is an immediate as `n` is (dropped, or
`asm.constraint` when it is the only place). The AST records the resolved
constraint, and the constraint as written in the operand's `written`
(`--reject=machine-constraint` rejects `N` and the other machine-specific
letters; `docs/INTERFACE.md`, *Elaboration profiles*). On AArch64, where GCC's `N` is another constraint (an
immediate of a 64-bit `mov`), it is `unsupported.asm-constraint`.

Anything else is outside the subset and rejected: other constraint letters
(`g`, `X`, `o`, `p`, the machine-specific ones), the modifiers `%`, `#`,
`*`, `?`, `!`, several comma-separated alternatives, multi-digit or
combined matching constraints, and empty constraints are
`unsupported.asm-constraint`; an output without `=` or `+`, a matching
constraint on an output, and `=`, `+` or `&` in an input are
`asm.constraint`, as is a register class the target does not have.

**Rules.** The checker's `AsmOK` (`Check/WellTyped.lean`) states them;
each has a diagnostic:

- the explicit register variables among the operands are as
  `AsmTarget.pinProblem` says (above);
- an output's places are registers and memory. A register operand
  (output or input) has a scalar type (integer, pointer, `float`,
  `double`) of at most 8 bytes (`unsupported.asm-operand` otherwise:
  structures, `__int128`, `long double`); a memory operand is not a
  bit-field (`asm.bit-field`);
- a memory operand is an lvalue designating an object (`asm.memory-input`;
  any object type), not declared `register` (`expr.register-address`,
  checked by the elaborator: the AST does not record `register`, apart
  from the explicit register variables, which `pinProblem` keeps out of
  memory);
  an immediate-only input is an integer constant expression
  (`const.not-constant`) or, on x86-64, a symbolic immediate as above
  (`asm.immediate` for another pointer; the address of a thread-local
  object, which GCC accepts only without PIE and PIC, and an integer
  computed from an address in another way, `(long)&g + 4`, are
  `unsupported.asm-immediate`, as is any non-integer immediate on AArch64,
  where GCC rejects addresses as `i` operands); an output allows some
  place other than an immediate (`asm.constraint` otherwise), and an
  immediate among its places is dropped (`"=ri"` is `"=r"`: GCC never
  uses it);
- an output that allows a register and is not of a register type is an
  aggregate in memory as above (`unsupported.asm-operand` otherwise:
  aggregates of 1, 2, 4, 8 or 16 bytes, which GCC may put in a register,
  and read-write ones, `"+rm"(*p)`, which GCC rejects through a pointer
  but accepts for a named object);
- a matching constraint names an output `0`–`9` (`asm.matching`) that is
  write-only (`asm.matching` for `+`, which GCC rejects) and allows a
  register and is of a register type (`unsupported.asm-matching`; GCC only
  warns for the first, and rejects an aggregate); no two inputs match the
  same output (`asm.matching`);
- no input is early-clobbered;
- at most 30 operands, a `+` output counting twice
  (`asm.too-many-operands`), with distinct names (`asm.operand-name`);
- every operand reference of an extended template names an operand
  (`asm.operand-number`, `asm.operand-name`), or is a punctuation operand
  of the target;
- a clobber is `memory`, `cc` or a register name of the target
  (`asm.clobber`), and the clobbers leave every operand whose constraint
  allows registers one of them: `eax` with an `a` operand is
  `asm.clobber-conflict`, with `ra` it is accepted (another general
  register remains); an input whose constraint allows an immediate and
  whose operand is an integer constant expression is that immediate
  (`"ai"(7)`, `"ami"(3 + 4)`: GCC 11, 13 and 15 accept it at every
  optimisation level), and so, on x86-64, is one whose constraint allows
  `i` and whose operand is a symbolic immediate without pointer
  arithmetic (`"ai"(&g)`, `"ai"(ga)`, `"ai"(&s.m)`;
  `Expr.plainAddress`), which GCC takes as an immediate at `-O0` too,
  while it computes `&ga[1]` (printed `&*(ga + 1)`) and `(long)&g` into a
  register; otherwise, with `am`, it is
  `unsupported.asm-clobber-conflict`: GCC's acceptance of the other places
  depends on its register allocation (it accepts `"=am"(g)` for a global
  `g`, and rejects `"=am"(ga[1])`, `"=am"(s.b)`, a local and `*p`, at every
  level, while the AArch64 GCC rejects the global too; for an input lvalue
  it depends on the optimisation level). The register sets are `AsmTarget.regClasses`. The names are, on
  x86-64, `rax`–`rdi` (not `rsp` and `rbp`) by all their GCC names (`eax`,
  `ax`, `al`, `ah`, ...), `r8`–`r15`, `xmm0`–`xmm15`, `st`, `st(1)`–`st(7)`,
  `mm0`–`mm7`, `fpsr` and `flags`; on AArch64, `x0`–`x28` and `x30` and
  their `w` names, and `v0`–`v31` by their `v`, `q`, `d`, `s`, `h` and `b`
  names. The stack and frame pointers, the vector registers of later
  extensions (`ymm`, `zmm`, `k`, `z`, `p` registers) and AArch64's
  `r0`–`r30` and `wsp` names are `unsupported.asm-clobber`;
- a basic `asm`, or one without outputs, is volatile.

The strings of an `asm` are ordinary string literals (`asm.string`
otherwise). Their text is their bytes as UTF-8, however they are spelled
(`é` and `\xC3\xA9` alike). A template's bytes need not be UTF-8
(`bytes` above; a file-scope `asm`'s `FileAsm.bytes` likewise, which
the checker checks as an `asm` statement's, `WellTyped.fileAsms`); a
constraint's or clobber's that are not, and a null character anywhere
(GCC ends the template there), are `unsupported.asm-string`. File-scope `asm` takes no
qualifiers (`parse.file-scope-asm`, as GCC).

The interpreter cannot execute assembly: a run that reaches an `asm`
statement ends in `unsupported asm`, and a program with file-scope `asm`
(which may define symbols, or run code before `main`) is not run at all
(`unsupported asm`; `docs/INTERP.md`).

## Expressions

Every `Expr` carries its node, its type (`QualType`), its value category
(`lvalue` or `rvalue`) and its source position. Function designators are
`lvalue`s of function type.

A `var` of an automatic object has the object's type, except that in the
initialiser of an array declared without a length, which completes the
type, it may have the array's incomplete type (C11 6.2.1p7, 6.7.9p22;
`QualType.incompleteView`, `WellTyped`'s `varLocal`): there `&a` is a
pointer to an array of unknown size. A `var` of an object with static
storage has a type compatible with the object's (so an array of unknown
size in its own initialiser has its incomplete type there too).

### Floating constants

`floatConst v`, of type `float`, `double` or `long double`, holds the
constant's bit pattern `v : FloatBits`, tagged with its format: `binary32 b`
with `b : BitVec 32` for `float`, and `binary64 b` with `b : BitVec 64` for
`double`, on every target; for `long double`, a pattern in the target's
`long double` format (`Target.floatFormat .longDouble`):

| target | `long double` format | `FloatBits` | object |
|---|---|---|---|
| `x86_64-linux` | x87 80-bit extended | `x87Extended b`, `b : BitVec 80` | 16 bytes: the pattern's 10, little-endian, then 6 of padding |
| `aarch64-linux` | IEEE binary128 | `binary128 b`, `b : BitVec 128` | 16 bytes, little-endian |
| `x86_64-linux-ldbl64` | IEEE binary64 | `binary64 b` | 8 bytes, as `double` |

An x87 pattern has bit 79 the sign, bits 78–64 the biased exponent (bias
16383), bit 63 the explicit integer bit and bits 62–0 the fraction. The
constructor matches the node's type and the target (`WellTyped` checks it),
and the pattern is exact: NaN payloads and the sign of zero are kept. The
parts of a `complexConst re im` are `FloatBits` in the format of the
corresponding real type. The static data items are `float32` (a `BitVec
32`, 4 bytes), `float64` (a `BitVec 64`, 8 bytes), `float80` (a `BitVec 80`:
16 bytes, the pattern's 10 bytes little-endian followed by 6 zero bytes,
the padding of the 16-byte slot, which belong to the item) and `float128` (a
`BitVec 128`, 16 bytes); a `long double` object's static data is a `float80`
item on `x86_64-linux`, a `float128` item on `aarch64-linux`, and a `float64`
item on `x86_64-linux-ldbl64`. The checker (`Check.itemWF`) accepts a
`float80` or `float128` item only on a target whose `long double` values it
has in that format (a `float80` item only on `x86_64-linux`, a `float128`
item only on `aarch64-linux`), although both are 16 bytes.

The arithmetic, comparison and conversion nodes on `long double` operands
use the kind `longDouble` (`ArithKind.longDouble`, `CmpKind.longDouble`):
arithmetic in the target's `long double` format, x87 extended with a 64-bit
significand (as under Linux's default precision control, round to nearest
even) on `x86_64-linux` and binary128 on `aarch64-linux`. On
`x86_64-linux-ldbl64` they use the kind `double` (`ArithKind.double`,
`CmpKind.double`), since their semantics is `double`'s. Either way the type
stays `long double` (it is not compatible with `double`, and `_Generic`
tells them apart). Conversions are `conv` nodes as for the other real
types: their source and target types, and the target's formats for them,
determine the operation; a conversion between `long double` and an integer
type, `__int128` and `unsigned __int128` included, is correctly rounded
(exact when representable), never through `double`.

Values of type `long double` are supported where the frontend has values
of the target's format (`Target.floatSupported`, `Target.longDoubleValues`):
binary128 on `aarch64-linux`, computed with `lean-hardware-float`'s generic
IEEE operations at the policy of GCC's binary128 arithmetic there (whose
invalid operations give the NaN `0x7fffffffffffffffffffffffffffffff`; the
constant folding gives GCC's folded NaNs, as for `double`), and binary64 on
`x86_64-linux-ldbl64`, and x87 extended on `x86_64-linux`, computed with
`lean-hardware-float`'s x87 model (its milestones 20a to 20c), through
`LeanCFrontend/Float/X87.lean`: the C view `X86Float.C.LongDouble`, which is the
x87 instructions (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fucomi`,
`fld`, `fstp`, `fild`) in Linux's default environment, and the library's
correctly rounded `fma` and integer conversions. An invalid operation gives
the x87 "real indefinite" NaN `0xffffc000000000000000`; of NaN operands the
one with the larger significand, quietened (the constant folding gives
GCC's folded NaNs, as for `double`). Every 80-bit pattern is a value of the
type: a pseudo-denormal (biased exponent 0, integer bit set) has the value
of the normal number of biased exponent 1 with its fraction, as every x87
instruction reads it, and an unsupported encoding (an unnormal, a
pseudo-infinity or a pseudo-NaN, which no operation produces) is an invalid
operand: arithmetic on it gives the indefinite, it compares unordered with
everything, and it is classified as a NaN. A `long double` literal is
rounded directly to the target's format (`Float.literalConst_l_binary128`
on `aarch64-linux`, `Float.literalConst_l_x87` on `x86_64-linux`: the
pattern the library's rounding specification gives its exact value, the
canonical x87 encoding of it on x86-64, which `tests/ldbl128` and
`tests/floatlit` compare with `strtold`).

A floating literal's pattern is its exact value (`mantissa × 10^exponent`,
or `× 2^exponent` for a hexadecimal one) rounded to the format of its type,
to nearest with ties to even, directly (a `float` literal is never rounded
through binary64): `lean-hardware-float`'s literal conversion
(`IEEEFloat.ofDecimal`, `IEEEFloat.ofHex`), in `LeanCFrontend/Float/Literal.lean`.
The float literal theorems there (PLAN.md, *Proofs*) state that the pattern
is the one the library's rounding specification assigns to the exact value
(`convertLit_eq`), and read off the library's theorems what it decodes to:
`+∞` at or beyond the overflow threshold (`convertLit_overflow`), else a
nearest representable value, normal, subnormal or zero, the even one of
two (`convertLit_finite`), and `+0` for a zero literal (`convertLit_zero`).
A literal that overflows gets the warning `const.float-overflow`, and a
nonzero one that rounds to zero `const.float-underflow`.

### Conversions

Every conversion is a `conv kind e fromCast` node whose type is the target
type. The kinds are `intPromotion`, `usualArith`, `lvalue` (lvalue
conversion: the value of the object, of the unqualified type), `arrayDecay`,
`functionDecay`, `toBool`, `nullToPointer` (a null pointer constant,
including `nullptr`, to a pointer type other than its own: 6.3.2.3p3), `pointerToInt`, `intToPointer`, `pointerToPointer`,
`defaultArgPromotion`, `assign` (as if by assignment: initialisation,
argument passing, `return`), `cast` (an arithmetic conversion with the
semantics of a cast, or an identity cast, below), `toVoid` and
`toTransparentUnion` (an argument for a parameter of a transparent union
type: *Transparent unions*, below). The value of a C23 named constant of arithmetic or `nullptr_t`
type (a `constexpr` object, or a member of one) is
not an lvalue conversion but the constant it holds (`intConst`,
`floatConst` or `complexConst`, of the object's unqualified type), so that
constant expressions using it are visible as such (C23 6.6) and do not
read memory. For a bit-field member, the constant has GCC's type of the
field (*The composite table*: the declared type, a standard type of the
field's width or a `bits` kind), which `_Generic`, `sizeof` and `typeof`
see and which promotes by the field's width. Of an empty-initialised union, only the first named member is
a named constant (C23 6.6p16). Other uses of the object (`&x`, `sizeof x`,
a member access, a `constexpr` pointer's value) are left as they are. The lvalue conversion
of an object of atomic type is not a `conv lvalue` but a sequentially
consistent `atomicLoad` (6.3.2.1p2), or for an object that is not
lock-free a call of `__atomic_load` (below); its value has the non-atomic
type. Operands of operators are rvalues; the only lvalue operands are
those of `&`, `.`, assignment, `++`/`--` and the left of compound
assignment (the operand of `sizeof` and `_Alignof` is not kept, only its
type: *Operators*).

A cast expression (6.5.4) `(T)e` is always exactly one conversion node
with `fromCast` true, applied to the operand after its own lvalue
conversion or decay (which, like every implicit conversion, have
`fromCast` false). So `(char *)vp` is `conv pointerToPointer (conv lvalue
vp) true`, and the conversion of `char *q = vp;` is the same node with
`fromCast` false. The node's kind is the conversion the cast performs, one
of `ConvKind.castable`: `cast` (arithmetic), `toBool`, `toVoid`,
`nullToPointer`, `pointerToInt`, `intToPointer` or `pointerToPointer`. A
cast that needs no conversion, from a pointer, structure or union type to
the same type (typedef names aside, so `(T)p` for `typedef int *T` and
`int *p`), is an identity `conv cast` with `fromCast`, whose type is the
cast's (with the typedef name it was written with, `QualType.written`);
an arithmetic cast to the operand's own type is a `conv cast` too. So the
flag, not the kind, says whether a conversion has a cast's semantics; it
is not proof that the source wrote one (the frontend inserts a few with
the flag: the conversion between pointers to character types below, and
the conversion of the callee of a libc builtin call through an
unprototyped declaration): a `cast` node
without it is one the frontend inserts with the semantics of a cast (the
conversion of an index to `ptrdiff_t` in pointer arithmetic, of the
arguments of the atomic builtins), always between arithmetic types. `WellTyped`
(`ConvOK`, `CastFlagOK`) allows `cast` between arithmetic types and, as
an identity with `fromCast`, from a pointer or composite type to the same
type, and `fromCast` only on the castable kinds. In an integer constant
expression, a floating constant is allowed only as the immediate operand
of a cast (6.6p6): of a `cast` or `toBool` conversion with `fromCast`
(`iceVal`, `iceForm`). A cast of a null
pointer constant of type `void *` to `void *` is still a null pointer
constant, as GCC folds it. Implicit conversions to the same type are
never nodes. Nested casts are nested nodes: `(long)(char)i` has two.

A conversion node also has `replaced`, a list of conversion kinds, which
is empty except on the pointer constants the frontend folds in a static
initialiser from an address converted to an integer and back (#451,
*Static and thread storage*). The pointer constant is a
`pointerToPointer` conversion (with the `fromCast` of the source's
`intToPointer`) of the address, and `replaced` lists the kinds of the
source's conversions it stands for, in source order: the `pointerToInt`
of the address, the conversions between integers on the path from it to
the integer converted back (`cast`, `usualArith`, `assign`,
`intPromotion`), then the `intToPointer`. So `static F p =
(F)(unsigned long)impl;` is `conv pointerToPointer (conv functionDecay
impl) true` with `replaced` `[pointerToInt, intToPointer]`; `(int
*)(long)(unsigned long)&obj` records `[pointerToInt, cast,
intToPointer]`, and `(int *)((long)&g + 1UL - 1)` records `[pointerToInt,
usualArith, intToPointer]` (the conversion of `(long)&g` to `unsigned
long` is on the path, that of `1` is not). When the address is at an
offset from the one converted (`(int *)((long)a + 4)`), the conversion
to `char *` and the addition under the recorded node (`(int *)((char *)a
+ 4)`) are the frontend's too, with nothing recorded; when the integer
was computed by other arithmetic, `replaced` still lists only the
conversions on the path of the address that remains. A consumer that
treats the two conversions differently from one (6.3.2.3p5 and p6 are
implementation-defined, p7 is not) reads them from `replaced`; one that
ignores it sees the folded pointer constant, whose value is the
address's. `WellTyped` (`ReplacedOK`, `replacedShape`) requires
`replaced` to be empty, or to be on a `pointerToPointer` conversion in a
static initialiser's scalar (`Env.staticInit`, which only `Env.global`
sets) and of exactly that form. The `asm` immediates of function bodies
fold the same round trips (`Expr.plainAddress`) without recording them.

Pointers to two distinct types among `char`, `signed char` and `unsigned
char`, with the same `const` and `volatile` qualifiers and neither
`_Atomic` (`char *` and `unsigned char *`, `const char *` and `const signed
char *`), are not compatible, so 6.5.16.1p1 forbids converting one to the
other as if by assignment. As GCC does (-Wpointer-sign), and as lvcc needs
for WinQuake (#418), the frontend accepts this with a diagnostic, which is
all C17 5.1.1.3 requires: the warning `conv.char-pointer-sign`, which names
both types, in every dialect. This applies only where the C17 rules have
already refused the conversion, after array decay (`unsigned char
buf[4]; char *p = buf;`), and only in these contexts: simple assignment
(`=`, an atomic object's included), a fixed parameter of a prototyped
call (`sprintf(ubuf, ...)`, the libc builtins `__builtin___sprintf_chk`
and the others whose prototypes the frontend gives, but not the atomic
builtins or the embedder's), `return`, and the initialiser of a scalar,
also a subobject of an aggregate or of an object with static storage,
whose initialiser is then still checked as a constant expression
(`init.not-constant`). The conversion is exactly the node the cast to the
target type gives, `conv pointerToPointer e true` (with `fromCast`), so
`b = c;` for `byte *b; char *c;` is the AST of `b = (byte *)c;`,
`WellTyped` accepts it as it accepts the cast, and `--emit=c` prints it as
the cast, with the typedef name a cast to it would have: that of a pointer
typedef the target is declared with (`BP x = c;` for `typedef unsigned
char *BP;` is `BP x = (BP)c;`), but none for a parameter declared with an
array or function typedef and adjusted to a pointer (`(unsigned char *)c`
for `typedef unsigned char A[4]; void take(A);`). Everything else keeps
the C17 rules and its error (`conv.incompatible-pointer` unless said
otherwise; with `-fpermissive`, as before, a warning for the conversions
as if by assignment, which then convert by `pointerToPointer` without
`fromCast`, but still an error for `?:`, the comparisons and `-`): a change of
qualifiers (`char *` to `const unsigned char *`, so `strlen(ubuf)` too),
other integer pointees (`int *` and `unsigned *`), pointers to pointers
(`char **` to `unsigned char **`, and `T **` and `void **`), pointers to
arrays and to functions, an atomic pointee, the operands of `?:`
(6.5.15p3), of `==`, `<` and the other comparisons, and of `-`
(`expr.pointer-diff`), compatibility (`_Generic` associations,
redeclarations and composite types), and the value argument of an atomic
builtin. A variadic or unprototyped argument has no parameter type and is
not converted, so it is never diagnosed. GCC 14 warns
(-Wpointer-sign, -Wdiscarded-qualifiers or
-Wcompare-distinct-pointer-types) where the frontend refuses a change of
qualifiers, other integer pointees and comparisons; `docs/DIALECTS.md`,
*Pointers to character types of different signedness*.

A null pointer constant that converts to another pointer type is always
converted by `nullToPointer` (6.3.2.3p3), for function pointers as for
object pointers: as if by assignment, in a cast, as an operand of a
comparison with a pointer (6.5.8, 6.5.9) and as an arm of a conditional
with a pointer arm (6.5.15p6), where it takes the other operand's type
and the other operand is not converted. So with `typedef int (*F)(int);
F p;`, `p == (void *)0` is `cmp p (conv nullToPointer ((void *)0) : F)`,
`(F)(void *)0` is `conv nullToPointer ((void *)0) true : F`, and no
function pointer converts to `void *` (#327). Only an integer constant
expression with value 0, or one cast once to an unqualified `void *` (a
typedef of it, or `void * const`, included), is a null pointer constant:
a cast of one, even to its own type, is not (`(void *)(void *)0`, an
identity `conv cast`; `(V)(V)0` with `typedef void *V`), nor is
`(const void *)0`, as in GCC 14 (#494). So `c ? p : (void *)(void *)0`
with `int *p` is a `void *`, its `p` arm converted by `pointerToPointer`.

### Transparent unions

GCC's `transparent_union` attribute (PLAN.md, *Accepted language*; GCC's
manual, "Common Type Attributes") makes a union a transparent union
(`Composite.transparentUnion`). It is accepted on a union's definition
(`union __attribute__((transparent_union)) U { ... }`, or after the closing
brace) and on a typedef of an untagged union that the declaration defines,
when no other declarator names it (glibc's `__SOCKADDR_ARG` and
`__CONST_SOCKADDR_ARG` with `_GNU_SOURCE`: `typedef union { ... }
__SOCKADDR_ARG __attribute__ ((__transparent_union__));`), qualified or
not (`typedef const union { ... } U ...`), where GCC's copy of the type is
the only one used. `__has_attribute(transparent_union)` is 1 with both
preprocessors. These are rejected:

- where GCC ignores the attribute with the warning "union cannot be made
  transparent" (`attr.transparent-union`): a union with no members, whose
  first member is a bit-field or of a floating or complex type, or whose
  first member is smaller than the union (as with `union { char c; int i;
  }`, or an `aligned` union);
- a first member of another type (a structure or array of the union's
  size, which GCC accepts when its machine mode is the union's;
  `unsupported.transparent-union`). So the first member has integer type
  (an enumerated type, `_Bool` and `__int128` included) or pointer type,
  and the union's size;
- a member of structure, union or array type (or an atomic structure or
  union), anywhere (`unsupported.transparent-union`). GCC makes a union
  transparent only when its machine mode is its first member's, and a
  member whose own mode is `BLKmode` gives the union `BLKmode`; whether an
  aggregate has `BLKmode` depends on its size, packing and members (GCC 13
  and 15 accept `union { long n; struct { int a, b; } s; }` and `union {
  long n; char a[8]; }`, but ignore the attribute when the structure is a
  packed eight-byte one, or for `char a[3]`), which the frontend does not
  model. Scalar members never have `BLKmode`, and on the supported targets,
  which do not require strict alignment, a scalar member of any size or
  alignment leaves the mode of a union whose first member is an integer or
  pointer of the union's size that member's (black-box tests of `float`,
  `double`, `_Complex float`, `long double`, `_Atomic` and over-aligned
  members);
- on a structure, an enumeration, an object, function or parameter,
  where GCC ignores it, and on
  a typedef of any other type, for which GCC makes a distinct copy of the
  union type, incompatible with it (`unsupported.attribute`). Before the
  tag of a specifier without a body (`union
  __attribute__((transparent_union)) u *p;`) it is ignored, as GCC 14
  ignores every GNU attribute there (#548; it was rejected).

An argument for a fixed parameter of a transparent union type (or an
atomic one, `_Atomic(U)`), in a call through a prototype, whose type is not
that union, is converted as GCC converts it (black-box tests of GCC 13 and
15). GCC compares the argument with each member's type without qualifiers
(its main variant): for an ordinary member, its non-atomic, unqualified
type, and for a bit-field, GCC's type of the field's values (the declared
type when the field is as wide, else the standard type of its width and
signedness, `unsigned char` for `unsigned x : 8`, else GCC's type of that
width; `Elab.bitFieldOwnType`, `Check.transparentMemberTy`). The argument's
type is GCC's too: for the value of a bit-field, GCC's type of it (so `s.b`
for `unsigned b : 8` is an `unsigned char` argument, and for `unsigned b :
3` one of the 3-bit type, which no member of a standard type takes). The
argument converts to the first member whose type is compatible with the
argument's; otherwise, for a pointer argument, to the first pointer member
whose pointee or the argument's is `void`, or whose pointee is compatible
with the argument's, and whose pointee has all the qualifiers of the
argument's (or, if none has them all, to the first such member, which
`conv.discards-qualifiers` then reports, as GCC warns); a null pointer
constant converts to the first pointer member (after any member whose type
is compatible with it: `int` for `0`). Each is the conversion as if by
assignment to that type (`assign`, `nullToPointer`, `pointerToPointer`, or
none), and then `conv toTransparentUnion` to the union (its unqualified,
non-atomic type): so the operand has the type of the values of a member,
and the member is the first one whose values have that type (the one GCC
chooses for the argument; a member can be found from the operand's type
alone). An argument of no member's type is `conv.incompatible`. An
argument of GCC's type of a bit-field's width that is not a standard
type's, for a bit-field member of that type, is
`unsupported.transparent-union` (that type is not a value type of the
AST). Only arguments convert so (GCC rejects `U u = p;` and `return p;`,
and a variadic argument or one for an unprototyped callee is passed as it
is), and a cast to the union is not this conversion.

In `WellTyped`, `toTransparentUnion` is not a conversion node of its own
(`ConvOK` is false for it), but part of the call it is an argument of:
`CallOK` (`TransparentArgOK`) allows it, and only it, as a fixed argument
of a prototyped call, not from a cast, as an rvalue of the parameter's
unqualified, non-atomic type, a complete transparent union, whose operand
is an rvalue of the type of the values of one of its members
(`transparentMemberTy`); `ExprWT.call` requires the operand to be well
typed (`Expr.argOperand`). `CompositeWF` (`TransparentWF`) requires a
transparent union to be a complete union whose first member is an
ordinary member of integer or pointer type, of the union's size, and none
of whose members is of structure, union or array type.

The value is the union whose bytes are the member's representation of
the operand's value (for a bit-field of a standard width, at the start of
the union on the little-endian targets, which is the standard type's
representation), the others (after a shorter member) indeterminate; the
argument is passed with the ABI of the first member (GCC's manual: the
members have the same representation). A consumer that compiles to
machine code passes the union's bytes as the first member's type.

Transparency is not part of the type for linking: units that declare the
same tagged union, transparent in one and not in another, link (as with
GCC, LTO type checking included), and the linked union is transparent.
GCC also treats a function type with a parameter of a transparent union
type as compatible with one whose parameter has a member's type, so that
`int f(U); int f(int *p) { ... }` declares one function (whose composite
type has the member's type), and a pointer to one converts to a pointer to
the other without a diagnostic. The frontend does not: such a declaration,
and such a conversion without a cast, are `unsupported.transparent-union`
(an explicit exception to GCC's semantics, PLAN.md, *Accepted language*).

### Operators

- `arith op kind a b`: `kind` is `signed w` (overflow undefined),
  `unsigned w` (modulo 2^w), `float`, `double`, `longDouble` (*Floating
  constants*), `complexFloat` or `complexDouble`; both operands already
  have the common type. For shifts,
  the left operand has its promoted type and the right operand its own.
  Complex arithmetic is described below.
- `unary neg|bitNot kind e`, `logNot e` (type `int`).
- `cmp op kind a b`, with `kind` `signed w`, `unsigned w`, `float`,
  `double`, `longDouble`, `complexFloat`, `complexDouble` (`==` and `!=`
  only) or `pointer`; type `int`.
- `ptrAdd p i elemSize subtract` (pointer plus or minus an integer,
  scaled), `ptrDiff a b elemSize` (type `ptrdiff_t`).
- `logAnd`, `logOr`, `cond`, `comma` keep their structure.
- `deref e subscript`, `addrOf`, `member e composite index` (not a
  bit-field). A subscript `E1[E2]` (6.5.2.1) is `deref` of the `ptrAdd`
  (or `vmPtrAdd`) of the pointer and the index, whichever operand is
  which (`i[p]` too, as `ptrAdd p i`), with `subscript` true; every other
  `deref` (an explicit `*`, `->`, and the ones the frontend makes) has it
  false, and means the same. A subscript's pointer is not a pointer to
  function: GNU C's arithmetic on function pointers does not extend to
  subscripts, which GCC rejects, and so does the frontend
  (`expr.subscript`; `&*(p + 1)` is accepted).
  `bitField e composite index` (reads and writes go through the composite
  table's `BitFieldLayout`; a volatile access reads and writes exactly
  `unitSize` bytes at `unitOffset`).
- `assign lhs rhs` (`rhs` converted to the unqualified type of `lhs`; the
  value is the stored value), `compoundAssign op kind lhs rhs computeType
  toCompute fromCompute`, `ptrCompoundAssign`, `incDec pre inc lhs kind
  computeType`, `ptrIncDec`, and on pointers to variable length arrays
  `vmPtrCompoundAssign` and `vmPtrIncDec` (*Variably modified types*).
- `intPtrAddAssign lhs ptr elemSize fromCompute`: `x += p` for an integer
  lvalue `x` and a pointer `p`, which C11 6.5.16.2p1 does not allow and
  GCC accepts (here with `-fpermissive`, #91). One read-modify-write of
  `lhs`, like `compoundAssign` (`lhs` evaluated once, its operands
  unsequenced): `ptr` plus the value of `lhs` as the index, scaled by
  `elemSize` (pointer arithmetic, 6.5.6p8), converted back to the type of
  `lhs` by `fromCompute`, `pointerToInt` (or `toBool` for `_Bool`). The
  value is the stored value. `--emit=c` prints `x += p`, with GCC's
  `-Wint-conversion` disabled for the file.
- `call fn args fnType`: arguments are converted to the parameter types;
  arguments from position `params.length` on are variadic and already
  default-promoted.
- `sizeofType operand value`, `alignofType operand value`: `sizeof` and
  `_Alignof` (or `__alignof__`) whose value is an integer constant
  (6.5.3.4), of type `size_t`. `value` is the size or the alignment, in
  bytes, of `operand`: the type name, or for `sizeof e` and `__alignof__ e`
  the type of `e` as written, before any conversion (an array keeps its
  array type, a string literal is `char [N]`, an lvalue keeps its
  qualifiers). The expression operand of `sizeof` is not evaluated
  (6.5.3.4p2) and is not kept. `void` gives 1 and function types GCC's
  function alignment, 1 on x86-64 and 4 on AArch64 (GNU;
  `Target.functionAlign`).
  The alignment includes that of aligned types (`Quals.align`) on the
  operand and its array elements. A variably modified operand type that
  is not a variable length array, whose bounds are not evaluated, is
  recorded with them `[*]` (`sizeof (int (*)[n])`, `_Alignof (int[n])`).
  `erasedVM` (`sizeofType operand value erasedVM`, and the same for
  `alignofType`) is set when the operand as written had a size expression
  that the AST does not keep (`sizeof (int (*)[++n])`, *Variably modified
  types*, *Size expressions the AST does not keep*); it does not change
  the value.
  `__alignof__ e` is what GCC 14 folds it to (black-box tests of GCC 14
  on x86-64, and of GCC 15 on x86-64 and on AArch64 with the cross
  compiler, which agree with it but where noted; #350, #356;
  `Elab/Alignof.lean`), which for an lvalue depends on the declaration it
  designates:
  - a function (`g`, and `*&g`, `*g`): the largest alignment its
    declarations so far give it with `aligned` (bare `aligned`: 16), and at
    least the target's for functions (`Target.functionAlign`: `aligned
    (2)` gives 2 on x86-64 and 4 on AArch64; #447); `__alignof__
    (__typeof__ (g))` is the function type's;
  - an object (`x`, a parameter, a local, a block-scope `extern`): the
    alignment its declarations so far give it (`_Alignas`, `aligned`,
    its type's otherwise; not the 16 bytes x86-64 gives an array object).
    An alignment above the type's stays; one that `aligned` lowers below
    it (#350) holds while every declaration so far where the type is
    complete has an `aligned` attribute, so that a later `extern long a;`,
    also at block scope, gives the type's again (*Objects*). Each name
    that shares an assembler name has its own declarations, and those in
    system headers count as any other. Of an object whose type was
    incomplete where it was declared, the alignment of the type it has
    there counts too;
  - a member (`x.m`, `p->m`, whatever `x` or `p` is, rvalues included):
    the alignment it was placed at (`Member.align`: `aligned` raises it,
    `packed` lowers it);
  - a subscript of an array (`a[i]`, `(*pa)[i]`, `s.m[i]`): the alignment
    of the element type (with `typedef long A16[2]
    __attribute__((aligned(16)))` and `A16 *pa`, `(*pa)[0]` is 8 where
    `**pa` is 16; `(*(char (*)[8])p)[0]` is 1 for `long *p`; #459);
  - an indirection `*P`, and so `P[i]` (`*(P + i)`) for a pointer `P`: GCC strips from `P`
    the conversions that keep its value (between pointer types, and
    through integer types at least as wide as a pointer: `(T *)(long)q`,
    not `(T *)(int)q` or a cast to a variably modified type), the pointer
    additions whose constant offsets add up to 0 in a run of additions
    (`P + 1 - 1`, `(P + 1)[-1]`; not to a pointer to a variable length
    array: `(&a)[0]` is not `a`), constant additions on either side of a
    conversion that add up to 0 (`(char *)(p + 1) - 8` is `p` converted,
    for `long *p`, in GCC 14; GCC 15 does not merge them; an addition of
    0 is gone before, `*(char *)((char *)(p + 0) + 1)` is 1), `&*` (`&*Q` is
    `Q`; an array `*Q` that decays is `Q` converted), and
    `__builtin_expect` of an address constant (`(long) &x`). If what
    remains is the address of an lvalue `X` (`&X`, or the array or
    function `X` decayed) whose type is the type of `*P` (`*&x`, `(&x)[0]`,
    `*(&x + 0)`, `*&s.m`, `*&a` for an array `a`, but not `*a`, whose type
    is the element's), `*P` is `X` and the rule applies to `X`. Otherwise
    the value is the larger of the alignment of the type of `*P` and that
    of what the remaining pointer points to, which is: for the value of a
    pointer object or of a call, or such a pointer stepped (`p + 1`,
    `p++`), the alignment of the type it points to (1 for `void` and an
    incomplete structure or union): `*(char *)p` is 8 for `long *p`, and
    `*(char *)((char *)p + 1)` is 1. GCC 14 moves the conversions over
    an addition (or the address of a subscript of a pointer, `&q[i]`,
    which is `q + i`) to a pointer that is itself converted into the
    addition, onto the pointer `Y` the conversions below convert, until
    one converts to `Y`'s type, where the addition becomes one to `Y`,
    with the alignment of what `Y` points to: `*(char *)(long *)((char
    *)p + 8)` is 8 for `long *p`, whatever the offset (`+ 1`, `- 8`, `+
    i`), through other conversions too (`*(char *)(short *)(long *)((char
    *)p + 8)`, `*(char *)(long *)(void *)((char *)p + 8)`, `(long
    *)(long)`), and `*(char *)(int *)&((char *)p)[0]` is 8 (an offset of 0
    is `Y`); otherwise the addition has the type of the topmost conversion
    (`*(char *)(int *)((char *)p + 8)` is 1, `*(char *)((short *)p +
    4)` 1, `*((short *)p + 4)` 2; #462). The type must be `Y`'s for GCC:
    with no qualifier or typedef name at the top, and the same typedef
    names below (`(LP)` is `long *` for `typedef long *LP`, `(L *)` is not
    for `typedef long L`, nor is `(long *)` for `L *p`, `LP p` or `long
    *restrict p`). An array `a` decayed is `&a` converted (`*(char *)(long
    (*)[4])((char *)a + 8)` is 8 for `long a[4]`, `*(char *)(long *)((char
    *)a + 8)` 1), an assignment, a compound assignment or an increment of
    an unqualified object is `Y` with the object's type (`*(char *)(long
    *)((char *)(p = q) + 8)` is 8; one of a constant is refused, `*(char
    *)(long *)((char *)(p = a) + 8)` is 1 and `*(char *)((long *)(p = &x) -
    4)` 8, as is an addition to it merged with one across a conversion that
    cancels it, `*(char *)((char *)((p = &x) + 1) - 8)` is 8 where `*(char
    *)((p = &x) + 1 - 1)` is 1), the decay of an array `*Q` is `Q` converted, and GCC
    converts the value of a qualified pointer object to the unqualified
    type (`*(char *)(rp + 1)` is 1 for `long *restrict rp`, but `*(char
    *)&rp[1]` is 8). Where the frontend cannot tell GCC's type identity
    (the same typedef name in both, a typedef name at the top of `Y`'s
    type, which a parameter adjusted from an array type does not have in
    GCC, as a call of a function declared `LP f (void)`, or after a
    `typeof` of an expression, whose type drops the name at the top that
    GCC keeps), an assignment of a value the frontend cannot tell is an
    address constant (`p = a + i - i`, which GCC folds to `a`), or what is below the conversions is another
    addition, which GCC merges (`*(char *)(long *)((char *)(p + i) + 1)`
    and `*((short *)(p + i) + 1)` are 8), the query is refused when the
    readings differ; for a statement
    expression that is not an lvalue, the alignment of the type its value
    points to (`*(char *)({ (short *)p; })` is 2, `*(char *)({ &x; })`
    8); for the address of an object or an
    element (`&x`, `&a[i]`), the alignment of its type (`*(char *)&g` is 8
    for `_Alignas(32) long g`, and so is `*(&g + 1)`), and for an array or
    a function decayed, that of the array's type or the function's (the
    element's, but 16 for `*a`, `*s.m` and `*(char *)a` with `A16 a` and a
    member `A16 m`, #459); for an
    array decayed plus an offset that does not fold (`a + 1`, `s.a + i`, and
    an offset that is a comma expression, which GCC never folds: `a + (i,
    0)`, `a + (0, 0)`, #458), 1; for an assignment, the alignment of the type it points to
    (`*(char *)(p = q)` is 8, for `long *p, *q`, as are `*(char *)(p +=
    1)` and `*(char *)(0, p = q)`), but 1 when what it assigns is a
    constant (`*(char *)(p = &x)`, `*(char *)(p = 0)`, `*(char *)(p =
    (long *)16)`, for a static `x`; GCC 14 and 15, at `-O0` and `-O2`,
    #447), and the type it points to again when it is stepped
    (`*(char *)((p = &x) + 1)` is 8); for a comma expression, that of
    its right operand (`*(char *)(0, p)`, `*(char *)(0, p + 1)` and
    `*(char *)(0, p = q)` are 8, and a statement expression there is
    as above, `*(char *)(0, ({ &x; }))` is 8), but 1 when GCC takes its
    left operand as having side effects (a call of a function that is
    not `const` or `pure`, an assignment, an increment, a volatile read,
    a statement expression with a statement besides its value or such a
    value: `*(char *)(f (), p)`, `*(char *)(p++, p)` and `*(char *)(({ 0;
    0; }), p)` are 1, `*(short *)(f (), p)` is 2; GCC 14 and 15, at
    `-O0` and `-O2`, #447) or its right operand is an address constant
    (`(0, &x)`, `(0, a)`, `(0, &x + 1)`, but `*(char *)(0, &a[i] + 1)` is
    8); GCC moves conversions above a comma expression whose left operand
    has no side effects onto its right operand, as if the comma were not
    there (`*(char *)(long *)(0, (char *)p + 8)` and `*(char *)(long
    *)(0, (char *)p)` are 8, `*(char *)(0, &p[1])` is 8 and `*(char *)(0,
    &((char *)p)[8])` 1), but a conversion to the comma's own type is none
    and leaves the comma on top (`*(char *)(0, (char *)(p + 1) + 1)` is
    1), and a comma expression in the right operand is not looked through
    so (`*(short *)(0, (0, p))` is 2: refused; #462). An addition to the
    address of a subscript of such a converted comma expression whose right
    operand is an addition or an address that is not an address constant
    is refused (`*(&((char *)(0, p + 1))[0] + 1)` is 8). A call of a function whose first attribute conflicting with
    `noreturn` is `pure` or `const` has no side effects of its own
    (`(abs (i), p)` is 8). A left operand that GCC may take either way is
    refused when the value depends on it; a statement expression that is
    only its value has the value's side effects when its source has
    nothing else but null statements (`({ 0; })` is 8), and is refused
    when it has other items, which the tree may not show (a declaration
    gives it side effects, `({ typedef int T; 0; })` and `({ static int s;
    0; })` are 1, but a static assertion, a pragma or `int;` does not, 8);
    a compound literal has side effects for GCC wherever it is evaluated,
    whatever its initialiser, at file scope too, as does `sizeof` of a
    variable length array (`*(char *)((int){0}, p)` and `*(char
    *)(sizeof (vla), p)` are 1, `*(char *)(sizeof ((int){0}), p)` 8; GCC
    14, 13, 11 and 15, at `-O0` and `-O2`, #542);
    and 1 for a null pointer, an
    integer converted to a pointer and `__builtin_expect` of a pointer
    that is not an address constant. It is 1, too, when an offset of the
    remaining pointer (through conversions, additions, decays and `&*`,
    but not the address of an element of an array) has a side effect GCC
    moves out of the addition, which makes the pointer a comma expression
    with side effects (#458): a comma expression whose left operand has
    side effects (`*(char *)(p + (i++, 0))`, `*(char *)(p + (f (), i))`,
    `*(char *)&q[(i++, 0)]`, `*(char *)((char *)(p + (i++, 0)) + 1)`;
    `*(short *)(p + (i++, 0))` is 2) and a conditional expression whose
    condition has side effects and whose arms are the same constant (`p +
    (i++ ? 0 : 0)`, `p + ((int){0} ? 0 : 0)`), converted or not, in any
    type; an assignment of an integer constant expression (`p + (i = 0)`,
    not `p + (i = j)`), a mask with 0 (`p + (i++ & 0)`, `p + ((int){0} &
    0)`) and a product by 0 according to the types of their operands and
    the conversions above them (C17 6.3.1.8, 6.5.10; #555; GCC 14 and 15,
    on both targets), as GCC converts the offset to the unsigned type as
    wide as a pointer and multiplies it by the size of the target, folding
    as it goes: the assignment and the mask are moved out by a conversion
    that changes their type (a cast, a promotion or that one), not by one
    to `_Bool` (`p + (_Bool)(i = 0)` is 8, but `p + (_Bool)(i = 1)` 1),
    with the operand's side effects as GCC counts them (`p + (cf () & 0)`
    is 8 for a `const` function `cf`) and refused for an operand with a
    conditional, a logical operator or, in some of these places, a
    comparison (`p + ((0 ? i++ : 0) & 0)` and `p + ((i++ == 1) & 0UL)` are
    8, `p + ((i++ == 1) & 0)` 1), and are kept where the offset
    already has that type and so does the operand of `&` (`p + (ul = 0)`,
    `p + ((unsigned long){0} & 0)`, `p + (sizeof (vla) & 0)` are 8, 2 for
    a `short *`, where `p + ((long){0} & 0)`, `p + (l = 0)`, `p +
    ((int){0} & 0UL)`, `p + (long)((unsigned long){0} & 0)` are 1), but
    refused beside another addition, which GCC merges with them, moving
    them out or not (`p + (ul = 0) + 1` and `p + (ul = 0) + 0 + 1` are 1,
    `p + (ul = 0) - 1` 8), and
    under a cast to their own type, where GCC tells `size_t` from
    `unsigned long`; the product is moved out by a conversion to a
    narrower type or to `_Bool` (`p + (char)((int){0} * 0)`), or by the
    multiplication when it is in a type at least as wide as a pointer (`p
    + (l++ * 0)`, `p + ((int){0} * 0UL)` are 1, `p + i++ * 0` and `p +
    (unsigned long)((int){0} * 0)` 8); arithmetic over these is followed
    for `|`, `~` and `&&`, and for products, quotients, shifts and
    negations in a type narrower than a pointer, not converted (`p +
    ((int){0} & 0) * 2` is 8, `p + ((long){0} & 0) * 2` 1, refused); or
    when it is a comma
    expression whose left operand has side effects (`*(char *)&(i++,
    q)[0] + 1`) or a compound assignment whose offset has any (#541:
    `*(char *)(p += (i = 0))`, `*(char *)(p -= i++)`, `*(char *)(p +=
    f ())`, `*(char *)(p += vi)`, `*(char *)(p += (int){0})`, also under
    conversions, an addition, a comma and as the pointer of a subscript
    whose address is taken, `*(char *)&(p += (i = 0))[0]`, are 1, and
    `*(short *)(p += (i = 0))` 2, where `*(char *)(p += 1)`, `*(char *)(p
    += i)` and `*(char *)(p = p + (i = 0))` are 8; the side effects of the
    assigned lvalue do not count, `*(char *)(pa[i++] += 1)` is 8; GCC 14,
    13, 11 and 15, at `-O0` and `-O2`); the address of a subscript of a
    conditional with an arm that is either is refused
    (`*(char *)&(c ? (i++, p) : q)[0]` is 1), but where the condition is
    an integer constant expression, which selects its arm
    (`*(char *)&(0 ? (i++, p) : q)[0]` is 8), and such a subscript of
    either under a conversion or an addition is 1 too
    (`*(char *)&((long *)(p += (i = 0)))[0]`, `*(char *)&((p += (i =
    0)) + 1)[1]`, `*(char *)&((p + (i = 0)) + 1)[1]`, `*(char *)&((i++,
    p) + 1)[0]`; Codex review); an offset whose only side effects are a
    compound literal's or `sizeof` of a variable length array's is not
    moved out but for a comma expression, such a conditional, and the
    masks and products above, whose dependence on the type is the same
    (`p + ((int){0} & 0)` is 1 and `p + ((unsigned long){0} & 0)` 8; `p +
    sizeof (vla)`, `p + ((int){0} + 1)`, `p + ((int){0} == 0)` and `p +
    ((int){0} & 1)` are 8, and other arithmetic of the masks is refused:
    `p + ((sizeof (vla) & 0) + 1)` is 1, `p + (0 & (__int128){0})` 1, `p +
    (0 & (int){0})` 8); side effects as GCC counts them here: not a call of a
    function declared `pure` or `const`, nor a statement expression
    that is only an expression without one (`(({ 0; }), p)` is 8; not
    `({ static int s; 0; })`, above), and a store to a bit-field is not
    moved out (`p + (s.f = 1)` is 8). The address of an element of a
    pointer whose index has or may have such a side effect or is a comma
    expression, or whose pointer is a comma expression, is the pointer
    plus the index (`*(char *)&(0, a)[0]` is 1, `*(char *)&q[(i++, 0)]`
    1); the address of another element of a pointer (`&(p++)[i]` is 8)
    and of an element of an array (`*(char *)&a[(i++, 0)]` is 8) is the
    element's. An offset that is a comma expression without side effects
    GCC moves out of the addition too (`p + (i, 0)` is `(i, p + 0)`), which
    the frontend follows for the value of an object or a call stepped
    without a conversion below (`*(char *)(p + (i, 1))` is 8) and for an
    address constant stepped by constants (1: `*(char *)(&x + (i, 0))` for
    a static `x`, `*(char *)(a + (i, 1))` for a static array; the offset a
    comma expression, converted or not, or one plus or minus a constant,
    `(i, 0) + 1`, but not `1 + (i, 0)`, `(i, 1) * 2` or `-(i, 1)`, which
    GCC leaves in the offset: 8 for `long x`), and refuses otherwise
    (`*(char *)(la + (i, 0))` is 8 for an automatic array; #462).
    A run of additions with such an offset never cancels
    (`p + (i++, 0) + i - i` is 1). Other side effects of an offset (`p + i++`, `p + (i +=
    0)`, a call, `p + i++ * 0`) leave the addition as it is, and the
    addition keeps `*P` from being `X` (`*(&g + (i++, 0))` and `*(&g + (i,
    0))` are 8);
  - any other expression: the alignment of its type, with that of an
    aligned type (`Quals.align`, *Aligned types*) where GCC gives the
    value one. With `typedef long L16 __attribute__((aligned(16)))` and
    `L16 t`: a read has the object's type as written (`(0, t)` and, for
    `L16 *p`, `(0, *p)` are 16, but `(0, a)` is 8 for `long a
    __attribute__((aligned(16)))`); `+`, `-` and `~` have that of the operand,
    promoted (`-t` is 16, `-s` is 4 for a `short` typedef `S16 s`); a
    comma expression, that of its right operand; an assignment, compound
    assignment, increment or decrement, that of the object assigned (`t =
    1` and `t++` are 16, `g = t` is 8 for `long g`); a shift, that of its
    left operand, promoted; a pointer addition, that of the pointer; a
    statement expression, that of its value; a call, the result type the
    function was declared with; `va_arg`, the type named; the read of a
    named constant, the object's type (but not the read of its member).
    A builtin's value has the builtin's type (`__builtin_expect (t, 0)`
    is 8). A cast (`(L16) g` is 8), a
    comparison, a logical operator, a compound literal (`(L16){0}` is an
    lvalue of an aligned type: 16) and a string literal (1) have their
    types'.

  Where the AST does not determine GCC's value, the query is rejected,
  with `unsupported.alignof-expr` (`profile.alignof-expr` under the
  profile, `docs/INTERFACE.md`): for an indirection whose readings give
  different values, when `P` reaches the address of an object of the
  type of `*P` through a cast (GCC folds `*(long *)&x` to `x` only when
  the cast names the type with the typedef names of `x`'s declaration,
  which the AST records only in part (*Typedef names*): 16 or 8 for `long x
  __attribute__((aligned(16)))`), when an offset is not an integer
  constant expression and is not the value of an object (GCC folds `i &
  0` and `i ? 1 : 1` to constants, not `0 * i`) or two such offsets may
  cancel (`+ i - i`), when constant additions merged across a conversion
  cancel part of the way (GCC merges them from the bottom up, and what is
  left above the conversion stays there: `*(char *)((const long *)(p - 1)
  + 1 - 8)` is 1 for `long *p`; #462), or when the remaining pointer is one the rule above
  does not cover (a conditional expression: `*(char *)(c ? p : 0)` is 1,
  `*(char *)(c ? p : p)` 8), or is an assignment of a value the frontend
  cannot tell GCC folds to a constant or not (`p = &x + i - i` and `p =
  (long *) (i & 0)`, which it folds, `p = &a[i]`, which it does not, and
  the read of a `const` object, which it folds at `-O1` and up only); for an
  arithmetic or conditional expression with an operand that may have an
  aligned type, whose value GCC gives that type only when it finds the
  operands' types, after the promotions, the same type node (`t + 1`, `t
  + u` for `L16 u` and `c ? t : t` are 16, `t + 1L`, `t + m` for an `M16
  m` with `M16` another such typedef, and `c ? t : 1L` are 8; `j + 1` is
  4 for an aligned `int` typedef `I16 j`, and `i + j` 16 for `int i`),
  when the readings give different values, or an offset has side effects
  under an operator GCC folds them through in ways the frontend does not
  follow (`p + ((i++, 0) + 1)` and `p + ((i = 0) + 0)` are 1, `p + (1 + (i++,
  0))` and `p + (i++ & 1)` are 8; #458); and for a call of a function
  declared with an aligned result type, whose alignment the function type
  does not keep, through a typedef name of function type (`F f;`) or
  through a pointer of a type compatible with such a function's (a call
  that names the function, `f ()` or `(f) ()`, whose declarations write
  their function declarators, has the alignment GCC keeps, #548: for a
  function with external linkage, that of the first declaration of the
  chain the visible one composes with, `L16 f (void); long f (void);`
  giving 16, the other order 8, a block-scope one no longer visible
  giving a later one nothing; for one with internal linkage, the latest
  declaration's, `static L16 f (void); static long f (void);` giving 8;
  also with `aligned` at the start of a parenthesised declarator, `int
  (__attribute__((aligned (32))) f (void));` giving 32). The
  value is an `alignofType` node when it is the alignment of the
  operand's type, otherwise an `intConst`, but for an operand with a
  size expression the node marks (`erasedVM`), which an `intConst` could
  not carry: its value is then an `alignofType` node whose operand is the
  operand's type with that alignment (`Quals.align`, as an aligned typedef
  of the type would give it: `__alignof__ (*(char *)(long (*)[n])p)` is
  an `alignofType` of `char` aligned to 8), and the operand is refused
  when the alignment is less than its type's, is a function's or is that
  of an incomplete type, a flexible array member's
  (`unsupported.alignof-erased-vm`: `__alignof__ (_Generic ((int
  (*)[n])0, default: s.m))` for a member `m` of a packed structure;
  #447). Both nodes
  are integer constant expressions, folded wherever one is required (array
  sizes, `case` labels, static initialisers, which hold their values).
  `sizeof` of a variable length array type is `vlaSizeof operand size`
  (*Variably modified types*); `size` is the run-time size expression.
- The bit builtins (`bswap`, `clz`, `ctz`, `popcount`) of an integer
  constant expression operand are integer constant expressions, folded
  wherever one is required, except `clz` and `ctz` of 0, whose result is
  undefined (GCC folds them; the frontend reports a non-constant
  expression). `overflowP` is folded when `a` and `b` are constant (see
  *Builtins*).
- `builtin b args`, `vaArg ap`, `compoundLit name init` (a block-scope
  compound literal: the automatic object `name` of the enclosing block,
  initialised each time the literal is evaluated; an lvalue),
  `stmtExpr locals body value` (GNU; the value of the last expression
  statement, or `void`; always an rvalue: an lvalue's value, converted,
  C11 6.3.2.1p2–4, so a volatile object is read once, an atomic one
  loaded, and a bit-field's value promotes as the field's does). As in
  GCC 14, the value is that of the last item of the body that is not a
  null statement, a pragma, a static assertion or a declaration that
  makes no statement (`({ x;; })` and `({ x; typedef int T; })` are
  `x`'s; one that makes a statement declares an object without linkage,
  automatic or static, a typedef name of a variably modified type, or,
  without declarators, has specifiers that evaluate something,
  `__typeof__ (int[n])` or `__typeof__ (a)` for a variable length array
  `a`; a null statement with a `fallthrough` attribute or a GNU `assume`
  one, `__attribute__((fallthrough));`, `[[gnu::assume(e)]];`, is not one
  either, and leaves a statement expression that ends with it, null
  statements or declarations aside, `void`: `({ 1L;
  __attribute__((fallthrough)); })` has size 1, `({ 1L; [[]]; })` and `({
  1L; __attribute__((hot)); })` 8, #457; a typedef name of another type, a tag, a function or an object
  with linkage makes none; one without declarators with a `typeof` of
  another variably modified expression, of which GCC makes a statement or
  not by the expression's form, `__typeof__ (*p)` and `__typeof__ (&a)`,
  is refused there, `unsupported.stmt-expr-trailing-typeof`; #447;
  a `void` one followed by such items is an expression statement, and
  the statement expression has no value, unless it may make a temporary,
  a structure or union that is not an lvalue),
  and a statement expression whose body is only that expression statement
  (such items aside, and declarations that declare and evaluate nothing,
  `({ x; int; })`) is the lvalue GCC folds the expression to (the
  expression itself if it is an lvalue, and through a cast to its own
  type, a `+` that does not promote, a comma expression whose left operand
  has no side effects, and so, in the scope of `#pragma STDC FENV_ACCESS
  ON`, no floating-point operation, and a conditional expression whose
  condition is an integer constant expression, with its conversions
  applied: `({ (unsigned char)256 ? a : b; })` is `b`, `({ !0 ? a : b;
  })`, `({ sizeof (int) ? a : b; })` and `({ (int)0.5 ? b : a; })` are
  `a`, #447; not one whose evaluation overflows, `(2147483647 + 1) ? a :
  b`, which is evaluated at run time, where the overflow is undefined),
  when that lvalue is not of array or function type,
  not qualified or atomic (for a bit-field: the structure or union it is a
  member of; a complex object or part of one may be qualified; an `asm`
  output or memory operand may be qualified, not atomic), and the
  expression has no compound literal (even one that is not evaluated) and
  declares no type or enumeration constant, other than in a statement
  expression in it (`({ x; }) = 1`, `&({ x; })`, `({ s; }).a = 1`,
  `({ s.f; }) = 1`, `({ (int)x; }) = 1`): the elaborator gives the lvalue
  itself, with no `stmtExpr` node (an incomplete type is an error, as for
  a value). When a `sizeof` or `_Alignof` marked `erasedVM` would be
  folded away (*Variably modified types*), the statement expression is
  instead kept as a value, which keeps the marked node (`({ (sizeof (int
  (*)[++n]), x); })` reads `x` and does not increment `n`, as in GCC),
  and so is one that is such a statement expression folded (`({ (0, ({
  (sizeof (int (*)[++n]), x); })); })`): a use of it that needs the
  lvalue (an assignment, an increment or decrement, `&`, an `asm` output
  or memory input, through members and `__real__` and `__imag__`) is
  refused, `unsupported.stmt-expr-lvalue-erased-vm`, as is one of a
  structure or union type, whatever its use (a value's array member
  would be a temporary's); in a static initialiser, which keeps no
  marker, it is the lvalue (`static int *p = &({ (sizeof (int
  (*)[++n]), g); });` is `&g`; #447). `sizeof`, `typeof` and `__auto_type` of such a bit-field take
  the field's value (*Bit-fields*), as of `(0, s.f)`, and `__alignof__` of
  such a statement expression is its type's alignment.
- `labelAddr function label`: `&&label` (GNU; *Labels as values*).

### Complex arithmetic

Complex values follow C11 6.3.1.6–6.3.1.8 and Annex G as GCC applies it by
default (`-O0`, no `-ffast-math`, `-fcx-fortran-rules` or
`-fcx-limited-range`).

**Conversions.** A real or integer value converts to a complex type with
an imaginary part of `+0` (the integer first converts to the real type);
a complex value converts to a real or integer type by discarding the
imaginary part and converting the real part (6.3.1.7), to `_Bool` by
being nonzero when either part is (`toBool`, 6.3.1.2; a NaN part is
nonzero), and to another complex type part by part (6.3.1.6). The usual
arithmetic conversions (`usualArith`) work on the *domain* separately:
the common real type of the operands' real types (a complex operand
contributes its corresponding real type) is computed as for real operands,
and each operand converts to the type of that real type in its own
domain: a complex operand to the complex type, a real or integer operand
to the real type (6.3.1.8p1). So `f + dz` (`float`, `double _Complex`)
converts `f` to `double`, `fz + d` converts `fz` to `double _Complex`,
and `i * fz` (`int`) converts `i` to `float`.

**Arithmetic.** `arith op complexFloat|complexDouble a b`, with `op` one of
`add`, `sub`, `mul` and `div`, has the complex type `T` of `kind` (`float
_Complex` or `double _Complex`); each operand has type `T` or its
corresponding real type `R`, and at least one has type `T`. A real operand
takes part as a real value, not as a complex value with a zero imaginary
part, as GCC computes (Annex G.5.1): with `x` real and `z = a + bi`,

| expression | real part | imaginary part |
|---|---|---|
| `x + z`, `z + x` | `x + a`, `a + x` | `b` |
| `x - z`, `z - x` | `x - a`, `a - x` | `-b`, `b` |
| `x * z`, `z * x` | `x * a`, `a * x` | `x * b`, `b * x` |
| `z / x` | `a / x` | `b / x` |
| `x / z` | as `(x + 0i) / z` | |

each in `R`'s format. `z * w` and `z / w` with two complex operands, and
`x / z`, use GCC's algorithms, including its handling of infinities and
NaNs (`docs/INTERP.md`, *Complex multiplication and division*), which
differ between the targets for `double _Complex` division. Addition and
subtraction of two complex values are part by part. `unary neg kind e` with
a complex kind negates both parts; `~` on a complex value (GCC's
conjugation) is not supported (`unsupported.complex`). `++` and `--` on a
complex lvalue are rejected (a C constraint, 6.5.2.4p1, 6.5.3.1p1; GCC
accepts them as an extension; `unsupported.complex`).

`cmp eq|ne complexFloat|complexDouble a b`: both operands have the complex
type (a real operand is converted, `usualArith`), and they are equal when
both parts are equal. The ordered comparisons, `%`, shifts and the bitwise
operators are rejected on complex operands (`expr.type`).

`compoundAssign op kind lhs rhs computeType toCompute fromCompute` with a
complex `kind` is `lhs = lhs op rhs` with the complex rules: the value of
`lhs` converts (`toCompute`, `usualArith`) to `computeType`, which is `T`
when `lhs` has a complex type and `R` when it has a real or integer type;
`rhs` has type `T` or `R`; at least one of them has type `T`; the result,
of type `T`, converts back to the type of `lhs` with `fromCompute`
(`assign`, or `toBool` for `_Bool`). So `y *= z` with `double y` computes
`y * z` as a mixed product and stores its real part. On an atomic `lhs`,
complex or real, the same operation is an `atomicRMW` with `arith op kind
computeType toCompute fromCompute` (*Atomic operations*).

The conditions of `if`, `while`, `do`, `for`, `?:`, `!`, `&&` and `||` may
be complex rvalues: they are true when either part is nonzero. The second
and third operands of `?:` with a complex and a real arithmetic type are
both converted (`usualArith`) to the complex type of their common real
type. A complex value may be a variadic argument; it is not promoted
(6.5.2.2p6 promotes only `float`).

**Constants.** `complexConst re im`, of type `float _Complex` or `double
_Complex`, holds the bit patterns of the two parts. A GNU imaginary
constant (a floating constant with the suffix `i` or `j`, in either case,
before or after `f`/`F`: `2.0i`, `1.0iF`) is the `complexConst` with a
`+0` real part and the constant as its imaginary part, of type `double
_Complex` (`float _Complex` with `f`); with `l`/`L`, or an integer
imaginary constant (`2i`), it is rejected (`unsupported.complex`). The
constant folding of complex operations is described under *Static and
thread storage*; in function bodies, `*` and `/` on two complex constants
(and a real constant divided by a complex one) fold only when the
operands and the result are finite, as GCC does, and each part of the exact
result, rounded to the format's precision with an unbounded exponent range,
is representable in the format (so it is not rounded a second time below
the normal range; the folded part is then the correctly rounded value).
Otherwise the operation stays for run time, including when a part
underflows to zero (black-box tests on 3000 random operations, GCC 13 and
15 agreeing; GCC 11 folds differently). An enclosing constant expression
(`__builtin_complex(__real__(z * w), 0.0)`, `(z * w) * v`) is not folded
around an operation left for run time, nor around a signed overflow in
its operands.

**Parts.** `complexPart imag e` is GNU `__real__ e` (`imag` false) or
`__imag__ e` (`imag` true) of an operand of complex type: the part, of the
corresponding real type with `e`'s qualifiers; an lvalue when `e` is (the
real part is the object at offset 0 of `e`'s object, the imaginary part
the one at offset `sizeof (R)`), so `&__imag__ z` and `__real__ z = 1` are
valid. On an operand of real or integer type, `__real__ e` is `e`
itself (an lvalue when `e` is), and `__imag__ e` is the rvalue
`comma (conv toVoid e) 0`, with `0` of `e`'s unqualified type (not
promoted: `sizeof (__imag__ (char)1)` is 1), as in GCC: `e` is still
evaluated.

**`__builtin_complex(re, im)`** (`Builtin.complex`; `<complex.h>`'s
`CMPLX`, `CMPLXF`): both operands are rvalues of the same real floating
type `R`, `float` or `double` (GCC requires the same type and does not
convert, `expr.type`); the value, of type `R _Complex`, has them as its
parts, without any arithmetic (so `CMPLX(0.0, INFINITY)` is exact, unlike
`0.0 + INFINITY * I`).

### The floating-point environment

`#pragma STDC FENV_ACCESS ON` (C11 7.6.1, F.8) tells the implementation
that the program may test the floating-point exception flags or run under
a rounding mode other than to nearest. The frontend accepts `ON`, `OFF` and
`DEFAULT` (which is `OFF`) where C allows the pragma: at file scope,
outside external declarations, where it lasts to the end of the translation
unit or to the next `FENV_ACCESS` pragma; and at the start of a compound
statement (or a GNU statement expression), before its declarations and
statements (other pragmas may come first), where it lasts to the end of the
compound statement or to the next `FENV_ACCESS` pragma at its start. A
function body takes the state of the file's pragmas before the definition;
its parameters' size expressions are in that scope. Anywhere else the
behaviour is undefined (7.6.1p2), and the frontend reports
`pragma.fenv-access-placement` (inside a statement that is not a compound
statement, the parser reports it and drops the pragma); an on-off switch
other than `ON`, `OFF` or `DEFAULT` is `pragma.stdc-malformed`. C23's
`FENV_ROUND FE_TONEAREST` (a constant mode, which `FENV_ACCESS ON` would
have to combine with the dynamic one) together with `FENV_ACCESS ON` is
`unsupported.pragma`, in either order. The pragma itself is kept where it
was written, as any other (*Pragmas*): a `Stmt.pragma` at the start of its
compound statement, or in `Program.pragmas`; its effect is in the flags.

**The flag.** In the scope of `ON`, every floating-point operation has the
`fenvAccess` flag; nothing else has it. The floating-point operations are:

- `arith` and `cmp` of a floating kind (`float`, `double`, `longDouble`,
  `complexFloat`, `complexDouble`), and `compoundAssign` and `incDec` of
  one (the flag covers the operation and both conversions), and likewise
  the `arith` operation of an `atomicRMW` (*Atomic operations*: the flag is
  the operation's `fenvAccess` member);
- a value conversion (`usualArith`, `defaultArgPromotion`, `assign`, `cast`,
  `toBool`) between different types at least one of which is real
  floating or complex, but for a floating constant converted to an integer
  type, which is converted at translation time like an integer constant
  expression (6.6p6, F.8.4);
- `builtin sqrt` and `builtin (elementwise op)`;
- the conversion of a K&R parameter's promoted argument (`double`) to its
  declared type (`float`) at entry (`FunctionBody.knr`): the flag is the
  parameter's `fenvAccess` member (`Param.fenvAccess`), set when the
  definition is in the scope.

Negation (`unary neg`), `complexPart`, and the tests of a floating value
for zero by `logNot`, `logAnd`, `logOr`, `cond` and the conditions of
statements are not operations with the flag: negation is exact and raises
nothing, and a test for zero raises only invalid, for a signalling NaN.

An operation with the flag rounds in the dynamic rounding mode (the one
`fesetround` sets), raises the exception flags IEEE 754 gives it, and is
neither constant-folded nor moved across another such operation or a call:
the elaborator folds nothing in the scope (not even a complex `*` or `/` of
constants, *Complex arithmetic*), and its integer constant expressions
(array sizes, `case` labels, enumerators) and static initialisers, which
C evaluates at translation time, are evaluated rounding to nearest
(F.8.2, F.8.4), without the flag: a block-scope `static double x = 1.0 /
3.0;` in the scope holds the value rounded to nearest. An operation without
the flag may be folded or moved, and runs in the default mode: if it runs
under another mode, the behaviour is undefined (7.6.1p2), and if a flag
test depends on it, the result is unspecified.

**`--emit=c`.** GCC ignores `#pragma STDC FENV_ACCESS` (with a warning
under `-Wunknown-pragmas`); its `-frounding-math` alone is not enough:
GCC still folds conversions of constants and operations on constants whose
result is exact (`1.0 - 1.0`, `-0.0` rounding downwards), and its
optimisers (`-O1` and up) move and remove operations across calls of
`fesetround` and `fetestexcept`. So the output:

- compiles each function definition with operations with the flag with
  `-frounding-math` and without optimisation: `#pragma GCC push_options`,
  `#pragma GCC optimize ("O0", "rounding-math")` before it and `#pragma GCC
  pop_options` after it;
- does not print the `FENV_ACCESS` pragmas where they were written
  (`Pragma.EmitKind.fromFlags`), but writes them again from the flags (so
  that the output elaborates to the same flags, and is a fixed point, each
  pragma printed once): a definition whose parameters' size expressions
  (or K&R parameters' conversions) have the flag, or, without
  floating-point operations there, whose body's own operations have it, is
  between `#pragma STDC FENV_ACCESS ON` and `#pragma STDC FENV_ACCESS OFF`
  at file scope (but for one in the scope of a file-scope `#pragma STDC
  FENV_ROUND FE_TONEAREST`, where `FENV_ACCESS ON` may not be: its body's
  pragma sets the state); a body, block or statement expression whose own
  operations (not those of the blocks, statement expressions and bodies of
  selection and iteration statements in it, which the output prints as
  blocks) have the flag, or are floating-point operations without it, when
  the enclosing scope's are not, begins with `_Pragma("STDC FENV_ACCESS
  ON")` (or `OFF`), which the output prints with the other `STDC` pragmas
  the block begins with, before its declarations: `ON` after them (so that
  a `FENV_ROUND FE_DYNAMIC` there, as in the bodies of the `<math.h>`
  helpers, still precedes it), `OFF` before them (so that it precedes a
  `FENV_ROUND FE_TONEAREST`, which may not be in the scope of `ON`); a block with no floating-point operation of its own
  takes the enclosing state. GCC's `-Wunknown-pragmas` is disabled for the
  file. Read back, the output has these GCC pragmas among its file-scope
  pragmas; in a program with flags, a file-scope pragma with the text of
  one of them is not printed where it was read either (`pragmaFromFlags`),
  so that the output is a fixed point. (A K&R parameter's conversion is printed as an assignment at the
  start of the body, in the body's state: of a definition in the scope of
  `ON` whose body begins with `#pragma STDC FENV_ACCESS OFF`, the output
  loses that conversion's flag, a known limit.);
- prints an operand of an operation with the flag that is a constant
  expression (a floating or complex constant, an integer of magnitude at
  least 2^24, which a conversion may round, or any other arithmetic
  constant expression without reads, calls or operations with the flag,
  such as `-0.1` or `9007199254740992LL + 1`), and a NaN that the printer
  otherwise writes as a division (*Floating constants*) anywhere in the
  scope, as a read of an internal `static const volatile` object
  initialised with its value, `__lcf_fenv`, which GCC does not fold: at
  file scope, or, in an inline definition (and with file-scope `asm`), in
  the body (but for those of its parameters' declarators, at file scope);
- prints an operation with the flag whose value is discarded (an
  expression statement, the operand of a cast to `void`, the left operand
  of a comma, the third clause of a `for`) or used by an operation GCC may
  fold without evaluating it (anything but an operation with the flag, an
  assignment, a call, a builtin, an atomic operation, a conversion, a
  negation, an arm of a conditional or the right operand of a comma, which
  pass the use on), such as `(int)(a / b) * 0` or `a < b || 1`, as `({
  volatile T __lcf_fenv_rN; __lcf_fenv_rN = x; __lcf_fenv_rN; })`, which GCC
  evaluates; in a parameter's declarator, where a statement expression is
  not allowed, as an assignment to an internal thread-local `volatile`
  object of its type, one per operation, `(__lcf_fenv_sN = x)`, which GCC
  evaluates too (one per operation, so that two operations in unsequenced
  operands do not write one object unsequenced, declared with the
  definition that uses it; thread-local, so that calls in several threads
  do not race on it; nothing reads it).

The output then computes what the program does, in every mode, at every
optimisation level (tests/interp/progs/fenv_round.c and fenv_flags.c, whose
originals GCC compiles with `-frounding-math`, run it at `-O0`;
tests/cli/run.sh, with constant operands, also at `-O2`). The original
compiled by GCC does not, whatever its options, unless it avoids constant
operands and optimisation.

**The interpreter** models the dynamic rounding mode and the five
exception flags (`docs/INTERP.md`, *The floating-point environment*).

### Atomic operations

Atomic operations are explicit nodes, each with its memory order(s)
(`MemOrder`: `relaxed`, `consume`, `acquire`, `release`, `acqRel`,
`seqCst`). The object `obj` is an lvalue (not a bit-field) of a lock-free
object type, atomic or not; its access size is the size of its type. The
other operands are rvalues of the object's non-atomic type unless stated.

- `atomicLoad obj order buffer`: the value, of the non-atomic type. `order`
  is not `release` or `acqRel`.
- `atomicStore obj val order buffer`: `order` is not `consume`, `acquire`
  or `acqRel`. The type is `void` (the builtins) or the non-atomic type,
  the stored value (assignment).
- `atomicExchange obj val order buffer`: stores `val`; the value is the
  old value.
- `atomicRMW op obj val fetchOld order`: replaces the value `x` by
  `x op val` and gives the old value (`fetchOld`) or the new one. `op` is
  `arith o kind computeType toCompute fromCompute fenvAccess` (as
  `compoundAssign`: `x` is converted to `computeType` by `toCompute`,
  combined with `val`, which already has `computeType` or, for shifts, its
  promoted type, and converted back by `fromCompute`; `fenvAccess` is the
  flag of *The floating-point environment*), `nand kind computeType toCompute
  fromCompute` (`~(x & val)`), `ptrAdd elemSize subtract address` (on a
  pointer object, `val` a promoted integer; `address` is optional, false
  when absent: without it, `+=`, `-=`, `++` and `--` on an `_Atomic`
  pointer, pointer arithmetic by `val` times `elemSize`, as
  `ptrCompoundAssign`: undefined out of the object or subarray (C11
  6.5.16.2p3, 6.5.6p8); with it, the fetch builtins, on the address:
  `(T)((uintptr_t)x ± (uintptr_t)val * elemSize)`, wrapping, never
  undefined, from a null pointer or out of the object's array too, the
  result being the integer address converted to `T`, which designates an
  object if the address lies in one, as for `intToPointer`. GCC computes
  its `__atomic` and `__sync` fetch builtins so (`elemSize` 1: they do not
  scale; `atomic_fetch_add` and the like of GCC's `<stdatomic.h>` are
  them), and C11 7.17.7.5p3 gives the `atomic_fetch` operations on
  pointers no undefined behaviour; Clang's `__c11_atomic_fetch_add` and
  `_sub` scale), or
  `intPtrAdd elemSize fromCompute` (on an integer object and a pointer
  `val`, as `intPtrAddAssign`: `val + x * elemSize`, converted back by
  `fromCompute`).
- `atomicCompareExchange obj expected desired weak success failure buffer
  writeBack`: `expected` is an lvalue of the non-atomic type. If the object
  holds the value of `expected` (compared as bytes), `desired` is stored,
  with order `success`; otherwise the object's value is stored into
  `expected`, with order `failure`. A `weak` one may fail spuriously. The
  value is `_Bool`, whether the exchange happened. With `writeBack` (JSON:
  an optional member, `false` when absent; `__sync_val_compare_and_swap`,
  *Builtins*), the object's old value is stored into `expected` when the
  exchange happens too, so that `expected` then holds the value read from
  the object, with that value's own provenance, which may differ from the
  provenance of `expected`'s equal value (two pointers with the same
  address compare equal, C11 6.5.9p6); the checker requires an object of
  integer or pointer type, `seqCst` orders, and no `buffer`, as
  `__sync_val_compare_and_swap` has. `failure` is not `release` or `acqRel` and
  no stronger than `success` (ranked `relaxed` < `consume` = `acquire` <
  `release` < `acqRel` < `seqCst`, as GCC ranks them; C11 7.17.7.4p2).
- `atomicFence order`, `atomicSignalFence order`: `void`.

`buffer` (JSON: an optional member, `false` when absent) marks the forms
of GCC's generic builtins (*Builtins*), which copy *bytes*: the object's
bytes, and those of the buffers, are copied whatever they hold, as
`memcpy` would, indeterminate bytes, a `_Bool`'s bytes other than 0 and 1
(C11 6.2.6.1p5) and padding included, where a typed access would read no
value. With `buffer`, the value operand of `atomicStore` and
`atomicExchange` and the `desired` of `atomicCompareExchange` is the
lvalue conversion (`conv lvalue`) of the buffer, not a bit-field (the
checker requires it), whose bytes are stored; `expected` is compared and
written as bytes; and the value of `atomicLoad` and `atomicExchange`, the
right operand of the assignment to the result buffer (`*r = node`), is
the object's bytes, which the assignment copies. Without it, the
operations read and write values of the non-atomic type. The checker
requires these shapes: a buffer load or exchange only as the right
operand of an assignment whose value is discarded, `(void)(*r = node)`,
and a buffer store of type `void` (`Check.bufferFormsS`), so that no
operator takes the bytes as a value. Neither the object of an atomic node,
the `expected` object of a compare-exchange, nor a buffer is an explicit
register variable (`LocalVar.asmRegister`): the builtins take their
addresses.

**Plain operators on atomic objects** are sequentially consistent atomic
operations (6.5.2.4p2, 6.5.16.1p2, 6.5.16.2p3): reading is `atomicLoad`,
`x = v` is a valued `atomicStore`, `x op= v` an `atomicRMW` with the
operation's `arith` (or `ptrAdd` for `+=`/`-=` on a pointer, `intPtrAdd`
for `+=` of a pointer to an integer) giving the new
value, and `++`/`--` an `atomicRMW` adding or subtracting 1 (old value for
the postfix forms). The `arith` of a complex compound assignment has a
complex `kind`, as `compoundAssign`'s (*Complex arithmetic*), whether the
object is complex (`_Atomic double _Complex z; z *= w;`) or real
(`_Atomic double x; x += 2.0i;`, which stores the real part). Member access in an atomic structure or union is
undefined (6.5.2.3p5) and rejected (`unsupported.atomic-member`).

**Objects that are not lock-free** are accessed by calls of the generic
`libatomic` functions, which the frontend declares (as external functions
with no definition, listed in `functions`) on first use (a later
declaration of the same name, with a compatible type, declares that
function, as for the libc builtins, *Builtins*; an `asm` label on a
declaration of one of these names, before or after, is not supported:
`unsupported.libatomic-name`, #389):

```c
void  __atomic_load(size_t size, void *obj, void *ret, int order);
void  __atomic_store(size_t size, void *obj, void *val, int order);
void  __atomic_exchange(size_t size, void *obj, void *val, void *ret, int order);
_Bool __atomic_compare_exchange(size_t size, void *obj, void *expected, void *desired,
                                int success, int failure);
_Bool __atomic_is_lock_free(size_t size, void *obj);
```

The orders are the `__ATOMIC_*` values 0 to 5. Reading such an object `x`
is `(__atomic_load(n, &x, &tmp, 5), tmp)`, where `tmp` is a fresh automatic
object of the non-atomic type (named `__atomic_tmp.N`, a local of the
function, with no `init`), and `x = v` is
`(__atomic_store(n, &x, &lit, 5), lit)`, where `lit` is a compound literal
(`__atomic_val.N`) initialised with `v`, so that `&x` and `v` are evaluated
unsequenced, as call arguments. A read-modify-write of such an object
(compound assignment, `++` and `--`, and the fetch builtins below) with
order `o` is a compare-exchange loop in a statement expression, with
temporaries `p`, `val`, `old` and `new` (`__atomic_tmp.N`):

```c
({ __atomic_load(n, (void *)(p = &x), &old, ((void)(val = v), o'));
   do { new = old; new op= val; }
   while (!__atomic_compare_exchange(n, (void *)p, &old, &new, o, o'));
   old_or_new; })
```

where `o'` is `o` without its release part (`relaxed` for `release`,
`acquire` for `acqRel`). An order known only at run time (of the fetch
builtins) is passed on: it is computed once, into a temporary `ord` set
in the first call's order argument (`((void)(val = v), (void)(ord =
order), ord == 3 ? 0 : ord == 4 ? 2 : ord)`), the compare-exchange's
success order is `ord`, and `o'` is that conditional. The address and the operand are each evaluated
once, unsequenced with each other as the operands of the operation are;
`p` is `&x` itself when `x` is a named object, and `val` is `v` itself
when it is a constant. The result is `old` (the value replaced) for the
postfix forms and the fetch-then-operate builtins, `new` otherwise. The
update is the non-atomic node of the operation on `new`:
`compoundAssign` with the `atomicRMW`'s `arith` fields, `new = fromCompute
(~(toCompute new & val))` for nand, `intPtrAddAssign` for `intPtrAdd`,
and, on a pointer, as the `ptrAdd` node computes: with `address`, on the
address, `new = (T)((size_t)new ± (size_t)val * elemSize)`
(`pointerToInt`, `arith` in `size_t` and `intToPointer`; no pointer
arithmetic, so no undefined behaviour from it: from a null pointer too),
and without it `ptrCompoundAssign` (or, for a pointer to a variable
length array, `ptrAdd` of `char *` by the byte offset), pointer
arithmetic.
GCC calls `libatomic`'s sized functions here (`__atomic_fetch_add_16`, or
loops through `__atomic_load_16` and `__atomic_compare_exchange_16`); the
loop through the generic functions is the same operation. (For the
`__sync` builtins on a 16-byte object GCC 13 and 15 call
`__sync_fetch_and_add_16` and the like, which `libatomic` does not define,
so such a program does not link with them; GCC 11 inlines `cmpxchg16b`.) On both targets the
lock-free sizes are 1, 2, 4 and 8, so `__int128` and structures of other
sizes are not lock-free; neither is an object reached through a member of
a packed structure, which may be less aligned than its type.

At file scope there is nowhere to put the temporaries, and an
operation there is either not evaluated (an operand of `sizeof`, `typeof`
or `__alignof__`, or a `_Generic` controlling expression, of which only
the type is kept) or part of an initializer or constant expression, which
it would make not constant. So there an operation on an object that is
not lock-free is elaborated as the node of a lock-free object (`x = v` as
`atomicStore`, a read as `conv lvalue`, and so on), which never reaches
the output: `sizeof(a = b)` with a large `_Atomic` structure `a` is
accepted, as in GCC, and `struct big c = (a = b);` is rejected as not
constant (`init.not-constant`), as GCC rejects it. In a parameter
declarator, whose size expressions a definition evaluates on entry
before its function exists, an operation that needs a temporary (a
`libatomic` call, an order with side effects, a `__sync`
compare-and-swap) is not supported (`unsupported.atomic-param-bound`):
`int f(int b[__atomic_load_n(&a, o--)])`. The lock-free nodes, which need
none, are.

**Builtins.** GCC's `__atomic_*` and `__sync_*` builtins, Clang's
`__c11_atomic_*` builtins, and so the `<stdatomic.h>` generic functions
(which GCC's header defines with the first and Clang's with the second)
become these nodes:

| builtin | node |
|---|---|
| `__atomic_load_n(p, mo)` | `atomicLoad (*p) mo` |
| `__atomic_store_n(p, v, mo)` | `atomicStore (*p) v mo`, `void` |
| `__atomic_exchange_n(p, v, mo)` | `atomicExchange (*p) v mo` |
| `__atomic_compare_exchange_n(p, e, d, w, s, f)` | `atomicCompareExchange (*p) (*e) d w s f` |
| `__atomic_load(p, r, mo)` | `(void)(*r = atomicLoad (*p) mo buffer)` |
| `__atomic_store(p, v, mo)` | `atomicStore (*p) (*v) mo buffer` |
| `__atomic_exchange(p, v, r, mo)` | `(void)(*r = atomicExchange (*p) (*v) mo buffer)` |
| `__atomic_compare_exchange(p, e, d, w, s, f)` | `atomicCompareExchange (*p) (*e) (*d) w s f buffer` |
| `__atomic_fetch_OP(p, v, mo)`, `__atomic_OP_fetch(p, v, mo)` | `atomicRMW` with `fetchOld` true or false |
| `__atomic_test_and_set(p, mo)` | `(_Bool) atomicExchange (*(unsigned char *)p) 1 mo`, the object `volatile unsigned char` when `*p` is `volatile`, an `atomic_flag` (an object of structure type) or `void`: the standard `atomic_flag` operations, which GCC's `<stdatomic.h>` maps to these builtins, access their flag through a `volatile atomic_flag *` parameter (C11 7.17.8.1, 7.17.8.2), and a `void *` argument may hide a volatile flag |
| `__atomic_clear(p, mo)` | `atomicStore (*(unsigned char *)p) 0 mo`, as for `__atomic_test_and_set`; on an object of structure type (an `atomic_flag`: `atomic_flag_clear_explicit`, which GCC's `<stdatomic.h>` maps to it, and for which C11 7.17.8.2p2 allows it), `mo` `consume` is taken as `seqCst`, as GCC does, with a warning (`atomic.clear-consume`); on a `_Bool` or `char` object, the GNU builtin's, it is invalid (`atomic.invalid-order`) |
| `__atomic_thread_fence(mo)`, `__atomic_signal_fence(mo)` | `atomicFence mo`, `atomicSignalFence mo` |
| `__atomic_always_lock_free(n, p)` | a `_Bool` constant (`p` is not evaluated, as in GCC) |
| `__atomic_is_lock_free(n, p)` | when always lock-free, the constant 1, or `((void)p, 1)`, not a constant, where GCC evaluates `p` (below) and it has side effects; else a call of `__atomic_is_lock_free` |
| `__sync_fetch_and_OP(p, v)`, `__sync_OP_and_fetch(p, v)` | `atomicRMW`, `seqCst` |
| `__sync_bool_compare_and_swap(p, o, n)` | `atomicCompareExchange (*p) lit n false seqCst seqCst`, with `lit` a compound literal (`__atomic_val.N`) initialised with `o` (an operand, unsequenced with the others) |
| `__sync_val_compare_and_swap(p, o, n)` | the same with `writeBack`, then `lit`'s value: the object's old value, also on success (with that value's provenance, not `o`'s). On an object that is not lock-free, where the generic compare-exchange writes nothing on success, a load and then a compare-exchange loop that reads the object: `(void)(((void)(p' = p), 0) + ((void)(e = o), 0) + ((void)(d = n), 0)), ({ __atomic_load(size, p', &v, 5); while (v == e && !__atomic_compare_exchange(size, p', &v, &d, 5, 5)); v; })` (the operands are evaluated before the statement expression, in the enclosing expression's scope), with the temporaries `__atomic_tmp.N` (a constant operand is not bound; a constant `n` is stored into `d`), so that the result is the value read from the object |
| `__sync_lock_test_and_set(p, v)` | `atomicExchange (*p) v acquire` |
| `__sync_lock_release(p)` | `atomicStore (*p) 0 release` |
| `__sync_synchronize()` | `atomicFence seqCst` |
| `__c11_atomic_load(p, mo)`, `_store`, `_exchange`, `_compare_exchange_strong`, `_compare_exchange_weak`, `_fetch_OP`, `_thread_fence`, `_signal_fence` | as the `__atomic` forms, on a pointer to an `_Atomic` object, with values converted as by assignment; `fetch_add` and `fetch_sub` on a pointer scale by the pointee's size (`ptrAdd size`) |
| `__c11_atomic_init(p, v)` | `atomicStore (*p) v relaxed` |
| `__c11_atomic_is_lock_free(n)` | 1 for a lock-free size, else a call of `__atomic_is_lock_free(n, 0)` |

A folded `__atomic_is_lock_free` evaluates its pointer argument where
GCC does (observed with GCC 11, 13 and 15), and not otherwise: when it is
a comma expression, through casts and conversions, the operands of a
pointer addition and `&*`, and the operands of a conditional expression,
or a conditional expression whose operands are both a variable, an array
or a null pointer constant. So `__atomic_is_lock_free(4, (++side, p++))`
and `(4, p + (i++, 1))` evaluate all of their argument, and
`__atomic_is_lock_free(4, p++)`, `(4, f())`, `(4, &a[i++])` and
`(4, c ? p++ : p)` none of it. C11 7.1.4p1 would have the standard
`atomic_is_lock_free` evaluate its argument, but GCC's `<stdatomic.h>`
defines it as this builtin, so the two are not told apart: both are as
in GCC. The address of a volatile object (`&x`) is not an access, so
`__atomic_is_lock_free(4, &x)` stays a constant.

`OP` is `add`, `sub`, `and`, `or`, `xor` or `nand`. The `_n` and `__sync`
builtins take objects of integer or pointer type (not `_Bool` for the
arithmetic ones), and convert their value operands to the object's type as
a cast does. An integer read-modify-write computes in the unsigned version
of the object's promoted type (`fetch_add` on `int` uses `unsigned int`,
converting back by `assign`), so it wraps as GCC's does; on a pointer,
`add` and `sub` add *bytes* (`ptrAdd 1`), as in GCC, and the other
operations are not supported. The operand of such a pointer operation has
type `size_t` (an address, `uintptr_t`): an integer operand converted to
it directly, a pointer operand through `pointerToInt`, so that a negative
operand is not an address converted to `long`, which C11 6.3.2.3p6 leaves
undefined (`__atomic_fetch_add(&p, -4, mo)`, with `int *p`, subtracts 4
from the address, as in GCC). The generic builtins (without `_n`) take any
complete object type and pointers to buffers of the same size. They are
the nodes above when the object is lock-free, the orders are constants and
every buffer points to the object's non-atomic type itself (not
`volatile`), with `buffer` set, so that they copy bytes as the builtins do
(a `_Bool` object's included); otherwise they are calls of the `libatomic`
function of the same name, which copies the buffers' bytes (a program
whose own object takes that function's name, through an asm label, is not
supported: `unsupported.libatomic-name`). The other
forms (`_n`, `__sync`, `__c11` and the operators) leave `buffer` unset.
The `_n` and `__sync`
compare-exchange, exchange and store forms on an object that is not
lock-free are calls of the generic functions too, and the
read-modify-write builtins the loop above. A constant memory order must
be from 0 to 5; one that is invalid for the operation is an error
(`atomic.invalid-order`; GCC warns with `-Winvalid-memory-model`), and the
x86 HLE bits are not supported. A load, store, exchange or compare-exchange
(of any form) whose order is known only at run time, or whose object is
not lock-free, is a call of the generic `libatomic` function, with the
order as its argument and values passed in temporaries as above (a weak
compare-exchange is done as a strong one). For the read-modify-write and
flag operations on a lock-free object, and the fences, a non-constant
order is taken as `seqCst`, as GCC does at run time; the loop of a
read-modify-write of an object that is not lock-free passes it to
`libatomic` (above). A non-constant `weak` argument is taken as strong.
Such an order or `weak` argument is still evaluated, reads included (so
that a read unsequenced with a modification by another operand, as in
`__atomic_fetch_add(&x, ++p, p)`, stays undefined, C11 6.5p2), unsequenced
with the other operands, as a call's arguments are (C11 6.5.2.2p10): the
operands are stored in temporaries (`__atomic_tmp.N`), in a sum whose
operands are unsequenced, and the operation reads them (an order it takes
as `seqCst` is evaluated only):

```c
((void)((((void)(t1 = p), 0) + ((void)(t2 = v), 0)) + ((void)(t3 = order), 0)),
 op(*t1, t2, t3))
```

(a `weak` argument, which no operation takes, is a leaf `((void)weak,
0)`; constants are not stored). GCC evaluates a builtin's operands from
the last to the first on x86-64 and from the first to the last on
AArch64; the leaves are in that order for the target, as GCC evaluates
the sum from left to right, so that the `--emit=c` output keeps GCC's
order. A fence has only its order, evaluated before it: `((void)order,
fence)`. The `weak` argument of `__atomic_compare_exchange` on an object
whose size is not 1, 2, 4, 8 or 16 is dropped, side effects included, as
GCC drops it (it calls the generic function, which has no `weak`
parameter); the standard compare-exchange functions have no `weak`
argument.
`va_arg` counts as a side effect (it advances its `va_list`). The operand
of `objectSize` is not evaluated, like that of `sizeof`; the third
operand of `overflowP` is evaluated only for its side effects, and not at
all when it has none (*Builtins*). A constant
order other than 0 to 5 on a fence is not supported
(`unsupported.atomic-order`).

`offsetof`, enumeration constants, `__builtin_types_compatible_p`,
`__builtin_constant_p` and `_Generic` are resolved to constants or to the
selected expression (`__builtin_constant_p` is 1 for an operand GCC 14
folds to a constant where it reads the builtin, at `-O0` or in a constant
expression: the truths and comparisons of addresses it counts are those
of `Elab/ConstantP.lean`, not the wider set a static initialiser folds,
so `__builtin_constant_p(&x == &y)` is 0 for two objects `x` and `y` with
static storage, and `__builtin_constant_p(&x == 0)` is 1 for a defined
object `x` that is not weak, #382; `__builtin_types_compatible_p` compares its types
without their top-level qualifiers and `_Atomic`, nor those of the
elements of an array type at every array level, as GCC 14 does, #352:
`const int[2][3]` and `int[2][3]` are compatible, `const int *` and `int
*` are not); `sizeof` and `_Alignof` are the nodes of *Operators*,
which keep their operand type with the value. String literals are
`stringLit symbol`, lvalues of array type referring to an entry of
`strings`, except where they initialise a character array.
`__func__` (6.4.2.2), and GCC's `__FUNCTION__` and
`__PRETTY_FUNCTION__`, which are the same in C, is a string literal
holding the function's name: one `strings` entry per function that uses
it, with `func` true (`StringData.func`, false for every string literal),
so that each `stringLit` of its symbol is a use of `__func__`.

### Calls the lowering generates

A call of `__atomic_load`, `__atomic_store`, `__atomic_exchange` or
`__atomic_compare_exchange` (`Ast.generatedHelpers`) that the lowering of
an atomic operation makes (*Atomic operations*: an object that is not
lock-free, or an order known only at run time) has `generated` set
(`ExprNode.call`'s last field; #228, decision 58); every other call has
it unset, among them one the program writes of the same symbol, through
the name or an `asm` label (`extern void ld(size_t, void *, void *, int)
__asm__("__atomic_load")`), and the lowering's calls of
`__atomic_is_lock_free`. `Program.helperSites` lists the generated calls, in the bodies of
`functions` and then of `sharedFunctions`:
for each, the symbol of the function whose body has it, the helper, and
the call's position. `WellTyped` requires a generated call to be a
direct call (`Expr.directCallee?`: the decayed designator of the
function, or of a function declared without a prototype converted to a
pointer to the prototype, as the lowering calls one; not a function with
a prototype converted to another) of one of the four helpers, or of one
as the linker renames an internal symbol (`h@N`, `generatedHelperOf?`:
a `static` function the program names so with an `asm` label, which the
lowering then calls), with that helper's type (`Ast.libatomicType`, with the
target's `size_t`, up to typedef names and the qualifiers of the result
and parameters); `Check.generatedCallOK` is that condition as a `Bool`,
which a consumer can evaluate on a call itself. (It cannot tell a
generated call from the same call the program writes, which the flag
alone tells apart: that the lowering made a call is the elaborator's
record, not a fact the AST shows otherwise.) The flag changes nothing
else: a generated call means what the same call without it means, in the
interpreter too. `--emit=c` cannot write it, so its output's calls are all
the program's own (*Idempotence*).

### Builtins

| `Builtin` | C | operands | type |
|---|---|---|---|
| `vaStart` | `__builtin_va_start(ap, last)` | `ap` | `void` |
| `vaEnd` | `__builtin_va_end(ap)` | `ap` | `void` |
| `vaCopy` | `__builtin_va_copy(d, s)` | `d`, `s` | `void` |
| `unreachable` | `__builtin_unreachable()` | | `void` |
| `trap` | `__builtin_trap()` | | `void` |
| `bswap w` | `__builtin_bswap16/32/64` | unsigned of width `w` | the same |
| `clz w`, `ctz w`, `popcount w` | `__builtin_clz` etc., with `l`/`ll` | unsigned of width `w` | `int` |
| `sqrt` | `__builtin_sqrt` | `double` | `double` |
| `fabs` | `__builtin_fabs`, `__builtin_fabsf`, `__builtin_fabsl` | `double`, `float`, `long double` | the same |
| `toIntegral op` | `__builtin_{floor,ceil,trunc,round,rint}`, with `f`/`l` | `double`, `float`, `long double` | the same |
| `copysign` | `__builtin_copysign(x, y)`, with `f`/`l` | both `double`, `float` or `long double` | the same |
| `memcpy` | `__builtin_memcpy` | `void *`, `const void *`, `size_t` | `void *` |
| `elementwise op` | `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}(a, b)` (with `--elementwise-builtins`) | both `float` or both `double` | the same |
| `overflow op` | `__builtin_{add,sub,mul}_overflow(a, b, r)` | promoted integers (including `__int128`), pointer to integer | `_Bool` |
| `overflow op` | `__builtin_{s,u}{add,sub,mul}{,l,ll}_overflow(a, b, r)` | the fixed type (`int`, `long`, `long long` or unsigned), pointer to it | `_Bool` |
| `overflowP op signed width` | `__builtin_{add,sub,mul}_overflow_p(a, b, c)` | promoted integers, `c` an integer | `_Bool` |
| `objectSize type dynamic` | `__builtin_object_size(p, type)`, `__builtin_dynamic_object_size(p, type)` | `const void *`, not evaluated | `size_t` |
| `alloca align max` | `__builtin_alloca(n)`, `__builtin_alloca_with_align(n, a)`, `__builtin_alloca_with_align_and_max(n, a, m)`; `alloca(n)` in the GNU dialects | `size_t` | `void *` |
| `vaArgPack` | `__builtin_va_arg_pack()` | | `void` |
| `vaArgPackLen` | `__builtin_va_arg_pack_len()` | | `int` |
| `embedder` | an embedder's builtin, `name(args)` | as declared | as declared |

**Declarations of a builtin's name** (#477). As in GCC 14, which looks a
callee's name up before it takes it as a builtin, a call `name(args)` is
a builtin only where no declaration of `name` is in scope; an embedder's
builtin is the exception (docs/INTERFACE.md, *Embedder builtins*). A
declaration in scope (an object, a function pointer among them, at file
scope, at block scope or as a parameter; an enumeration constant; a
typedef name; a function with internal linkage; in a system header as
elsewhere) hides the builtin, so the call is an ordinary call of what the
name denotes: through a pointer, a call of the `static` function, and an
error for an object that is not a function or a pointer to one
(`expr.call`, "called object is not a function"). This holds in the
operands of `sizeof`, `typeof` and `_Generic` as anywhere, and for the
builtins that the frontend's own headers' macros expand to (`va_end(ap)`
under a local `__builtin_va_end` calls the local). Where the scope of the
declaration ends, the name is the builtin's again; a declaration after a
call (a `static` definition later in the unit, a local later in the
block) does not change the call, which GCC compiles as the builtin at
`-O0` and `-O2`, and a declaration with linkage in another block
(`extern void (*__builtin_trap)(void);` there) does not hide the builtin
either. A function with external linkage spelt as a builtin (a name in
GCC's namespaces `__builtin_`, `__sync_` and `__atomic_`, or one of
Clang's builtins the frontend accepts: `__c11_atomic_`, and the
elementwise ones with `--elementwise-builtins`; `Elab.builtinSpelling`)
is not supported: a use of it, as a call or otherwise, and a definition
of it (a GNU `alias` too), before or after the builtin's calls, are
`unsupported.builtin-redeclaration`. GCC 14 calls the builtin or the
declared function depending on the declaration's type (`int
__builtin_strlen (const char *)` calls the function, `long` the builtin),
on the arguments (a definition is called for an argument it cannot fold)
and on the optimisation level (`__builtin_popcount (v)` of a `volatile`
operand calls the builtin at `-O0` and an external definition at `-O2`),
and `&__builtin_strlen` is the C library's `strlen` (black-box tests). A
declaration alone, never used, is accepted (its attributes are checked as
for any built-in function, *Attributes*). The builtins that GCC parses as
keywords (`__builtin_complex`, `__builtin_choose_expr`,
`__builtin_shuffle`, `__builtin_tgmath`, `__builtin_has_attribute`, the
`__builtin_stdc_` bit functions and others, `Syntax.gccBuiltinKeywords`)
cannot be declared at all: a declarator, enumerator or old-style
parameter name of one is
`parse.expected`, as in GCC.

**The libc string and memory builtins** are not `Builtin` nodes:
`__builtin_F(args)` is a `call` of the external function `F`, as GCC emits
when it does not expand the builtin inline, with GCC's prototype for `F`
(`Ast.libcBuiltinType`; GCC 11, 13 and 15 accept the same set, as a black
box) and the arguments converted as for that prototype. As in GCC, the
callee is the program's declaration of the C name `F` when it has one in
scope, under its assembler name (`size_t strlen(const char *)
__asm__("my_len");` makes `__builtin_strlen` call `my_len`); otherwise the
function of the symbol `F`, declared on first use when there is none (a
`FunctionDecl` with no definition), without becoming a name the program
can use. A later file-scope declaration of `F` (or one at block scope, or
an implicit declaration, which then has the prototype, as in GCC) is a
declaration of that same entity, which takes the declaration's name,
spellings and composite type (#389): `void f(char *p) { (void)
__builtin_strlen(p); } size_t strlen(const char *);` has one function
`strlen`, and a later `__asm__` label renames its symbol, which the call
then calls (as GCC does, at `-O0` and `-O2`). A later `static` declaration
of `F` is not supported (`unsupported.builtin`: GCC calls the `static`
function at `-O0` and the external one at `-O2`), nor is an earlier one in
scope at the call, or a function with internal linkage whose symbol is `F`
(`unsupported.builtin`: GCC calls it at `-O0` and the C library's `F` at
`-O2`, and the library's at both when the `static` declaration of `F` has
an `__asm__` label; #372), nor is a later
old-style definition (which GCC accepts whatever its parameters). Every declaration of `F`, before the call or after it, must give
it a type compatible with the prototype (`decl.conflicting-types`; GCC
only warns), and an object named `F` with linkage, before or after, is an
error (`unsupported.builtin` before it, `decl.conflicting-types` after);
so is a symbol `F` of an object. When the program declares `F` without a
prototype (`size_t strlen();`), the call is through the callee converted
to a pointer to the prototype (`pointerToPointer`), so that its arguments
are passed as the prototype's parameters. The functions and prototypes,
with `size_t` the target's (under `--reject=libc-builtin` they, and the
checking builtins below, are unknown builtins: a call is
`profile.libc-builtin`, and `__has_builtin` is 0 for them; #114):

| `F` | prototype |
|---|---|
| `memchr` | `void *(const void *, int, size_t)` |
| `memcmp`, `bcmp` | `int (const void *, const void *, size_t)` |
| `memmove`, `mempcpy` | `void *(void *, const void *, size_t)` |
| `memset` | `void *(void *, int, size_t)` |
| `bzero` | `void (void *, size_t)` |
| `bcopy` | `void (const void *, void *, size_t)` |
| `strlen` | `size_t (const char *)` |
| `strnlen` | `size_t (const char *, size_t)` |
| `strcmp`, `strcasecmp` | `int (const char *, const char *)` |
| `strncmp`, `strncasecmp` | `int (const char *, const char *, size_t)` |
| `strcpy`, `strcat`, `stpcpy` | `char *(char *, const char *)` |
| `strncpy`, `strncat`, `stpncpy` | `char *(char *, const char *, size_t)` |
| `strchr`, `strrchr`, `index`, `rindex` | `char *(const char *, int)` |
| `strstr`, `strpbrk` | `char *(const char *, const char *)` |
| `strspn`, `strcspn` | `size_t (const char *, const char *)` |
| `strdup` | `char *(const char *)` |
| `strndup` | `char *(const char *, size_t)` |

GCC folds some of these calls with constant arguments (`__builtin_strlen("abc")`
is an integer constant expression for GCC, and `__builtin_constant_p` of
it is 1). The frontend does not: such a call is not a constant expression
(an error where one is required) and `__builtin_constant_p` of it is 0, as
for a plain call of `strlen`, which GCC also folds.

**The checking builtins** `__builtin___F_chk`, which glibc's
fortification wrappers use, are calls of the external function `__F_chk`
in the same way, with GCC's prototype (`Ast.chkBuiltinType`; probed from
GCC 11, 13 and 15 as a black box): `memcpy`, `memmove`, `mempcpy`
(`void *(void *, const void *, size_t, size_t)`), `memset` (`void *(void
*, int, size_t, size_t)`), `strcpy`, `stpcpy`, `strcat` (`char *(char *,
const char *, size_t)`), `strncpy`, `stpncpy`, `strncat` (`char *(char *,
const char *, size_t, size_t)`), `sprintf` (`int (char *, int, size_t,
const char *, ...)`), `snprintf` (`int (char *, size_t, int, size_t, const
char *, ...)`), `vsprintf` and `vsnprintf` (the same with a `va_list` for
the `...`), `printf` (`int (int, const char *, ...)`) and `vprintf` (`int
(int, const char *, va_list)`). The last argument may be
`__builtin_va_arg_pack()`. `__builtin___fprintf_chk` and
`__builtin___vfprintf_chk` are not accepted (`unsupported.builtin`): GCC
gives their first parameter a type of its own, not the program's `FILE
*`.

**The typed overflow builtins** `__builtin_saddl_overflow` and the rest
are the `overflow op` node with GCC's fixed parameter types: `s` and `u`
are signed and unsigned, and no suffix, `l` and `ll` are `int`, `long` and
`long long`; `a` and `b` are converted to the type and `r` to a pointer to
it (an incompatible pointer is an error, as for any parameter), so the
result's type is the type's. The name tells the spellings apart, and
`BuiltinOK` requires a typed name to have its operation and exactly those
operand types, so that the printed call means the node.

**`overflowP op signed width`** is `__builtin_{add,sub,mul}_overflow_p(a,
b, c)`: whether the exact result of `a op b` is outside the range of a
`signed` or unsigned integer of `width` bits, the type of `c` (its
precision, for a bit-field: `c` of an `int x : 3` member gives `true 3`,
as in GCC). `a` and `b` are evaluated, unsequenced, and nothing is
stored. GCC evaluates only the side effects of `c`, not its value: when
`c` has none (`Expr.effectFree`: no assignment, increment, call,
`va_arg`, volatile access, compound literal or statement expression, and
only the builtins without side effects), it is **not evaluated** at all,
so an indeterminate or null witness is not read; otherwise its side
effects are evaluated, unsequenced with `a` and `b`, and a consumer may
also read its value (the interpreter reads it, except through a
non-volatile `*p` or after a comma whose right operand has no side
effect). `c` may not have type `_Bool` or an enumerated type
(`expr.builtin-args`), as in GCC; for a bit-field, the type is GCC's type
of its values (`Check.bitFieldOwnTy`), so an enumerated or `_Bool`
bit-field as wide as its type is rejected (GCC 11, 13 and 15 do), and a
narrower one is an integer of its width. The call is an integer constant
expression when `a` and `b` are and `c` has no side effect, whatever `c`
is otherwise (`Check.iceVal`; GCC folds it even when `c` has side
effects); the node stays in the AST and is folded where a constant is
required.

**`objectSize type dynamic`** is `__builtin_object_size(p, type)` (and,
with `dynamic`, `__builtin_dynamic_object_size`). `type`, converted to
`int` (GCC accepts `0.0`), is an integer constant expression from 0 to 3
(`expr.builtin-args` otherwise, as in GCC). The operand `p`, converted to
exactly `const void *` (`BuiltinOK` requires that type), is **not evaluated**
(GCC does not evaluate it either). The value is an upper bound (`type`
0 and 1) or a lower bound (2 and 3) on the number of bytes from `p` to
the end of the object `p` points to (bit 1 of `type`: of the closest
enclosing subobject), or the "unknown" answer: `(size_t)-1` for types 0
and 1, and 0 for types 2 and 3. Any answer that is such a bound, or the
unknown one, is a correct implementation: GCC's answer depends on its
optimisation level (at `-O0` it knows the size of a named array, not of
what a pointer variable points to), and it gives the unknown one where
`p` has side effects. A consumer may therefore always answer "unknown",
as the interpreter does. The call is not a constant expression (GCC's is
not either, in an integer constant expression or a static initialiser).

**`alloca align max`** (#365) is `__builtin_alloca(n)` (`align` and `max`
`none`), `__builtin_alloca_with_align(n, a)` (`align` `some a`, `max`
`none`) and `__builtin_alloca_with_align_and_max(n, a, m)` (both `some`),
with GCC's prototypes `void *(size_t)`, `void *(size_t, size_t)` and
`void *(size_t, size_t, size_t)`: the one operand is `n`, converted to
`size_t` as for an argument, and the node's type is `void *`
(`BuiltinOK`: an operand of type `size_t`, an unqualified `void *`
result, `align` a power of two from 8 to 2^31 when given
(`Builtin.allocaAlignOK`), and `max` only with `align`, a value of
`size_t`, below 2^64 on both targets). `a` (a number of **bits**) and
`m` (a number of bytes) are not operands: each, converted to `size_t`,
must fold to a constant, an integer constant expression or an arithmetic
constant expression (`expr.builtin-args` otherwise; GCC converts and
folds, so `64.0`, `32.0 + 32.0`, `2.0 * 4` and `(1 ? 64 : k)` are
accepted, and `(0, 64)` and a `const int` object are not; GCC also folds
some expressions with objects, `64 + 0 * k`, which are `expr.builtin-args`
here), `a` a power of two from 8 to 2^31 (`expr.builtin-args` otherwise,
as in GCC 14, also for a floating `a` outside `size_t`'s range), and `m`
any value (`-1` is `SIZE_MAX`; a floating `m` outside `size_t`'s range,
which GCC accepts with a value of its own, is `unsupported.builtin`).
Evaluating the node is a call: its operand's side effects are sequenced
before the allocation and the rest of the enclosing expression
(`n = (__builtin_alloca(n++) != 0)` is defined). Evaluating the node allocates a new object of `n`
bytes, with indeterminate contents and no declared type (its effective
type is that of the last store, as for `malloc`), and gives a pointer to
its first byte, aligned to `Target.biggestAlignment` (16 on both targets)
without `align` and to `a / 8` bytes with it. The object's lifetime
ends when the **function** that evaluated the node returns: not at the
end of the enclosing block or statement expression, and not when the
block of a variable length array declared before it ends (GCC 14, as a
black box, keeps the storage then too). A node in a loop allocates a new
object on each evaluation, and all of them live until the return. `n`
of 0 gives a non-null pointer to an object of no bytes; whether it
compares equal to another object's address depends on GCC's
optimisation level (as a black box, two `__builtin_alloca(0)` compare
equal at `-O0` on x86-64 and not at `-O2`), so a program cannot rely on
either. `m` is a hint that GCC 14 does not check (`n` greater than `m`
runs as without it), and it bounds nothing here. A call that needs more
storage than the stack has is outside the model (GCC's program crashes):
a consumer may fail at run time. The node is not a constant expression
(`init.not-constant` in a static initialiser, as in GCC). `free` of the
pointer is undefined.

The spelling `alloca`: glibc's `<alloca.h>` (and `<stdlib.h>` in the GNU
dialects) defines `alloca(size)` as `__builtin_alloca (size)` when
`__GNUC__` is defined, so a program that includes it has the builtin in
every dialect. Without the macro, as in GCC 14:
- a call of an undeclared `alloca` is an implicit declaration, an error
  (`decl.implicit-function`) in every dialect;
- with `-fpermissive` in the GNU dialects, the implicit declaration of
  `alloca` has the builtin's type `void *(size_t)`, as in GCC (which
  warns that it is incompatible with the builtin), so the call and every
  later call is the node; in the ISO dialects it is `int ()`, an ordinary
  function;
- in the GNU dialects, GCC 14 takes a declaration of `alloca` with
  external linkage as its builtin's when it is prototyped with one
  integer parameter as wide as `size_t` (of either signedness, an
  enumerated type too, not `_Bool`) and returns a pointer (`void
  *(size_t)`, `char *(long)`), or when it is `void *()` without a
  prototype. A call of such a function, its callee `alloca` through
  parentheses, `*` and `&` (`(&alloca)(n)`, `(*alloca)(n)`), is the node
  `alloca none none` with the spelling `alloca` (`--emit=c` prints it as
  `__builtin_alloca`): the argument is converted to the parameter's type
  and then to `size_t`, and the node's value to the declared return type
  (`char *`). Without a prototype the call must have one integer
  argument, converted to `size_t`; another call (two arguments, a
  `double`) is `unsupported.builtin` (GCC compiles it as a call of an
  external `alloca`, which glibc does not define). Any other use of the
  name (`(0, alloca)(n)`, `fp = alloca`) is `unsupported.builtin`: GCC
  folds some to the builtin and compiles others as references to an
  external `alloca`, depending on the optimisation level. So is a
  definition of `alloca` of such a type with external linkage, whose
  calls GCC compiles as the builtin at `-O0` and as calls of the
  definition at `-O2` (a definition without a prototype too). A
  declaration of any other type (`void *alloca(unsigned)`, `int
  alloca(int)`), for which GCC warns that it conflicts with the builtin,
  is an ordinary function, defined or not, its calls ordinary calls, as
  in GCC at every optimisation level; so is a function `alloca` with
  internal linkage;
- in the ISO dialects (`-std=c17`), `alloca` is an ordinary function, and
  its call an ordinary call of the external function `alloca` (which
  glibc does not define, so GCC's program does not link).

`__builtin_alloca` and its variants name no function here: a use other
than a call is `expr.undeclared`, as for the other builtins (GCC takes the
address of `__builtin_alloca` as that of an external `alloca`, which glibc
does not define). Under `--reject=alloca` each of these calls,
the `alloca` spelling of the GNU dialects included, is `profile.alloca`,
and `__has_builtin` is 0 for the three builtins (docs/INTERFACE.md,
*Elaboration profiles*). The interpreter supports neither `setjmp` nor
`longjmp`, so a function is only left by returning (or by the end of the
program).

**The `<math.h>` builtins with nodes** (#230) are `fabs`, the roundings
to an integral value (`toIntegral op`, with `IntegralOp`: `floor`, `ceil`,
`trunc`, `round`, `rint`) and `copysign`, each in the three spellings of
its type: `__builtin_F` of `double`, `__builtin_Ff` of `float` and
`__builtin_Fl` of `long double` (`Ast.mathBuiltin?`). Each argument is
converted to that type, as for GCC's prototype (`__builtin_floor(7)`
converts `7` to `double`), and the node's operands and type are of it
(`BuiltinOK`). The `l` spellings are accepted only where `long double`
values are, as for any other `long double` value. The value is that of the
C function of that name (C11 7.12.7.2, 7.12.9, 7.12.11.1): `floor`, `ceil`
and `trunc` round toward negative infinity, positive infinity and zero,
`round` to nearest with halfway cases away from zero, `rint` in the current
rounding mode; infinities, zeros and integral values are unchanged and a
result of zero has the operand's sign (`ceil(-0.5)` is `-0.0`); `copysign`
is `x` with the sign bit of `y`, also for NaNs. The roundings are
floating-point operations (`Builtin.floatingOp`): in the scope of
`FENV_ACCESS ON` they carry the `fenvAccess` flag, and `rint` then rounds
in the dynamic mode and raises inexact when the result differs from the
operand (C11 F.10.6.4); all of them raise invalid for a signalling NaN.
`fabs` and `copysign` are sign operations, which raise nothing. These are
nodes, not calls of `floor` and the others, so that a consumer can expand
them inline: glibc's libm defines `floor` with `__builtin_floor` where the
compiler has an instruction for it, and a call of `floor` there would be
a call of the function being defined. GCC at `-O0` on x86-64 calls the
libm function for the roundings (`--emit=c` prints the builtin again;
for a binary64 `long double` the `double` one, *Idempotence*), and
expands `fabs` and `copysign` inline. Like `fabs`, they are not constant
expressions here: in a static initialiser or an integer constant
expression, where GCC folds them, they are `init.not-constant` (or make
the array a VLA).

**`elementwise op`** is one of Clang's
`__builtin_elementwise_minimum`, `__builtin_elementwise_maximum`,
`__builtin_elementwise_minimumnum` and `__builtin_elementwise_maximumnum`
(`MinMaxOp`: `minimum`, `maximum`, `minimumNumber`, `maximumNumber`), which
the pinned Lean toolchain's `lean.h` uses when `__has_builtin` reports
them. They are accepted, and `__has_builtin` is 1 for them in both
preprocessors, only with the setting `elementwiseBuiltins`
(`--elementwise-builtins`; `Env.elementwiseBuiltins`, docs/INTERFACE.md);
without it a call is `unsupported.builtin` (or a call of the program's
function of that name, if it declares one) and `__has_builtin` is 0, as in
GCC, which has none of them. Clang's types are checked on scalars only:
exactly two operands (`expr.builtin-args`), lvalue-converted, both of the
same real floating type, `float` or `double` (`expr.type` otherwise,
including `int` operands and `float` with `double`; Clang converts
nothing); `long double` is `unsupported.builtin`. The node's operands are
the two values and its type is theirs (`BuiltinOK`). The value is IEEE
754-2019's operation of that name (9.6): `minimum` and `maximum` give a
quiet NaN if either operand is a NaN, `minimumNumber` and `maximumNumber`
the other operand when exactly one is a NaN (a signalling one included)
and a quiet NaN when both are, and all four order `−0` below `+0`. The
operations are exact, and raise invalid exactly when an operand is a
signalling NaN; in the scope of `FENV_ACCESS ON` the node has the
`fenvAccess` flag (*The floating-point environment*). Which NaN is
returned when the result is a NaN is the target's (the interpreter uses
`lean-hardware-float`'s x86-64 and AArch64 policies: the first NaN
operand, quietened, on x86-64). The call is not a constant expression:
a static initialiser may not use it (`init.not-constant`), as in Clang.

**`vaArgPack`** is `__builtin_va_arg_pack()`, which stands for the
variadic arguments of the call of the enclosing function: it may only be
the last argument of a call of a variadic prototyped function, at or
after its `...`, in the body of a variadic function whose definition is
only for inlining (`FunctionDecl.definition = .inlineOnly`): `extern
inline` with `__attribute__((gnu_inline))`, as glibc's `__fortify_function`
wrappers are, or a C99 `inline` definition with no external definition
(which the `--emit=c` printer writes for the former). Elsewhere it is an
error (`expr.va-arg-pack`, at the end of the translation unit when a later
declaration gives a C99 inline definition an external one), as in GCC,
which emits such a function. In a `static` inline function, which GCC
accepts when it inlines every call (`always_inline`), it is not supported
(`unsupported.builtin`; PLAN.md, *Accepted language*): such a function
has no external definition to fall back on, so every consumer would have
to inline every call. An embedder builtin of the name
(`Env.builtins`, docs/INTERFACE.md) is the embedder's, also as the last
argument of a call. The call passes the arguments before the
pack, then the enclosing call's variadic arguments, with their promoted
types. `vaArgPackLen` (`__builtin_va_arg_pack_len()`, the number of those
arguments) is allowed in the same functions. A call of the function may
use the external definition instead, from another translation unit
(C11 6.7.4p7), so a consumer need not implement either node: it may
always call the external definition, as GCC does when it does not inline
(and then rejects the builtins). One that inlines the definition, and the
interpreter, which runs inline-only definitions, give them the meaning
above.

A `builtin b args name` node keeps the callee's spelling, `name`
(`__builtin_clzl` and `__builtin_clzll` are both `clz 64` on LP64, with
the names telling them apart). An `embedder` builtin is one of
`Program.builtins` (`docs/INTERFACE.md`, *Embedder builtins*), the first
with that name: its arguments are converted as its parameters say (to a
`typed` parameter's type, or to the common type of the `common` ones, the
usual arithmetic conversions or the composite pointer type), and its type
is its result's. A variadic one (`BuiltinDecl.variadic`) has any number
of further arguments, each with the default argument promotions, as for
the `...` of a prototype.

A `va_list` operand (`ap`, `d`, `s`, and the operand of `vaArg`) is a
pointer to the `va_list` structure. The source operand has the target's
`va_list` type, as GCC requires (so `va_arg(*p, int)`, not `va_arg(p,
int)`, for `va_list *p`), and is elaborated once. On x86-64 it is the
decayed `__builtin_va_list` array, or a parameter of the adjusted pointer
type. On AArch64, where `va_list` is a structure, it is the address
(`addrOf`) of the `va_list` lvalue; a `va_list` rvalue (`va_copy(d,
get())`, `va_arg(get(), int)`) is first stored in a fresh automatic object
`__va_list.N` (a `compoundLit` with one `store`), whose address is taken.
The operands that `va_start`, `va_end` and `va_copy` (its destination)
modify must be lvalues (`expr.va-list-rvalue`), as in GCC. Before C23,
`va_start`'s second argument that is not the last named parameter gets a
warning (`expr.va-start-last`), except a null pointer constant
(`__builtin_va_start(ap, 0)`), which GCC 14 accepts silently in every
dialect (#389). A variadic function with no named parameter (`void
f(...)`) is C23, and a GNU extension before it (accepted in the GNU
dialects, under `__extension__` and in system headers;
`parse.variadic-without-named` otherwise, as GCC's `-pedantic-errors`;
#389), whose arguments a GNU dialect reads after `__builtin_va_start(ap,
0)` (above). `__builtin_expect(e, c)` is
`e` converted to `long`, as GCC (14 and 15, as a black box, at `-O0` to
`-O3`, on x86-64 and AArch64) computes it, keeping the evaluation of the
hint `c` and the sequence points of a call where GCC has them (#400). GCC
evaluates `c` and `e` as the arguments of a call, in the target's order
(#538): `c` first, then `e`, on x86-64, and `e` first, then `c`, on
AArch64, unless it folds `e` to a constant, when it drops `c`, side
effects and all (`__builtin_expect (1, k++)` leaves `k`, even at run
time). So the call is:
- `e` (converted), when neither `e` nor `c` has side effects, or `e` is an
  integer constant expression (and has no `__builtin_constant_p`, whose
  value GCC folds differently at different optimisation levels): `c` is
  dropped, unevaluated;
- `({ e; })` (`e` converted), a statement expression with no objects, when
  `e` has side effects that a constant does not leave unevaluated (`0 &&
  k++` folds, and stays a constant) and `c` has none: the call's sequence points, so
  that `x = __builtin_expect (x++, 1L)` is defined, as it is in GCC (which
  gives `x` its old value), where `x = x++` would not be;
- `({ (void) c; e; })` (`c` converted to `long` too), when `c` has side
  effects and `e` is a value GCC does not fold (`Elab.expectOpaque`): the
  read of an object whose type is not `const`, an assignment, an increment
  or a decrement, a call with such arguments only of a function that is not
  one of GCC's built-in functions (whose calls GCC may fold, `abs (-3)`)
  or through such a read, or a conversion, `-`, `~`, `!` or comma of one,
  never a builtin call the AST has as another node (`__builtin_expect
  (__builtin_expect (j, 0), k++)` is refused: GCC folds it, and leaves `k`);
  `__builtin_expect (v (), (hint = 1, 1L))` sets `hint`, and
  `__builtin_expect (j++, j++)` gives `j`'s value after one increment;
  on AArch64, `({ long t; t = e; (void) c; t; })` instead, `t` a
  temporary (`__stmt_expr_value.N`) that the statement expression lists:
  `e` first, into `t`, and `__builtin_expect (j++, j++)` gives `j`'s value
  before the increments. GCC for AArch64 reads an automatic object that
  is not `volatile`, in a value it folds to the object (`w`, `w = 3`,
  `++w`, `(g, w)`, `(unsigned long) w` of a `long` `w`, but not `w += 1`),
  before `c` when the function takes the object's address (anywhere, also
  after the call) and after `c` otherwise, which typing does not know yet;
  the order matters only when `c` writes the object or takes its address,
  so such a hint, of a value that reads an automatic object that is not
  `volatile`, is refused there (`unsupported.builtin-expect`), and
  `__builtin_expect (w, k++)` is not;
  (`unsupported.builtin-expect`);
- refused otherwise (`unsupported.builtin-expect`): a hint with side
  effects of a value that GCC may fold to a constant without it being an
  integer constant expression (`j * 0`, `0 && f ()`, a `const` object,
  which GCC folds at `-O2` and not at `-O0`, `abs (-3)`, a nested
  `__builtin_expect`, whose hints GCC evaluates once), whether GCC
  evaluates the hint then depending on its folding.

In a statement expression's lowering the hint is an `expr` statement of a
`toVoid` conversion, and the value is the statement expression's value
(*Sequencing*: its statements, then its value, a full expression).
`__builtin_expect_with_probability` is not supported (`unsupported.builtin`). `__builtin_huge_val`, `__builtin_inf` (and their
`f` variants) are the constant positive infinity, and `__builtin_nan("")`
and `__builtin_nanf("")` the default quiet NaN, as glibc's `<math.h>` uses
them for `HUGE_VAL`, `INFINITY` and `NAN`. Any other `__builtin_` name is rejected
(`unsupported.builtin`).

### Sequencing

The sequencing of operand evaluations is fixed per node kind:

- **Sequenced**: the left operand of `logAnd`, `logOr`, `cond` and `comma`
  before the rest (and only one of the second and third operands of `cond`
  is evaluated); the `size` of a `vlaBoundExpr`, and its store to the
  bound, before `rest`; the function designator and all arguments of a
  `call` before the call itself; the statements of a `stmtExpr` in order,
  then its value.
- **Unsequenced**: the two operands of `arith`, `cmp`, `ptrAdd`, `ptrDiff`,
  `assign`, `compoundAssign` and `ptrCompoundAssign`, the operands of
  `vmPtrAdd`, `vmPtrDiff`, `vmPtrCompoundAssign` and `vmPtrIncDec` with
  their `elemSize`, and the arguments of a `call` with respect to each
  other and to the function designator.
- **Indeterminately sequenced**: a function call with respect to every
  evaluation in the calling expression that is not otherwise sequenced
  with it (C11 6.5.2.2p10).
- **In step order**: the value expressions of an initialiser list, which
  C leaves indeterminately sequenced (6.7.9p23), that is the `store`
  values of one `init` statement or `compoundLit`: each is evaluated at
  its own step, after the steps before it and before its store
  (*Initialisers*; decision 56).
- The store of `assign`, `compoundAssign`, `ptrCompoundAssign`, `incDec`,
  `ptrIncDec`, `vmPtrCompoundAssign` and `vmPtrIncDec` is sequenced after
  the value computations of the operands (6.5.16p3); for postfix `++`/`--`
  the value is that before the store (6.5.2.4p2). The read and the store
  of a compound assignment or `++`/`--` are a single evaluation with
  respect to an indeterminately sequenced call (6.5.2.4p2, 6.5.16.2p3).
- The operands of the atomic nodes are unsequenced with respect to each
  other; the atomic operation (a single indivisible access, or for
  `atomicCompareExchange` the access to the object and then, on failure,
  the store to `expected`) is sequenced after their value computations.
- The operand expressions of an `asm` statement (outputs and inputs) are
  unsequenced with respect to each other; the assembly is sequenced after
  their evaluation (an output's evaluation computes the object it
  designates; a `+` output is read then), and the stores to the outputs
  after the assembly.

A backend may choose any order these rules permit.

## Initialisers

### Automatic objects

An `init` statement (and a `compoundLit`) holds designator-free
`InitStep`s in initialiser-list order (below):

- `store path value`: `value`, converted to the subobject's unqualified
  type, is stored into the subobject at `path` (a list of `member
  composite index` and `element index` steps from the object); a path
  ending in a bit-field member is a bit-field write;
- `zero path`: the subobject at `path` is zero-initialised (6.7.9p10). Every
  member not explicitly initialised gets one (6.7.9p21), apart from a
  flexible array member, which has no elements; a wholly uninitialised
  aggregate gets a single step for the whole of it;
- `string path units count`: a character array initialised from a string
  literal: the first `count` code units, then zeros to the array's length.

Unnamed bit-fields and padding are not initialised (6.7.9p9). When a
designator overrides an earlier initialiser for the same subobject, the
overridden expression is not evaluated (6.7.9p19 allows this), with a
warning if it had side effects (`init.override`).

The steps are performed in order, and their order is the order of the
initialiser list (C17 6.7.9p19: "The initialization shall occur in
initializer list order"), which designators make observable: `int a[2] = {
[1] = (a[0] = 9, 2), [0] = 1 };` has the steps `store [1] (a[0] = 9, 2)`
then `store [0] 1`, and leaves `a[0]` as 1; `volatile int v[2] = { [1] =
1, [0] = 2 };` writes `v[1]` and then `v[0]`. Precisely:

- The explicit initialisers of the list are numbered in source order, the
  lists nested in it (and those of brace elision) flattened: each
  expression or string literal that initialises a subobject is one, and so
  are empty braces (`{}`, C23 6.7.10), whose step is a `zero`. Those
  that a later designator overrides (6.7.9p19) have no step; a string
  literal later partly overridden keeps the steps of its other elements,
  at its own place.
- Each explicit step (`store`, `string`, and the `zero` of empty braces)
  is placed at its initialiser's number. The elements of a GNU range share the range's initialisers, and
  so their numbers: for `[0 ... 2] = x` the three stores are consecutive,
  in layout order. When the range's value is a braced list, each of its
  initialisers is placed in turn, with its steps in every element: `[0
  ... 1] = { f(), g() }` gives `[0].x`, `[1].x`, `[0].y`, `[1].y`.
- Any other `zero` step (a subobject not explicitly initialised) comes
  immediately after the explicit step that precedes it in layout, or first
  if none does (6.7.9p19 leaves the time of
  implicit initialisation open; this is one permitted choice).
- Steps with the same place are in layout order.

So the steps are the layout-order steps stably sorted by place, and a list
without designators gives them in layout order. GCC (11 and 15, at -O0)
initialises in layout order instead, so it gives `a[0]` as 9 in the
example.

The value expressions are indeterminately sequenced (6.7.9p23). The steps
are performed one by one, in order, and a `store` step evaluates its value
at that step, after the steps before it and before its own store: the
interpreter does so (docs/INTERP.md), and so does the `--emit=c` output,
but for an object with a `const` part (*Statements and automatic
initialisers*, below). That is one permitted order, and GCC's (11 and 15,
at -O0) whenever the step order is layout order and the object is not
volatile: for a `volatile` object, GCC (11 and 14 at -O0) evaluates every
value before the stores, so `volatile int a[2] = { 5, a[0] + 1 };` reads
`a[0]` before its store there, after it in the AST. A value that names the object being
initialised reads or writes it there, in place: `int a[2] = { 1, a[0] };`
leaves `a[1]` as 1, and `int a[3] = { [0] = 1, [2] = (a[1] = 9, 2) };`,
whose steps are `store [0] 1`, `zero [1]` and `store [2] (a[1] = 9, 2)`,
leaves `a[1]` as 9.

A GNU range designator (`[lo ... hi] = x`) evaluates `x` once, as in GCC:
an expression in it with side effects, or that reads an object (an
lvalue conversion, which the range's earlier stores could write: each
step is evaluated at its place), is held in a temporary, an automatic
object `__range.N` of the enclosing block. The first store (in step order,
so the range's first element that is not overridden) that uses the value
assigns the temporary (`assign`, whose value is the one stored); the later
stores read it. If every element of the range is overridden, the
expression is not evaluated.

An initialised array has at most 2^24 elements (`unsupported.init-size`
beyond), since both forms list every element. Brace elision descends through at most
4096 levels of subobjects for one initializer (`unsupported.init-depth`
beyond; GCC has no such limit).

In GNU C, a compound literal of the type of the object (or subobject) it
initialises is taken as the braced list it holds, as GCC does: `struct S
s = (struct S){ 1, 2 };` has the steps of `{ 1, 2 }`, and no literal
object. Not when the literal has a volatile part (its type, or an element
or member type, qualified as written, through a typedef or inside
`_Atomic`): its accesses are observable (C11 5.1.2.3p6), so `int x =
(volatile int){ b };` is a `compoundLit`, whose store to the literal comes
before the read of it. GCC (14, at -O0 too) makes neither access. In a
static or `constexpr` initialiser, which makes no accesses, such a literal
is still the list, as in GCC. An array is not initialised from such a
literal (`init.array`), as GCC, which never takes an array's automatic
initialiser as the list, rejects it. A later designator into a structure
initialised from such a literal (`{ .s = (struct S){ v, 2 }, .s.a = 3 }`)
splits its read into the reads of its members (an array member's element
by element), all at the literal's place: the first that is left reads
the `compoundLit`, which evaluates it, and the others read its object
(`var` of the literal's name); the designator overrides only the member it
names (6.7.9p19), so `s.b` is 2. (In the typed source tree the split read
is written as the list of those reads, each with the literal, at its
position, with the span of the read as written, #527: lowering keeps the
first.) GCC (11 and 14) zeroes `s.b` instead,
with or without `volatile`.

#### Arrays initialised from an expression

An array (an object, a member or an element) that has its own
initialiser, and not a braced list (C11 6.7.9p16), is initialised from
one of two forms, as in GCC 14 (black-box tests with `-std=gnu17`, and
`-std=c17 -pedantic-errors`: at file scope and in automatic and `static`
block-scope initialisers, alone, in braces, as a member, after a
designator, in a GNU range and in a compound literal's list, #349):

- a string literal, for an array of a character type or of the wide
  literal's type (6.7.9p14–15), inside `__extension__` and parentheses
  too, which are an extension (`init.string-paren` in the ISO dialects,
  docs/DIALECTS.md);
- in GNU C, a compound literal (inside parentheses) whose type is the
  array's but for qualifiers (above), in a static, thread or `constexpr`
  initialiser: `static int a[2] = (const int[]){ 1, 2 };`. In an
  automatic initialiser it is an error (`init.array`, "array initialized
  from non-constant array expression"), as in GCC.

Anything else is an error (`init.array`), in every dialect: an array
object (`int a[3] = b;`), a statement expression, a conditional, comma or
cast expression, `__func__`, a member, an element or a dereference of
array type. An array without braces of its own in a list is the start of
brace elision instead, as in GCC, so such an expression initialises its
first scalar: `int b[3]; int a[2][3] = { [0 ... 1] = b };` converts `b`,
a pointer, to `int` (`conv.pointer-to-int`), as in GCC 14, which reports
"array initialized from non-constant array expression" there only for a
compound literal of the element's type (and for the GNU ranges below).

A compound literal of unknown bound is of the array's type only when its
list completes it to the array's length: `void *a[1][2] = { (void *[]){ 0
} };` initialises `a[0][0]` from the address of the literal, a `void
*[1]`, by brace elision, as in GCC.

GCC also sees through `__extension__` to such a compound literal, and
through a `_Generic` selection or `__builtin_choose_expr` to a string
literal or a compound literal. The frontend sees through `__extension__`
only to reject an automatic array's (`int a[2][3] = { __extension__
(int[3]){ 1, 2, 3 } };`, `init.array`, as in GCC, which `-fpermissive`
would otherwise take as brace elision), and otherwise rejects these forms
(`init.array`, or the first scalar's conversion), a stricter choice: a
static `int a[3] = __extension__ (int[3]){ 1, 2, 3 };` and `char s[3] =
_Generic(0, int: "ab");`, which GCC accepts. With `-fpermissive`, which
makes the conversion of a pointer to an integer a warning, the frontend
still accepts the brace elision of a `_Generic` selection of a compound
literal of the element's type in an automatic initialiser, which GCC
rejects as an array initialised from a non-constant array expression.

A GNU range (`[lo ... hi]` with `lo < hi`, alone or in a designator list)
in an automatic initialiser, a compound literal's at block scope included,
has two more rules, as in GCC 14, which evaluates the range's value once
and copies it to each element (black-box tests, #349):

- its value may not be a compound literal of array type (inside
  parentheses and `__extension__`) converted to a pointer, as the start of
  brace elision too (`int *p[2] = { [0 ... 1] = (int[2]){ 1, 2 } };`,
  `init.range-array`, GCC's "invalid use of non-lvalue array"); an
  expression that converts it inside (`(int[2]){ 1, 2 } + 0`, a cast) and
  an array object (`b`) are allowed;
- a braced list for a subobject of array type (`int a[2][2] = { [0 ... 1]
  = { x, 0 } };`, `[0 ... 1].m = { x }`) must be constant (`init.array`,
  "array initialized from non-constant array expression", at its brace):
  each of its expressions must be a constant of a static initialiser
  (`staticScalar`), which reads no object (`x`, a `const` one included,
  `s.m`, `"ab"[0]`) and takes the address of none with automatic storage
  (`&x`, a compound literal, an automatic array `b`). A list for a
  structure or union (`struct P a[2] = { [0 ... 1] = { x, { x } } };`)
  need not be. GCC's condition is that the list is constant once its
  folder has simplified it, which is not that of a static initialiser: it
  also accepts `x * 0`, `x - x` and `x ? 1 : 1`, folded to constants, and
  `(int)(long)&s`, an address constant that a static `int` cannot hold;
  the frontend rejects them, a stricter choice.

### Static and thread storage

A defined object's `GlobalInit` has two forms, which the checker verifies
agree:

- `typed`, a `StaticInit` following the object's type: `scalar e`, `array
  elems` (every element), `string units`, `struct members` (every member;
  unnamed bit-fields `zero`), `union index init` and `zero`. A scalar is a
  folded constant (`intConst`, `floatConst` or `complexConst` of the object's type), a
  null pointer, an integer-valued pointer (its value modulo 2^64), or an address constant built
  from `var`, `stringLit`, `arrayDecay`, `functionDecay`, `addrOf`,
  `member`, `deref`, `ptrAdd` by a constant and `pointerToPointer`, as
  well as the forms GCC folds: a conditional whose condition is constant
  (only the selected arm counts; a condition on the address of a weak
  symbol the unit does not define, which may be null, is not), the lvalue conversion of a named
  constant (a const object with a static initialiser, or a member of one)
  and a null or integer-valued pointer plus a constant. An integer object
  as wide as a pointer may hold `pointerToInt` of such a pointer constant,
  as GCC allows. The elaborator folds an integer computed from such
  addresses converted to integers of pointer width as GCC does
  (`Elab.addrSum`): conversions between integers of pointer width, `+`,
  `-`, `*` by a constant, `/` and `%` by 1 (or -1, signed), the bitwise
  operators with an operand that leaves the other unchanged or makes the
  result a constant (`| 0`, `& -1`, `& 0`, `x ^ x`), shifts by 0, unary
  `-` and `~`, a conditional with a constant condition, an address
  converted back to a pointer (`(int *)((unsigned long)&x + 4)`, whose
  typed form is the pointer constant of the address, `(int *)((char *)&x
  + 4)`, a `pointerToPointer` conversion whose `replaced` lists the
  source's conversions it stands for, `[pointerToInt, intToPointer]`:
  *Conversions*, #451; its `flat` form is the address), the
  difference of two pointers into one object, and the truth of an
  address and the comparison of two (below). The value is an integer (`intConst`: `(unsigned
  long)&a[3] - (unsigned long)a`) or an address plus an offset, as
  `pointerToInt` of the pointer constant of that address (`(unsigned
  long)&x + 3` is `pointerToInt` of `(char *)&x + 3`); any other result
  (`(unsigned long)&x * 2`, the difference of the addresses of two
  objects, an address plus an offset of a label) is `init.not-constant`,
  as GCC says. A static initialiser also folds what GCC folds
  algebraically, where the result does not depend on a value the
  frontend does not know (#631; black-box tests, GCC 14): an integer
  product with a factor 0 is 0 (`int q = g * 0;`, `(int)(long)&g * 0`,
  `g * ((int)(long)&h - (int)(long)&h)`), and a conditional whose condition's truth is not known is its arms'
  value when they have the same one (`(long)&g + 4 ? 0 : 0`, `&w ? 5 : 2 +
  3` for an undefined weak `w`, `g ? 3 : 3L`; floating arms with the same
  bits, both or neither with a free floating operation, so not `g ? 0.0 :
  -0.0`, nor `g ? (0.0 / 0.0 != 0) : 1`, which GCC folds, by design: whether
  the initialiser has a free floating operation would depend on the
  condition; complex arms too; an address in them, also in an extension
  to a wider type (below), that of a pointer constant written the same
  way in both, up to its place in the source and what GCC folds before
  it compares them (below), as GCC compares them: `g ?
  (long)&g + 4 : 4 + (long)&g` is `pointerToInt` of `(char *)&g + 4`, the
  conditions of neither arm kept, but `&w ? (long)&a[1] : 4 + (long)a` is
  `init.not-constant`). Pointer arms too: `g ? &a[1] : &a[1]` is the
  pointer constant `&a[1]`, the conditional not kept (`Elab.ptrEqualArms`),
  but `&w ? &a[1] : a + 1` is `init.not-constant`, as GCC says. An index
  is folded so (`&a[g * 0 + 1]` is `&a[1]`, `Elab.indexValue`). Arms are
  compared as GCC compares them after its folds (#638, black-box tests,
  GCC 14; `Elab.sameFolded`): without parentheses, conversions between
  pointers or to the same integer type, `&*p` and `*&x`, an addition or
  subtraction of 0 and a product by 1 (`g ? &a[1] : &a[1] + 0`, `g ?
  (int *)&a[1] : &a[1]`), indices and integer constants by value (`g ?
  &a[g * 0 + 1] : &a[1]`), a conditional by its selected arm or, when
  its condition's truth is not known, by its arms when they are the same
  (`g ? (l ? &a[1] : &a[1]) : &a[1]` is `&a[1]`, but `g ? (l ? &a[1] :
  &a[2]) : (l ? &a[1] : &a[2])` is `init.not-constant`, as GCC says), and
  string literals by their elements (`g ? "ab" : "ab"` is the first, as
  C allows, 6.4.5p7, also in an integer, `g ? (long)"ab" : (long)"ab"`;
  not `g ? "a\0b" : "a\0c"`, nor a `__func__`; as arms only, not as
  operands of `==` or `-`, so `(g ? "ab" : "ab") == "ab"`, which GCC
  folds, is `init.not-constant` as `"a" == "a"` is); but `&a[1]` is not `&a[0]
  + 1`, nor `a[1]` `*(a + 1)`, as GCC says. Pointer arms must also reach
  the same extent, and be of the conditional's type: `g ? (int
  *)(void *)&a[0][0] + 3 : &a[0][0] + 3`, which GCC folds, is
  `init.not-constant`. Two operands are compared only when neither has
  more than twice the other's nodes and 8 (`Elab.comparableSize`), in
  time linear in the smaller, so that a chain `g - h - g - ...` takes no
  more time than outside a static initialiser. The same comparison folds an
  operation between an operand whose value is not known and itself: `x -
  x` and `x ^ x` are 0, `x == x`, `x <= x` and `x >= x` 1, and `x != x`,
  `x < x` and `x > x` 0, of integers (and `==` and `!=` of pointers, `pg
  == pg`; not of floating values, a NaN being unequal to itself, so not
  `d < d`, which GCC folds to 0), with the operands of `+`, `*`, `&`, `|`,
  `^`, `==` and `!=` in either order and `x < y` the same as `y > x`
  (`(u + 1) - (1 + u)`, `(g < 1) - (1 > g)`, `a[1] - 1[a]` and `s.x -
  (&s)->x` are 0). And an operation whose value does not depend on an
  operand not known: `x & 0` is 0, `x | -1` all ones in its type, `x % 1`
  0, `x && 0` 0 and `x || 1` 1 (that right operand without a free
  floating operation, which only some values of `x` evaluate, as for the
  arms of `?:` above: not `g && (0.0 / 0.0 == 0)`, which GCC folds; nor
  where such an operand is one a fold drops, `h * (g && (0.0 / 0.0 ==
  0))` and `h * (g ? (0.0 / 0.0 == 0) : 0)`). An operand with a
  conditional on a pointer condition in it is left to the integers
  computed from addresses, which keep those conditions (#367, below):
  `(&x ? (long)&s : 0) - (&f ? (long)&s : 0)` keeps both, and `(&x ? g :
  0) & 0` and `(&x ? g : 0) == (&x ? g : 0)`, which GCC folds, are
  `init.not-constant`. Each
  operand not kept must be defined, as the other factor of `x * 0` must
  (below): `(g + 1) - (g + 1)`, `w - w`, `*p == *p`, `g % -1` (`INT_MIN %
  -1` is undefined, 6.5.5p6), `g / g` and `p - p` of a pointer object
  (which may be null, 6.5.6p9), which GCC folds as if C defined them, are
  `init.not-constant`. The indices, conditions and constants of the
  operands compared are evaluated without the folds that compare
  operands (of an operand with itself, and of arms that are pointer
  constants or addresses), so that no comparison evaluates an operand
  again through another, in time exponential in their nesting
  (`IntPtrMemo.same`): `g ? &a[1] : &a[(g - g) + 1]` and `g ? &a[1] :
  &a[(g ? &a[1] : &a[1]) == &a[1]]`, which GCC folds, are
  `init.not-constant`; as is the other algebra GCC does, `(u + 1) - u`,
  `-u + u`, `~u + u`. The check that an operand not kept is defined
  checks each operand of an operation before the operation, and then
  evaluates the operation without checking them again
  (`IntPtrMemo.trusted`), so that nested checks (`((((long)&x & 0) +
  (long)&x + 1) & 0) + ...`, and so of `* 0`) take time polynomial in
  their depth, not exponential; and each node of an initialiser is
  evaluated, checked and summed as addresses once (`IntPtrMemo.nodes`,
  #648), so that they, and chains of `-` and `^`, take time linear in
  their size. The other
  factor, and the condition, must have no side effect where they are
  evaluated (as GCC counts them: a call, or the value of a volatile or
  atomic object, is `init.not-constant`, as GCC says; not in an operand of
  `&&`, `||` or `?:` that no value evaluates, `(g && (0 && f())) * 0` is
  0) and an evaluation C defines whatever the values of the objects it
  reads and of the addresses in it (`Elab.anyValueWhy`; an operation that
  overflows where it is evaluated, `(g ? 2147483647 + 1 : 5) * 0`, is
  `init.not-constant`). It is made of constants, pointer
  constants and integers computed from addresses as above, the values of
  objects designated by static lvalues (not of an undefined weak symbol,
  whose address may be null; of a thread-local object too, whatever the
  thread, and of an element of a thread-local array at a constant index
  in its bounds, `ta[1]`, not `ta[3]` of `ta[3]`) and of pointer objects, and, on these: conversions between
  arithmetic types (not from a floating type to an integer one, which C
  does not define out of range, 6.3.1.4p1), `~`, `!`, `&`, `|`, `^`,
  comparisons (of pointers, `==` and `!=` only, 6.5.8p5), `&&`, `||` and
  `?:`, and the operators that may overflow (6.5p5) only where they
  cannot: on unsigned or floating values, or `x + 0`, `x - 0` and `x *
  1`; `/` and `%` by a constant other than 0 (and -1, signed); shifts by
  a constant less than the width, and `<<` of an unsigned value only. So
  `(g + 1) * 0`, `(g / 0) * 0`, `(g << 40) * 0`, `*p * 0`, `a[g] * 0`, `w *
  0` and `(int)d * 0`, which GCC folds to 0 as if C defined them, are
  `init.not-constant`. A floating product with a factor 0 is not folded
  (`d * 0` may be a NaN or -0.0), as GCC does not fold it. An address
  converted to an integer narrower than a pointer (`(int)&g`, `(int)(long)&g`)
  is its low bits, as GCC converts it, so the arithmetic above carries over,
  modulo 2^width (`AddrSum.bits`): `(int)(long)&g - (int)(long)&g` is 0,
  `(unsigned)((long)&g + 1) - (unsigned)(long)&g` is 1. In a signed type
  of another width than a pointer's, an operation must not overflow for
  any value of the addresses (6.5p5, `AddrSum.bound`: an extension of a
  narrower sum is bounded, an address of the type's width is not), but `x
  - x`: `(char)&g + 1 - (char)&g` is 1, but `(int)&g + 1 - (int)&g` and
  `((int)(long)&g / -1) * 0`, which GCC folds as if C defined them, are
  `init.not-constant`; and an operand that a result does not depend on
  (`x * 0`, `x % 1`, `x & 0`, `x | -1`, `x ^ x`) must be defined, as
  above (at a pointer's width, the arithmetic is as #451 has it). Such an
  integer is no
  address, neither true (`(int)(long)&g != 0`) nor converted back
  (`(long)(int)(long)&g`), and the low bits of two objects' addresses do not
  cancel out (`init.not-constant`, as GCC says). Extended to a wider type
  (`__int128`, and the integer promotion of a narrower one; a pointer
  converted to `__int128` is sign-extended, as GCC converts it), an
  integer computed from addresses is an opaque value, which cancels out
  only with an extension of the same sum (`AddrSum.exts`):
  `(__int128)(long)&g - (long)&g` is 0, `(__int128)(long)&g + 4 - (long)&g`
  is 4, `(char)&g + 1 - (char)&g` is 1, and converted back to a pointer's
  width it is the sum again (`(long)((__int128)(long)&g + 4)` is
  `pointerToInt` of `(char *)&g + 4`, and `(int *)(long)(__int128)(long)&g`
  is `&g`, `replaced` `[pointerToInt, cast, cast, intToPointer]`, as is
  `(int *)(__int128)(long)&g`, a conversion to a pointer keeping the low
  bits; an extension exposed more than once by narrowing is one part with
  the sum of the coefficients), but
  `__int128 q = (__int128)(long)&g;` is `init.not-constant`, as GCC says.
  Arithmetic is replaced by its value, by the rule (below), so the
  operands not known are not kept. A bit-field holds an integer constant (an integer-valued
  pointer converted to an integer gives its value, `(unsigned long)(void
  *)5`), or, for a `_Bool` one, `toBool` of a pointer constant (below),
  or, for one of an integer type of pointer size, as wide as a pointer
  and starting at a byte, `pointerToInt` of an address constant (or of a
  label's address), which `flat` holds as an `addr` (`labelAddr`) item at
  that byte (`struct { unsigned long b : 64; } s = { (unsigned long)&x +
  3 };`, as GCC stores it, with a relocation). The elaborator keeps such
  an address only in a bit-field aligned as a pointer, as GCC does; in a
  narrower one or one not so aligned (in a packed structure) it is
  `init.not-constant`, as GCC refuses it. A `_Bool`
  object, element or bit-field initialised from a
  pointer constant holds `toBool` of it (`static _Bool b = &a[3];`), the
  pointer kept as for a pointer object, under the same rules (6.6p9: an
  address constant, not that of a thread-local object; 6.5.6p8: `ptrAdd`
  as for a pointer). An address that may be null (that of an undefined
  weak symbol) is not allowed, and no scalar of a static initialiser names
  a thread-local object anywhere, also in a condition
  (`WellTyped.scalarAddrsOK`). Its value in `flat` is 0 for a null
  pointer, 1 otherwise (6.3.1.2). A symbol that only a later declaration
  makes weak (`extern int g; _Bool b = &g; extern int g
  __attribute__((weak));`), whose address GCC took as not null where the
  initialiser was, gives `intConst 1` instead, since the program's merged
  declarations say it may be null. The truth of a pointer constant
  (`(_Bool)p`, `!p`, `p && q`, `p || q`, `p ? x : y`) and the comparison
  of two (`==`, `!=`, `<`, `<=`, `>`, `>=`, on pointers or on addresses
  converted to integers of pointer width) are folded by one rule wherever
  a static initialiser has them, nested in arithmetic, in a member, element
  or bit-field and in the condition of a pointer constant
  (`Elab.ptrTruthE`, `Elab.ptrCompare`), to the
  values GCC folds them to (black-box tests, GCC 14; the result of a
  nested one is an integer constant, `int x = (&g == 0) + 3;` is
  `intConst 3`). The frontend folds only what it knows. A pointer
  constant is evaluated once (`Elab.ptrEval`), giving together its value,
  the first operation on its path that C does not define, and whether an
  integer constant on its path overflowed; every fold below consumes
  that one result (an integer computed from addresses carries those of
  every pointer it is computed from, `AddrSum`). The evaluation tracks
  the array each pointer points into, and the aggregate: an object, a
  member that is not an array, and a string literal are arrays of one
  element (6.5.6p7); an array that decays, a row of an array of arrays
  (`a[1]` of `int a[2][2]`) and an array member are their own arrays,
  the last member of a structure reaching the end of the object it is a
  member of (a flexible array member, with the elements a GNU initialiser
  gives it, also in the object's own initialiser: `struct F f = {
  (_Bool)(f.d + 2), { 2, 3 } };`); an element (`*p`, `p[i]`) is in
  `p`'s array and must lie in it; a pointer converted to a pointer to a
  character type or `void` from another, and one converted from an
  integer computed from an address (`(int *)(long)a`), may reach every
  byte of its object (6.3.2.3p7, as the interpreter has it). An address
  is *known* when every step of pointer arithmetic on its path gives an
  address in its array or just past its end (6.5.6p8: `a + 5 - 4` is not
  known for `int a[4]`, nor `a[0] + 3` for `int a[2][2]`, nor `(int
  *)((long)(a + 3) - 4)`), the address of a function or of an object of
  incomplete type only itself (offset 0); arithmetic on a null or
  integer-valued pointer must add nothing (`(char *)0 + 5` points to no
  object); and a pointer converted from an integer computed from an
  address is the address converted, not at an offset from it (`(int
  *)((long)a + 4)` is not an address constant, 6.6p9: a pointer object
  keeps it, as GCC does, but no fold knows it, nor a `_Bool` object's own
  conversion, which GCC refuses as not computable at load time; `(int
  *)((long)a + 4 - 4)` is `a`). The same check applies
  when an integer-valued pointer is converted to an integer narrower than
  a pointer, which folds to an integer constant (`(int)((char *)0 + 5)`
  is `init.not-constant`, #334; one as wide as a pointer keeps
  `pointerToInt` of the pointer, as above), and an integer constant on the
  path of a pointer constant whose signed arithmetic overflowed (an index,
  or an integer converted to a pointer: `(int)(void *)(INT_MAX + 1)`) is
  warned about (`const.overflow`), as in arithmetic, also in a pointer
  object's initialiser. Then:
  - an integer-valued pointer is true unless 0 (a null pointer), and two
    compare equal as their values; a label's address is true and equal to
    itself;
  - a known address is true, unless it is that of an undefined weak
    symbol (`weakUndefined`, which may be null: `!&w` is
    `init.not-constant`, as GCC says), and so is unequal to a null pointer;
  - two known addresses in one object (the same symbol, a weak one too:
    `&w == &w`) compare equal as their offsets; they are ordered by their
    offsets when they point into one array or aggregate (6.5.8p5: two
    elements of one array, two members of one structure, the bytes of an
    object as `char *`; not `a[0] < a[1]` of `int a[2][2]`, elements of
    two rows); as integers of pointer width (`(long)&a[0][1] < (long)&a[1][0]`)
    they are ordered by their offsets;
  - the known addresses of two objects or functions are unequal when they
    are at the same offset in each (`&g + 1 != &h + 1`), unless both are
    undefined weak symbols, either is an alias, or both are string
    literals one of which begins with the other's code units (which may
    share storage, 6.4.5p7: `"a" == "a"`, which GCC folds to 1, but the
    frontend gives them two objects); at different offsets they may be
    equal (one just past the end of an object may be the start of
    another, 6.5.9p6: `&g + 1 == &h`), as GCC refuses them;
  - anything else is `init.not-constant`: an address that is not known
    (`(_Bool)(a - 1)`, `a + 3 == 0`, `(_Bool)(f + 1)`, `ext + 1` of an
    incomplete array, which GCC folds as if C defined them); an ordered
    comparison of pointers not into one object (`&g < &h`, `&g > (int
    *)0`, `(int *)4 < (int *)8`; 6.5.8p5); an address against an integer
    value other than 0; the address of a thread-local object (6.6p9). The
    difference of two pointers (`&a[3] - a`) and an integer computed from
    addresses that cancel out (`(long)(a - 1) - (long)a`, `(long)a -
    (long)(a + 3)`) need known addresses too, as does an integer-valued
    pointer whose value an integer bit-field holds (`(unsigned long)((char
    *)0 + 5)`). A `_Bool` object's, element's or bit-field's own
    conversion `toBool p` (above) is not folded away: `p` is kept, and
    its arithmetic is the consumer's to check, as for a pointer object,
    so it is refused only for an address that may be null
    (`Elab.ptrTruthKept`; `_Bool b = (_Bool)(a - 1);` holds `toBool` of
    `a - 1`, and 1 in `flat`, GCC's value). Integer constant expressions (`case` labels,
    enumerators, array sizes, `_Static_assert`) do not fold them: they are
    not integer constant expressions (6.6p6), which GCC accepts only as an
    extension (with a `-pedantic` warning); nor does a `constexpr` object
    (`decl.constexpr-value`), as GCC refuses it.

  What the folding evaluates stays in the typed initialiser by one rule
  (#367): a pointer constant it evaluates is kept, as a pointer constant
  (with the conditions on its path folded likewise, its integer operands
  folded to integer constants and its named constants replaced by their
  values), where it is evaluated; arithmetic it evaluates is replaced by
  its value, an arithmetic constant, wherever it is. So a conditional
  whose condition is constant (6.5.15p4: the condition is evaluated, and
  only the selected arm) stays a conditional, `cond c sel null` or `cond
  c null sel`: `sel` the selected arm, folded; the other arm, which is not
  evaluated and need not be constant (`1 ? &g : p`), replaced by a null
  pointer of its type (`nullToPointer` of `intConst 0`, or `intConst 0` of
  type `nullptr_t`), at its position; and `c` the condition, kept as the
  pointer constant it is when it has a pointer type or `nullptr_t` (`static
  F p = &f ? f : 0;` keeps `&f`, and `(void *)f`, `(F)1`, `(F)&obj` and
  `(F)(void *)0 ? 0 : f` their conditions, at file and block scope, in
  members and elements, and under `toBool` and `pointerToInt`), so that a
  consumer walking the initialiser sees it, and as the integer constant 1
  or 0 (of type `int`) when it is arithmetic (`1.0i ? &a : &b`, `!f ? 0 :
  &x`, `(&x && &y) ? &x : 0`). Arithmetic is folded the same way
  everywhere else: an arithmetic scalar is its value (`int x = (&g == 0) +
  3;` is `intConst 3`, `int y = (F)1 != 0;` is `intConst 1`), as are the
  offset of a `ptrAdd` and the operand of an `intToPointer`, and the
  operands of `!`, `&&`, `||`, comparisons and conversions in them are not
  kept. (The comma operator is not in a static initialiser: GCC refuses it,
  `init.not-constant`, and so does the frontend.) A consumer that needs
  what an arithmetic part was computed from reads the typed source tree,
  whose static scalar keeps the expression as written next to its value
  (`Init.scalar e value pointer key`, *Lowering*). A `nullptr_t` value
  converted to a pointer (`nullToPointer` of an operand of type
  `nullptr_t`) has its operand folded as a pointer constant (`(int *)(1 ?
  nullptr : n)` keeps `cond 1 nullptr nullptr`, without the arm `n`, which
  is not evaluated); an operand that is not constant, a `nullptr_t` object
  read (`(int *)n`, which GCC accepts, every such value being null, C23
  6.3.2.4), is replaced by its value, `intConst 0` of type `nullptr_t`.
  An integer of pointer width computed from addresses (`Elab.addrSum`,
  above) whose value is an address is written back as `pointerToInt` of a
  pointer constant of that address (and a pointer converted from one, `(int
  *)((long)&x + 4)`, as that pointer constant): the operand of the
  `pointerToInt` the address came from, folded, or, at another offset, that
  operand converted to `char *` plus the offset; the integer arithmetic and
  conversions it was computed with are not kept (arithmetic, by the rule).
  The pointer conditions of the conditionals it selected an operand of are
  kept around it, in the order evaluated, the first outermost: `c ? q :
  (T)0` for a true condition `c`, `c ? (T)0 : q` for a false one, with `q`
  the pointer constant and `T` its type (`long a = &x ? (long)&y :
  (long)&z;` is `pointerToInt` of `&x ? &y : (int *)0`; `(&x ? (long)&s :
  0) - (&f ? (long)&s : 0) + (long)&y` keeps `&x` and `&f` around `&y`,
  although `&s` cancels out). An integer computed from addresses whose
  value is an integer is that integer (`intConst`), its conditions not
  kept, by the rule; converted to a pointer, it is that integer-valued
  pointer (`(int *)((long)&x - (long)&x)` and `(int *)((int *)(long)0 ?
  (long)&x : 0)` are `intToPointer` of `intConst 0`, as GCC folds them,
  #629). A kept condition on the
  address of a symbol that only a later declaration makes an undefined
  weak one (`extern int g; int *p = &g ? &x : 0; extern int g
  __attribute__((weak));`, whose address GCC took as not null where the
  initialiser was) is the integer constant 1 instead, as a `_Bool`
  object's `toBool` of it is (above); the conditions are repaired from the
  innermost out, so that a condition whose own condition was such an
  address is known (`(&g ? &h : 0) ? &x : 0`, with `g` and `h` both made
  weak later, is `cond 1 &x null`). `--emit=c` prints a kept condition
  that names a symbol the program declares weak as its truth, `1` or `0`:
  the output declares the symbol weak before the initialiser (`void
  f(void); int *p = f ? &x : 0; __attribute__((weak)) void f(void) {}`),
  where GCC would refuse its address in a condition as not constant. An `asm` immediate
  (*Inline assembly*), which is not a static initialiser, keeps the
  earlier form: its pointer conditions folded to 1 or 0 too, and the
  conditional, when its selected arm has its type, that arm alone, since
  GCC takes the operand as an immediate by its selected arm
  (`Expr.plainAddress`). The checker evaluates a kept condition as it does
  any condition of a pointer constant (`ptrVal`); lowering, the
  interpreter and `--emit=c` give the same data as before;
- `flat`, a list of `DataItem`s laid out consecutively from offset 0,
  covering the object exactly: `zeros n`, `int width value` (1, 2, 4 or 8
  bytes, little-endian), `float32 bits`, `float64 bits`, `float80 bits`
  (an x87 `long double`: 16 bytes, the 10 of the pattern then 6 zero bytes
  of padding), `float128 bits` (a binary128 `long double`) and `addr symbol
  offset` (pointer-sized), and `labelAddr function label` (pointer-sized:
  the address of the label `label` of the function with symbol
  `function`, *Labels as values*). Padding is zero, zero values are zero runs,
  adjacent zero runs are merged, and bit-field storage is given byte by
  byte, but for an address a bit-field holds, an `addr` or `labelAddr`
  item. A 16-byte integer (`__int128`) is two 8-byte items, the less
  significant first. A complex value is two `float32` or `float64` items,
  the real part first;
- `freeFloat`, optional: where the evaluation of the initialiser's source
  expression performed its first floating operation whose result C does
  not determine (an operation that is not exact with a NaN result or a
  signalling-NaN operand; the exact operations, `-x`, `fabs`, `copysign`,
  `conj` and a conversion to the operand's own format, never count;
  `docs/INTERP.md`, *Free floating results*).
  The interpreter reports it for the run; a core may ignore it;
- `flexCount`, default 0: the number of elements a GNU static initialiser
  gives the object's flexible array member (GCC's extension; the object is
  a structure whose last member is a flexible array). When it is nonzero,
  `typed`'s last member entry is an `array` of `flexCount` elements or a
  `string` of `flexCount` code units, and `flat` covers the object's
  extent, `sizeof` of the structure plus `flexCount` times the element
  size, rather than `sizeof` alone. The extent is at most the target's
  largest `ptrdiff_t`, as every object's size is (`WellTyped`; the JSON
  decoder rejects a larger `flexCount` or extent). The object occupies the
  whole extent; an access past it is undefined. `flexCount` is 0 for every
  other object.

A GNU static initialiser for a flexible array member is accepted for a
file-scope object and a block-scope `static` one whose type is the
structure itself, in GNU dialects and under `__extension__`; ISO modes
reject a nonempty one (`init.flexible-member`, as `-pedantic-errors`
does). The element count is the initialiser's: the last element
initialised plus one, or the string's length including its terminating
null. A later initialiser of the whole member replaces an earlier one, its
elements and their count, except empty braces, which (as in GCC) override
nothing: `{ .d = "abc", .d = {} }` gives the four elements of `"abc"`.
Inside the initialiser the member keeps its declared, incomplete type
(`sizeof v.d` is an error there as elsewhere). An automatic object's is an error (`init.flexible-nonstatic`), as
in GCC. A flexible array member initialised as a member of an enclosing
object (a structure member, a union member or an array element) or in a
compound literal is not supported (`unsupported.flexible-init`).

An object of atomic type is initialised as its non-atomic type; the
initialisation is not an atomic operation (7.17.2.1p2), in static and
automatic storage alike. A thread-local object's initialiser gives the
initial value in every thread; the address of a thread-local object is not
an address constant (it differs between threads), so it cannot appear in
a static initialiser (`init.not-constant`).

A tentative definition has no initialiser; it is zero-initialised. A
block-scope `static` object without an initialiser gets an explicit zero
one.

Arithmetic constant expressions in static initialisers are folded exactly:
integers with the target's wrap-around, floating values by IEEE arithmetic
(`lean-hardware-float`'s C view: correctly rounded to nearest, ties to
even), except that an invalid operation gives the quiet NaN with an empty
payload that GCC's folding produces on both targets: positive for `+` and
`-`, with the sign of the product of the operands' signs for `*` and `/`. Complex constant expressions fold as GCC
folds them: addition, subtraction, negation and the mixed real/complex
operations part by part, as above; the product and quotient of two complex
constants (and a real constant divided by a complex one) exactly, each
part rounded from its exact value to the format's precision with an
unbounded exponent range and then to the format (so a subnormal part is
rounded twice, as GCC does; overflowing to an infinity), with
the sign of a zero part as the formula `(ac - bd) + (ad + bc)i` or
`((ac + bd) + (bc - ad)i) / (c² + d²)` gives it in IEEE arithmetic on the
exact products. A complex `*` or `/` with an infinite or NaN operand part,
or a division by zero, folds as GCC folds it (black-box tests, GCC 11, 13
and 15 agreeing), which differs from its run-time results: the same formula
on extended reals, exactly (`0 × ∞` and `∞ - ∞` are NaNs, a finite part
rounded as above), and then, when both parts are NaNs, C11 G.5.1's
recovery of infinities (Examples 1 and 2, as at run time, but exactly). A
NaN part is the positive quiet NaN with an empty payload. When a part adds
infinities of opposite signs and the other part is not a NaN, that part is,
for a product, `ad` in the imaginary part `ad + bc` when `a` and `c` are
infinite and `b` finite, and otherwise a NaN; for a quotient, computed from
the boxed numerator of G.5.1 (`box(v)` is `copysign(isinf(v) ? 1 : 0, v)`):
`∞ × (box(a)c + box(b)d)` for the real part and `∞ × (box(b)c - box(a)d)`
for the imaginary part, a NaN when that is zero (black-box tests on about
4700 such operations, GCC 11, 13 and 15 agreeing;
`tests/staticdata/complex-opposed-inf.c`).

## Attributes

These attributes are honoured:

- `aligned`, `packed` (on structures, unions, their members and enums),
  `noreturn`, `section`,
  `weak`, `alias`, `visibility`, `used`, `unused`, `always_inline`,
  `noinline`, `gnu_inline` and `tls_model`;
- `mode`, for the integer modes and the `float` and `double` modes, also
  spelt `__TI__` and so on (GCC 11, 13 and 15 agree, checked with
  `_Generic`). `QI`/`byte`, `HI`, `SI`, `DI`, `TI`, `word` and `pointer`
  on an integer type select the integer type of that size with the
  declared type's signedness: `signed char`, `short`, `int`, `long` or
  `__int128`, or their unsigned versions (plain `char` has the target's
  signedness, so `char` with `mode(TI)` is `unsigned __int128` on AArch64).
  glibc uses `mode(__word__)` in `<sys/types.h>`. The argument is an
  identifier: a parenthesized one, `mode((QI))`, is rejected
  (`attr.bad-argument`), as GCC rejects it (#514). `SF` and `DF` on a real
  floating type (`float`, `double`, `long double`) select `float` and
  `double`, as libgcc-style code spells them (`typedef float SFtype
  __attribute__((mode(SF)))`); the qualifiers stay. On a parameter the mode
  gives the declared type, before its adjustment, so it changes the
  prototype (`double __attribute__((mode(SF))) x` is a `float`
  parameter); on a function, declared or defined, it applies to the
  function. In a type name (of a cast, `sizeof`, `_Alignof`, a compound
  literal, a `_Generic` association, `typeof`, ...) it applies as in a
  declaration (#351): `sizeof(int __attribute__((mode(QI))))` is 1. A mode
  applies to the type it annotates, as in GCC 14: one among C23 attributes
  after the type specifiers to the type they specify, before any
  declarator derives from it (`int [[gnu::mode(QI)]] a[2]` is a `signed
  char [2]`), and a GNU one at the start of a parenthesised declarator to
  the type that declarator derives from (`int (__attribute__((mode(QI)))
  *p)` is a `signed char *`, `sizeof(int (__attribute__((mode(QI)))
  [2]))` is 2); the others apply to the declared type, so on an array or
  pointer they are rejected, as GCC rejects them. On an atomic integer
  type a mode applies to the integer and the result is atomic (`_Atomic
  int __attribute__((mode(QI)))` is `_Atomic signed char`). With several modes on one declaration, each applies to the
  type the ones before it give, in GCC's order (GCC 11 and 15, checked
  with `_Generic`): those of C23 attributes after the type specifiers,
  then the declarator's, then those after it, then those before a
  declarator other than the first, then the specifiers', whose runs of
  consecutive attributes apply from the last to the first. So the
  specifiers' mode wins (`int __attribute__((mode(QI))) x
  __attribute__((mode(HI)))` is a `signed char`; #135), and each mode must
  suit the type it applies to. GCC rejects a floating mode on any other type, and an integer
  mode on a floating or complex type (`attr.mode-type`). An integer mode on `_Bool`, an enumeration or a
  pointer, and every other mode, including the other floating modes (`HF`,
  `XF`, `TF`, ...), the complex modes (`SC`, `DC`) and the vector modes, is
  rejected (`unsupported.attribute`): those would need types PLAN.md does
  not support. The AST records only the type the mode gives; an embedder
  that wants no mode to change a type rejects them with `--reject=mode`
  (`docs/INTERFACE.md`, *Elaboration profiles*; #114);
- `common` and `nocommon`, on objects (*Objects*, `GlobalVar.common`);
- `transparent_union`, on a union's definition or glibc's typedef of an
  untagged union (*Transparent unions*).
- `may_alias`, on typedefs, declarations, pointer declarators, type
  names and structure or union definitions (*Types*, *May-alias types*;
  #480), where it was ignored with a warning before.

`FunctionDecl.noreturn` records the `noreturn` that GCC 14 applies
(black-box tests with `__builtin_has_attribute`, the warnings and the
behaviour at `-O0` and `-O2`; #379). `_Noreturn`, `[[noreturn]]` and
`[[_Noreturn]]` (also spelt `[[__noreturn__]]`) always apply where they
appertain to the function. A GNU `noreturn` (`__attribute__((noreturn))`,
`[[gnu::noreturn]]`) conflicts with `pure`, `const`, `returns_twice`,
`warn_unused_result`, `malloc`, `alloc_size` and `alloc_align`: of these
attributes and `noreturn`, the first one that applies to the function,
over all its declarations, wins, and GCC ignores the other with a warning
(`attr.ignored`: "ignoring attribute 'noreturn' because it conflicts with
attribute 'pure'"). Each conflicting attribute applies only where GCC
does not ignore it: `warn_unused_result` not on a function returning
`void`, `malloc`, `alloc_size` and `alloc_align` only on one returning a
pointer, and `alloc_size` and `alloc_align` only when each argument is an
integer constant that is the position of a parameter of an integer type
(possibly atomic) other than `_Bool`, or, for a function without a
prototype, any integer constant but 0; a `malloc` deallocator's position
argument must be that of a pointer parameter of the deallocator (any but
0 for one without a prototype). A `malloc` deallocator that is not a
function, and one without a position argument that does not take a
pointer first, are errors as in GCC (`attr.bad-argument`); one written as
another expression than a function's name (possibly in parentheses, or
after `&` or `*`) is not supported (`unsupported.attribute`). Within one declaration
GCC applies the attributes in this order: the C23 attributes after the
declared name; those of the declarator, from its outermost part to its
innermost; those after the declarator; those before a declarator other
than the first; the GNU ones among the declaration specifiers, from the
last run of consecutive attributes to the first; and last the C23
attributes at the start of the declaration (so `[[gnu::pure]]
__attribute__((noreturn)) int f(void);` is `noreturn`). A GNU attribute
of the declarator appertains to a type, which GCC ignores `noreturn` and
the conflicting attributes on (with the warning "'noreturn' attribute
does not apply to types"), when the declarator it precedes, inside any
parentheses, derives a pointer, or has a function or array suffix with
C23 attributes before any pointer: `int (__attribute__((noreturn))
*f(void));`, `int *__attribute__((noreturn)) *f(void);` and `int
*__attribute__((noreturn)) f(void) [[gnu::unused]];` are not `noreturn`,
but `int *__attribute__((noreturn)) f(void);`, `int
(*__attribute__((noreturn)) f(void));` and `int
*__attribute__((noreturn)) f [[gnu::unused]] (void);` are. A C23 attribute after a
pointer, the parameters, the brackets of an array or a type specifier
appertains to a type (`int f(void) [[gnu::noreturn]];` is not
`noreturn`; `[[noreturn]]` there gets "'noreturn' attribute ignored").
GCC's built-in functions carry their own attributes, before any
declaration's: the 1038 functions of `Elab/BuiltinRivals.lean`, 464
library names (in the GNU dialects; fewer in the ISO ones, `strdup` from
C23 only) and 574 of the built-ins' own spellings (`__builtin_abs`,
`__builtin_setjmp`, in every dialect), found by
black-box tests of GCC 14 with `scripts/probe-builtin-rivals.sh`, which
regenerates the table, have one that conflicts with `noreturn` (`abs` is
`const`, `strlen` `pure`, `calloc` `malloc`), so `__attribute__((noreturn))
int abs(int);` is not `noreturn` ("ignoring attribute 'noreturn' in
declaration of a built-in function 'abs' because it conflicts with
attribute 'const'"). As in GCC, the built-in's attribute applies to the
first declaration of the name whatever its type, and stays for the later
ones if that declaration has external linkage, is not a definition
without a prototype (`int abs(x) int x; { ... }`), and has the built-in's
type (or one GCC matches with it: an integer type of the same size, a
declaration without a prototype compatible with it, variadic only where
the built-in is); after a `static` first declaration, or one of a
certainly different type (another number of parameters, an arithmetic
type of another size or kind, no prototype for a variadic built-in or
one taking `float`), GCC drops it, and with it the attributes of that
declaration that conflicted with it, and a later `noreturn` applies. A
built-in that is `noreturn` itself (`__builtin_unreachable`, the
`builtinNoreturnNames` of the table) stays `noreturn` on a declaration
whose `noreturn` GCC ignores. For a first declaration of another type that GCC's
matching may or may not accept (other pointer types, enumerations,
`_Float128` and the like), a later GNU `noreturn` is rejected
(`unsupported.attribute`). (The frontend has no `-fno-builtin` or
`-ffreestanding`, under which GCC has no such built-in functions; it
behaves as GCC does without them.)

The numbers of arguments of the GNU attributes GCC knows on every target
are checked as GCC 14 checks them, wherever GCC processes the attribute
(`gnuAttrArities` in `Syntax/Attr.lean`, with a few more on x86-64,
`x86AttrArities`; #376): `noreturn(1)` and
`format(printf, 1)` are rejected (`attr.bad-argument`, "wrong number of
arguments specified for 'noreturn' attribute"), also spelt `__noreturn__`
and `[[gnu::noreturn]]`. In C23 syntax GCC also rejects parentheses around
nothing (`[[gnu::aligned()]]`) and any for an attribute that takes no
arguments (`[[gnu::noreturn()]]`), and so arguments to `[[noreturn]]`,
`[[_Noreturn]]`, `[[maybe_unused]]` and `[[fallthrough]]`, and anything
but one string literal to `[[deprecated]]` and `[[nodiscard]]` (also
spelt `[[__deprecated__]]` and `[[__nodiscard__]]`). These C23 checks
apply wherever the attribute is written, even on a statement, where GCC
then ignores it (`[[gnu::noreturn(1)]] return;` is rejected), while GCC
counts the arguments only where it processes the attribute: on a
declaration with a declarator, a label (`l: __attribute__((unused(1)));`
is rejected) and, on a statement, `assume`; on a label GCC 14 also
rejects, with a number of arguments it accepts, `aligned` and
`warn_if_not_aligned` ("alignment may not be specified for 'l'",
`attr.label-attribute`; not when an argument is in error, `l:
__attribute__((aligned (missing)));` being only "'missing' undeclared",
nor for 0, which GCC ignores with a warning, `attr.ignored`),
`section` (`attr.section-not-allowed`), `mode` of an identifier
(`attr.mode-type`; another argument, `mode ("QI")`, is ignored with a
warning),
`strict_flex_array`, `vector_size` and `designated_init`
(`attr.label-attribute`), each with GCC's message, which the frontend
accepted (#550); not on another statement
(`[[gnu::section]];` is accepted), nor among the specifiers of a
declaration that declares nothing but a tag
(`__attribute__((noreturn(1))) struct T;`), whose GNU attributes GCC
ignores silently. The C23 checks of a statement's attributes include those
GCC knows on x86-64 only (`ms_hook_prologue`, ...) when the target is
x86-64 (`[[gnu::ms_hook_prologue(1)]] return 0;` is rejected there and
ignored with a warning on AArch64, as by GCC 15 there; #389).

GNU attributes at the start of a block item that are not followed by `;`
(alone or among C23 attributes) begin a declaration, as in GCC 14 (#389):
`__attribute__((unused(1))) f();` is a declaration of `f` with no type
specifier (`decl.implicit-int`, a warning with `-fpermissive`), whose
attribute is checked, not an expression statement, and
`__attribute__((unused)) L: ;` is rejected. Before `;` they are an
attribute statement, and after a label's `:` they are the label's. C23
attributes alone begin a statement or a declaration as the tokens after
them do.

**`assume`** (#520). GCC 14's `assume` attribute (`__attribute__((assume
(e)))`, `[[gnu::assume (e)]]`, also spelt `__assume__`) is GCC's on a null
statement, the attribute statement `__attribute__((assume (e)));`. Its
argument is a conditional expression (`assume (x = 1)` is a syntax error,
"expected ')' before '=' token", and `assume ((x = 1))` is not), and is
typed as GCC types it, not evaluated: a name not declared there is an
error (`expr.undeclared`), as is the address of a `register` object, and
side effects and calls are accepted, but a label it takes the address of
or jumps to must be defined in the function (`stmt.undefined-label`).
GCC types every argument, whatever their number, and wants exactly one
(`attr.bad-argument`, "wrong number of arguments specified for 'assume'
attribute") on a null statement, a label, a declaration and a member, but
not on another statement (`[[gnu::assume (x, y)]] return x;`) nor on a
declaration that declares only a tag or on a tag's specifier without a
body (`struct __attribute__((assume (1, 2))) T *p;`), where it ignores the
attribute without counting them (and without a warning, on those
declarations). On a null statement its one argument must have
scalar type, and is not converted from an array or a function first, with
GCC's messages (`expr.type`: "used struct type value where scalar is
required", "used array that cannot be converted to pointer where scalar
is required", "void value not ignored as it ought to be"; a function
designator, on which GCC 14 crashes, is rejected too). GCC types the
argument wherever the attribute is written, and ignores the attribute
anywhere else, with a warning (`attr.ignored`), and so does the frontend:
on a label (`l: __attribute__((assume (e)));`), before an expression
statement or another statement (`[[gnu::assume (e)]] return x;`, whose
attributes the syntax tree keeps, `Syntax.Stmt.attributed`), on the
expression statement that gives a statement expression its value, and on
a declaration, at file scope or in a block, in any of its attribute
places. The standard `[[assume (e)]]`, which GCC 14 does not know, is
ignored, its argument not typed (GCC warns, as it does for every C23
attribute it ignores on a statement, which the frontend ignores
silently). The argument is kept in
the typed source tree (`WrittenPart.attrExpr` of `assume`, with each
argument's index) and
dropped by lowering, as GCC drops it (at `-O0`; it otherwise only assumes
it): the AST is as without it. So typing it changes nothing in the
program: the external objects and functions it names are not used by it,
the automatic objects whose address it takes keep `notRegisterable` as
they were, and what it declares (in a statement expression or a compound
literal) is not part of the program (`typedOnly`); a redeclaration in it
of an object or a function adds no declaration and no alignment to it
(GCC applies an `aligned` attribute there, `extern int g
__attribute__((aligned (32)))` in a statement expression of the argument
aligns `g`: the frontend does not, keeping the AST as without the
argument). The labels it defines and the jumps and label addresses in it
are kept for the function's checks. Unlike in GCC, a tag,
an enumerator or an implicit declaration of a function in it is not in
scope after it (`__attribute__((assume (sizeof (enum E { A }))));` does
not declare `A` for later code), as in C23 `va_start`'s second argument.
An error in it does not end the declaration or the statement it is on.
The arguments of GNU `fallthrough` (`__attribute__((fallthrough (e)))`,
which GCC 14 accepts with a warning, `attr.ignored`: "'fallthrough'
attribute specified with a parameter") are typed and kept the same way
(`WrittenPart.attrExpr` of `fallthrough`), every one, of any type and not
evaluated, wherever the attribute is written (#544): an undeclared name,
an implicit declaration of a function, the address of a `register` object
or of a label the function does not define is an error there, as in GCC
(`__attribute__((fallthrough (missing)));` was accepted with the warning
only). The C23 spellings take no argument (a syntax error). The
arguments of all the GNU `assume` and `fallthrough` attributes of a
statement, and those of one such attribute of a declaration, are typed in
one scope, in order: what one declares is in scope in those after it, as
in GCC (`__attribute__((fallthrough (sizeof (enum { K = 1 }), K)));`,
Codex review of #544), and an argument in error is undone alone, the
others typed all the same.

So are the arguments of every other GNU attribute GCC 14 knows
(`Syntax.gnuAttrKnown`; `__attribute__` or `[[gnu::...]]`) where GCC
ignores it, typing them (#548; `Syntax.ignoredAttrArgs`, kept as
`WrittenPart.attrExpr` of the attribute, by its name without `__`): on a
statement or a label (`__attribute__((hot (missing)));` is an error,
"'missing' undeclared"; the frontend accepted it), before the tag of a
structure, union or enumeration specifier without a body, and alone in a
parameter list. An identifier GCC takes as one is not typed: the first
argument of `access`, `cleanup`, `format` and `mode`
(`__attribute__((format (printf, missing, 2)));` is an error for
`missing` only); nor are the arguments of an attribute GCC does not know
(`foo (missing)`), or of a `[[gnu::...]]` one whose C23 syntax GCC
rejects. Before the tag of a specifier without a body, GCC 14 ignores
every GNU attribute, silently, whatever it is and its number of
arguments, even when the definition follows (`struct
__attribute__((packed)) T; struct T { char c; int i; };` is not packed):
so does the frontend (`struct __attribute__((hot (1))) T *p;`,
`transparent_union` and `mode (DI)` there were rejected, `may_alias` and
`hot` warned about). There the arguments but `assume`'s are typed in
place, as an unevaluated operand is (their uses exempted, the objects
they declare in a function dropped), as `aligned`'s were before: a tag or
an enumerator they declare is in scope after them, as in GCC (`struct
__attribute__((aligned (sizeof (enum { K = 1 })))) T *p; int x = K;`),
but at file scope the string literals and objects with static storage
they make are not the program's: a compound literal among them there is in the
typed source tree's source-only storage (`sourceOnly`), as one in a
generic selection's other association is, and makes no object (as in GCC,
#550; it was an unused object of the program). GNU attributes alone in a parameter list are an
empty one, `()` (`Syntax.Params.empty` keeps them): `int f
(__attribute__((unused)));` declares `int f ()`, and in an abstract
declarator `int (__attribute__((unused)))` is the function type `int
()`, as in GCC (it was taken as `int`, and `int (*) (__attribute__
((unused)))` rejected).

A C23 attribute in a declarator appertains to the identifier before it,
to the array or function suffix before it, or to the pointer of the `*`
before it (`int *[[gnu::unused]] p;`); GCC 14 rejects one anywhere else
in a declarator, and so does the frontend (`parse.expected`, #389):
after a parenthesised declarator (`int (g) [[gnu::unused]];`, also for a
member or a local), right after the `(` of one (`int ([[gnu::unused]]
g);`), after the GNU attributes or `asm` label of an init-declarator, and
before a later declarator (`int a, [[gnu::unused]] b;`).

Attributes that change the ABI, the type system or the program's behaviour
are rejected with `unsupported.attribute`. This includes `vector_size`,
`ms_abi`, `regparm`, `cleanup`, `constructor`,
`hardbool` and `strub` (`rejectedAttrs` in `Elab/Types.lean` has the full
list). `aligned` on a typedef or at a pointer declarator gives the type
an alignment (*Types*: aligned types). At the start of a parenthesised
declarator (GCC 14 and 11, also 13 and 15, black-box tests; #543), it
applies to the declared entity when the parentheses hold just its name
(`int (__attribute__((aligned(32))) x);`, in more parentheses too), but
not to a function, which GCC leaves as it was (`void
(__attribute__((aligned(32))) g)(void);` gives `__alignof__ (g)` 1, and
with an `aligned (4)` elsewhere on it 4; at block scope and on a typedef of
a function type too); otherwise it gives the type the declarator derives
from the alignment, as a typedef's does (`int (__attribute__((aligned(32)))
*p)` is a pointer to an `int` aligned to 32, `__alignof__ (p)` 8 and
`__alignof__ (*p)` 32; `int (__attribute__((aligned(32))) a[2])` an array
of them, an error; `int (__attribute__((aligned(32))) f(void))` a function
returning one), dropped on a function type, where GCC's alignment shows
nowhere (`void (__attribute__((aligned(32))) *fp)(void)`), and not supported
(`unsupported.attribute`) where it lowers the type's alignment or the type
is `void`, another incomplete type or variably modified. The attributes of
a declaration there before a pointer declarator appertain to the
pointed-to type, and GCC ignores them, with a warning (`int
(__attribute__((weak)) *p);` declares a `p` that is not weak: `section`,
`alias`, `weak`, `visibility`, `used`, `always_inline`, `noinline`,
`gnu_inline`, `tls_model`, `common`, `nocommon` and `transparent_union`,
`attr.ignored`); before a function or array declarator they apply to the
declaration (`void (__attribute__((weak)) g(void));` declares a weak
`g`). On a typedef of an untagged
structure or union that the declaration defines and no other declarator
of it names (glibc's `__pthread_unwind_buf_t`), it raises the composite's alignment
instead, without changing its size, as in GCC; an array of it is then an
error if the size is not a multiple of the alignment. (This is the one
composite whose size need not be a multiple of its alignment.) In
`typedef struct { ... } A __attribute__((aligned(16))), B;`, where GCC
gives `B` the natural alignment, `A`'s type has the alignment and the
composite keeps its own, and so does an aligned typedef of an earlier
typedef's untagged structure (`typedef S AS __attribute__((aligned(16)));`),
which leaves `S`, and an earlier `_Alignof (S)`, unchanged. On a
parameter, `weak`, `alias`, `visibility`, `used`, `tls_model`,
`always_inline`, `noinline`, `gnu_inline`, and `noreturn` unless the
parameter is a function pointer, are ignored with a warning
(`attr.ignored`), as GCC ignores them. Any other
attribute is ignored with a warning (`attr.ignored`). C23 standard
attributes are accepted without one. Warnings from system headers are not
reported.

## `--emit=layout`

A line-oriented dump of the tables, which the cross-checks read
(`tests/layout/crosscheck.py`). It has one line per fact:

```
composite DESIG size N align N [alias N] [transparent]
member DESIG PATH offset N size N|flexible
bitfield DESIG PATH bit N width N signed 0|1 unit OFFSET SIZE inunion 0|1
enum TAG size N compatible TYPE
enumerator NAME value N type TYPE
scoped composite <struct|union> TAG
scoped enum TAG
scoped enumerator NAME
```

- `DESIG` is `struct TAG` or `union TAG` for a tagged, complete composite
  declared at file scope, or `type T` for an untagged one that a
  file-scope typedef or object reaches through pointers and arrays. `T` is
  a GNU C type without spaces that denotes it, such as
  `__typeof__((0,(*(T*)0)))`. One reached without an aligned typedef
  (*Types*: aligned types) is preferred; when only aligned typedefs reach
  the composite, `T` goes through one, and `alias N` gives the alignment
  N that GCC's type `T` then has (GCC keeps an aligned typedef's
  alignment in the type of the comma, and no expression drops it), so
  `_Alignof (T)` is the larger of N and the composite's own.
  `transparent` marks a transparent union (*Transparent unions*): GCC's
  debugging information describes one that a typedef makes transparent
  (glibc's `__SOCKADDR_ARG`) without its members, which the inventory
  check allows.
- Only complete enums declared at file scope get `enum` and `enumerator`
  lines.
- The `scoped` lines list the complete composites, enums and enumerators
  declared outside file scope in a parameter list, which a file-scope
  program cannot name; the inventory check uses them. Types declared inside
  a function body (`Composite.inFunction`, `EnumInfo.inFunction`) are local
  to it and not listed.
- `size` is the size of the member's type, or `flexible` for a flexible
  array member.
- `unit` is the storage unit of a bit-field, in bytes from the start of the
  object. `inunion` is 1 when some composite on the path is a union.
- A `PATH` reaches members through anonymous members and through named
  members of untagged structure or union type (`a.b`). It is a valid
  `offsetof` designator.
- For a bit-field, `bit` is the position of its first bit from the start of
  the object, counting bit `k` as bit `k mod 8` of byte `k / 8`.

## `--emit=c`

`--emit=c` prints the elaborated program as C, for GCC with `-std=gnu17`
(`-std=gnu2x` for C23 input). It is a debugging and differential-testing
aid (`tests/emitc/run.sh`), printed by `LeanCFrontend.Emit.emitC`. The
output depends only on the program, so it is deterministic. For a target
with host-compiler options (`Target.ccFlags`: `-mlong-double-64` for
`x86_64-linux-ldbl64`) GCC must be given them too: the header comment
names them, and the output for `x86_64-linux-ldbl64` begins with a
`_Static_assert` that `long double` is binary64 (8 bytes, aligned to 8,
`__LDBL_MANT_DIG__` 53), so that compiling it without `-mlong-double-64`
fails with a message that says so. Its `long double` constants are
written with the suffix `L` (`__builtin_nanl("")` for a NaN).

### Layout of the output

1. A comment naming the target and dialect (and the host-compiler
   options, if any), the `long double` assertion on
   `x86_64-linux-ldbl64`, and
   `typedef __typeof__(((__builtin_va_list *)0)[0][0]) __lcf_va_tag;`, the
   name under which composite 0 (the structure behind `__builtin_va_list`)
   is printed. When the program has `bits` types (GCC's integer types of
   bit-field widths), a structure `__lcf_bits` with a bit-field member for
   each, `unsigned long __u40 : 40;` (of its carrier type), so that the
   type is spelled as the type of a comma expression ending in that member,
   `__typeof__((0, ((struct __lcf_bits *)0)->__u40))`, which GCC gives the
   type of the field (as the elaborator does). The structure is defined
   only for these `typeof` operands: elaborating the output adds it to the
   composite table, and printing that program again defines it anew rather
   than printing it as one of the program's composites. The promotion of a
   bit-field's value to its `bits` type, and the default argument promotion
   of a value of a `bits` type, are implicit, as in the source; a `case`
   value of a `bits` controlling type is a constant of its carrier.
   When the program has elementwise builtins (`Builtin.elementwise`, which
   GCC lacks), the definition of a helper for each operation and type it
   uses, `__lean_cfront_elementwise_minimum_double` and the others
   (`Emit.Elementwise`), in a fixed order; each node is printed as a call of
   its helper. A node with the `fenvAccess` flag calls the `_fenv` variant
   (`__lean_cfront_elementwise_minimum_double_fenv`), whose definition is
   printed as the output's definitions with the flag are (*The
   floating-point environment*): in the scope of `#pragma STDC FENV_ACCESS
   ON`, between the GCC pragmas that compile it without optimisation and
   with `-frounding-math`; and the call is printed as an operation with the
   flag is, its constant operands as reads of `volatile` objects and,
   where its value is discarded, stored to a `volatile` object, so that GCC
   keeps it and its exceptions at any optimisation level. A helper is `extern __inline__
   __attribute__((__gnu_inline__, __always_inline__))`: an inline
   definition only, which GCC inlines at every call (at `-O0` too) and
   never outputs, so the output defines no symbol for it, and with external
   linkage, so that an inline definition with external linkage may call it
   (C11 6.7.4p3). It computes the IEEE operation with C's operations, as
   GCC compiles them under Annex F: a NaN operand is detected with `!=`
   (which raises invalid only for a signalling NaN) and propagated with `+`
   (the first NaN operand, quietened, raising invalid for a signalling
   one), equal operands are ordered by their sign bits, and others by `<`
   or `>`; in the `_fenv` variant these operations have the flag, so they
   raise IEEE's exceptions for the interpreter too. Elaborating the output
   gives the helpers as functions (the option is not needed) and the nodes
   as calls; printing that program turns the calls of the helpers it
   defines back into the builtins (`Emit.Elementwise.raise`, with the flag
   for the `_fenv` helpers), leaves the helpers' definitions out, and so
   prints the same text.
2. The enums, each with `_Static_assert`s on its size and signedness.
3. A forward declaration of every structure and union, then their
   definitions, each followed by `_Static_assert`s on `sizeof`, `_Alignof`
   and the `__builtin_offsetof` of every ordinary member (members of
   anonymous members included). Bit-field positions cannot be asserted
   this way; the layout cross-check (`tests/layout`) covers them.
   Definitions come in dependency order (a composite after those it
   contains by value), starting from the composites with a tag in the
   output in the order of the table, then the typedef-aligned untagged
   ones: elaborating the output creates the latter at their definitions,
   after every forward declaration, so the output's own order is the same.
4. A declaration of every function.
5. A forward declaration of every object, then the definitions. The
   objects are, in this order: the string literals, the generated objects
   (below), and the globals of the program.
6. The function definitions.

The program's file-scope pragmas (`Program.pragmas`) are printed as
`#pragma` lines among the function definitions: each before the first
definition (in the order of item 6) whose position follows it, those before
the first definition after the prelude (before the enums), and those after
the last at the end. Their places relative to the types and objects are not
kept, which is why only those whose effect that cannot change are printed
as written (*Pragmas* above: the `STDC` pragmas, which only matter to the
function bodies after them), the others inert, `#pragma lean_cfront inert
...`. With file-scope `asm` they are placed by position as the `asm` are
(*Statements and automatic initialisers*, below). So a program's `GCC
diagnostic` pragmas do not apply to the output (not to the output's own
`GCC diagnostic ignored "-Wint-conversion"`, below, either).

Typedefs are expanded: every type is printed from its structure. The
typedef name a type was written with is not used. A type too large to
print in full is printed by a generated typedef name (*Generated type
names*, below).

### Names

- The identifiers of strict C that the GNU dialects make keywords (`asm`,
  `typeof`) or predefined macros (`linux`, `unix`) are made ordinary
  identifiers again at the start of the output, for those it uses: `#undef
  linux`, and `#define asm __lcf_kw_asm`. A declaration named like such a
  keyword gets an `__asm__` label, which keeps its symbol.
- Globals and functions keep their C names. An `__asm__` label is printed
  as `__asm__("symbol")` on each declaration. A control character in a
  label or attribute string is a three-digit octal escape. The other names
  of a symbol (`sharedGlobals`, `sharedFunctions`) are declared after the
  entries, each with its own type, attributes and the label, and an
  inline definition among them is printed as the others are; a reference
  through one of them is printed as that name, and each entry with its own
  attributes (`ownAttrs` when present), so that elaborating the output
  gives the symbol's attributes again (*Objects*).
- Generated names contain a `.`, which no C identifier contains: string
  literals `.str.f.N`, lifted block-scope statics `x.f.N`, compound literals
  `__compound_literal.N` (`__compound_literal.p.N` at file scope), and
  locals renamed to resolve shadowing, `x.N`. They are
  mangled: every character that cannot appear in an identifier becomes
  `_`, and a leading `.` gives `__` (`.str.f.4` is `__str_f_4`, `x.3` is
  `x_3`); a lifted static is named after its source name (`x`). If the result is already the name or symbol of something in the output,
  `_1`, `_2`, ... is appended, so the mangling never collides. Names are
  allocated in a fixed order (strings, lifted objects, enumerators, then
  each function's locals), which makes the result deterministic.
- A local that has the same name as a file-scope name of the output is
  renamed in the same way, because block-scope objects are declared at the
  start of their block (below), where they would hide the file-scope name
  for the part of the block before the original declaration.
- An enumerator whose name another file-scope name (or another
  enumerator) already has is renamed. Enumeration constants are always
  printed as their values, so the names are only for readability.
- A declaration named like a builtin (`__builtin_`, `__sync_`, `__atomic_`
  or `__c11_atomic_`; `Emit.builtinSpelt`) would hide the builtins that
  the output prints by those names where the original's declaration does
  not (a `static` function defined after the builtin's calls, whose
  declaration the output prints first; a local declared after a call in its
  block; a lifted block-scope static; one named like a builtin the output
  prints on its own, such as the `__builtin_memcpy` of an initialisation;
  #477; a declaration with external linkage after a call of the builtin,
  printed before the call, would make GCC call the symbol). So a local,
  an enumerator or a lifted object of such a name `n` is named `__lcfn`
  (with a suffix if that is taken), and an object with linkage or a
  function, another name of a symbol among them, as `__lcfn` (likewise)
  with an `__asm__` label that keeps its symbol (`static int __lcf__builtin_ctzl(unsigned long)
  __asm__("__builtin_ctzl");`).
- Tags: the first composite or enum with a given tag keeps it; later ones
  (block-scope tags that shadow) and untagged block-scope ones get
  `__lcf_anon` with a suffix. An untagged file-scope one gets
  `__lcf_anon_H`, where `H` is the 64-bit FNV-1a hash (16 hexadecimal
  digits) of its contents (`Link.compositeKey`, `Link.enumKey`: kind,
  members with their types, offsets and bit-field widths, size and
  alignment; or compatible type and enumerators), so that a compatible type
  in another translation unit, from a shared header or under another
  typedef name, gets the same tag in its output, and the two stay
  compatible (C11 6.2.7p1).
  Composites that are the type of an anonymous member are printed
  inline, without a tag.
- An identifier `__lcf_kw_asm` (or `__lcf_kw_typeof`) outside string and
  character literals is printed `asm`, which the macro turns back into
  `__lcf_kw_asm`: so elaborating the output and printing it again gives the
  same text.

### Types and layout

A composite is printed with all its members in order: bit-fields with
their widths, unnamed bit-fields, anonymous members inline, flexible array
members as `T m[]`. `packed` is printed as `__attribute__((packed))`. The
member attributes, which the table does not record, are reconstructed: each
member gets the first of no attribute, `packed`, and either of them with
`aligned(1)`, `aligned(2)`, ... for which the layout algorithm
(`Layout.placeField`) places it where the table says (its start bit, for a
bit-field) with the alignment the table gives it (`Member.align`).
`aligned(1)` is printed only on a bit-field, where it means a byte
boundary; zero-width bit-fields are included. When the members' alignments
give a smaller alignment than the table's, the composite gets
`__attribute__((aligned(N)))`. The static assertions check the sizes,
alignments and offsets; the bit positions are checked by running the
layout cross-check on the output (`tests/emitc/run.sh`).

An untagged structure or union whose size is not a multiple of its
alignment got the alignment from an `aligned` typedef (GCC aligns such a
typedef without rounding its size up). It is printed as that typedef,
`typedef struct { ... } __lcf_aligned __attribute__((aligned(N)));`
(`__lcf_aligned`, `__lcf_aligned_1`, ... are ordinary identifiers), and
named by it everywhere; composites that name it come after it.

An object or local whose alignment is larger than its type's gets
`__attribute__((aligned(N)))`. The output spells none of the program's
typedef names (its own, *Generated type names*, have no alignment), so the
alignment of an aligned type (*Types*) is not in the types it prints: the
objects and members of such a type get it with `aligned`, as above, and
the layouts are those of the original.

`may_alias` (*May-alias types*) is printed where the type has it, so the
output's accesses alias as the original's do in GCC: at a pointer level
after the `*` with the qualifiers (`double *__attribute__((may_alias))
p`); on a base type (a scalar, `void`, an atomic type, a composite or
enum named by its tag) in a parenthesised declarator, `double
(__attribute__((may_alias)) d)` and `double (__attribute__((may_alias))
*p)` for a pointer to it, and after the specifiers in a type name with no
declarator (`(double __attribute__((may_alias)) *)` is printed
`(double (__attribute__((may_alias)) *))`). A composite defined with it
is printed `struct __attribute__((may_alias)) S { ... }`. The output is a
fixed point of `--emit=c` with it, and `tests/emitc/may-alias.sh` checks
the output against GCC's own alias analysis.

### Generated type names

The elaborator shares the components of types, so a type may be
exponentially larger as a tree than in memory: in a chain of typedefs each
a pointer to a function taking and returning the one before (`typedef T0
(*T1)(T0);`, `typedef T1 (*T2)(T1);`, ...) the tree of `Tn` has about
`2^n` nodes, and printed from its structure its text would too (issue
#258). Such a type is printed by a name the output declares
(`Emit.TypeNames`):

- A type is *large* when its tree has more than 256 nodes
  (`TypeNames.limit`), counting each pointer, array, function and atomic
  node and each type without components (`int`, a composite, an enum)
  wherever it occurs: sharing is not counted. A large type is printed by
  name unless it has a `[n]` bound anywhere in it, or a `[*]` bound
  outside the parameter types of its function types. A `[*]` in a
  parameter type (the erased bound of a variably modified parameter,
  `void (*)(int (*)[*])`) is in prototype scope (C11 6.7.6.2p4), where a
  file-scope typedef may spell it, so a type with no other variable length
  array is named: a chain of typedefs each a pointer to a function of two
  of the one before, over `int (*)[n]`, is printed by one name a link
  (`tests/json/temps.c`, #445). Another large variably modified type is
  printed in full: its bounds are the block-scope objects the printer
  recomputes them into, and it is only declared where they are in scope;
  its large components without such bounds are printed by name. A type of at most 256 nodes is never
  printed by name, nor is any part of it, so the output for a program
  without large types is what it was before names were generated.
- Two types get the same name exactly when they print the same: each node
  with the same kind, qualifiers, array length, prototype and variadic
  flags (an atomic type with the same size and alignment, a type without
  components the same type), and components that print the same. The
  typedef name a type was written with and the alignments of aligned
  typedefs are not part of it, and the qualifiers of an array are those of
  its elements; a function type's qualifiers are part of it (*Qualified
  function types*). A 128-bit hash of what is printed (`TypeNames.Info.classHex`)
  finds the candidates, and a type is given the name of one only after
  checking that the two print the same (`TypeNames.samePrint`, through a
  memo of the pairs of nodes compared, so in time linear in their size
  in memory): two types with the same hash that print differently get
  different names.
- Each class is declared once, by a file-scope `typedef ... __lcf_tN;`
  printed from the class's structure, in which its large components are
  themselves printed by name (so each typedef's text is small, and the
  output is linear in the size of the program's types in memory, but for
  the variably modified types printed in full above: a chain of them,
  each a function returning the one before, over a `[n]` bound, is
  printed in full, as large as its tree; decision 69). The
  typedef comes before the first definition of a structure or union
  (item 3 of *Layout of the output*) that prints the class, or, if none
  does, before the function declarations (item 4), after the typedefs of
  the classes it names; every composite is declared before it. The names
  are `__lcf_t1`, `__lcf_t2`, ... in the order of the typedefs, skipping
  the identifiers the output declares otherwise (a program's own
  `__lcf_t1` keeps its name). In a strict dialect, a typedef that spells a
  construct accepted only after `__extension__` (an array of zero elements
  or of structures with a flexible array member, or an atomic type in
  `c99`), at any depth of what it prints (through pointers, arrays and
  function types, their parameters included, down to the classes it
  names), is preceded by it. So is the declaration of an object or member
  whose type spells one so, `__extension__ int (*f)(int (*)[0]);`.

The names depend only on the order in which the output first prints the
classes, and the classes only on what is printed, so the output is
deterministic and a fixed point: elaborating it expands the generated
typedefs (*Types*), and the elaborated program has the same types, which
print with the same names in the same order. The output for the chain of
typedefs above declares one name per link, `typedef __lcf_t8
*__lcf_t9;`, `typedef __lcf_t9 __lcf_t10(__lcf_t9);`, ...

`--emit=decls` (*Idempotence*, below) names large types in the same way,
independently, with its own counting: there variable length array bounds
are `*`, so a large variably modified type is named too, and function
types keep their qualifiers. A named type is printed as `Tk`, the `k`-th
class the listing reaches, and defined by a line `type Tk = ...` (its
structure, with its large components by name) at the end of the listing,
in the order of `k`. In the sorting key of a composite the listing does
not reach (*Idempotence*), a large type is its hash, computed without the
numbers of the composites and enums in it, which elaborating the output
may change; `--emit=decls` prints large variably modified types by name,
so its listing is linear in the size of the types in memory for these
too.

`--emit=summary` (`Elab.summaryType`, #526) prints a type as it did before
names were generated, from its structure with the typedef names it was
written with, unless that would print more than 256 type nodes (a typedef
name counting as one): such a type is printed by name instead, and so is
every part of it of more than 256 nodes as a tree, classed as
`--emit=decls` classes them (variable length array bounds are `*`, as the
summary prints them). A named type is printed as `__lcf_tK`, the `K`-th
class the summary reaches, and defined by a line `type __lcf_tK: ...` after
the listing, in the order of `K`: its structure in the summary's C syntax,
without typedef names, with the qualifiers of an array on its elements and
with its parts of more than 256 nodes by name. But a type of the listing
whose parts (its pointee, element type, return and parameter types, or
atomic type) each print with at most 256 nodes (a typedef name of an
array type counting as its dimensions too), one of them by a typedef
name, is defined as the listing would print it, with its typedef names,
when each is the file-scope typedef of its type and none begins with
`__lcf_t` (`void (P, P, ...)` for thousands of parameters of a typedef
`P` of a deep pointer type, which is not walked); two such types get the
same name exactly when their definitions are the same text with the same
structures, unions and enums in it (two `struct <anonymous>` may be
different), and `may_alias` qualifiers in the same places, and never the
name of a type defined without typedef names. So a chain of `__typeof__`
declarations without typedef names (`__typeof__(f0) (*f1)(__typeof__(f0));`,
...), whose types double as trees at each link, has a summary linear in
its length: `object f9: __lcf_t4`, ..., `type __lcf_t4: __lcf_t11 *`,
`type __lcf_t11: __lcf_t3 (__lcf_t3)`. A summary whose types all print
with at most 256 nodes is unchanged.

### Expressions

- Every conversion node is a cast to the node's type, except lvalue
  conversion and array and function decay, which C cannot spell and which
  happen implicitly; `toVoid` is `(void)`; and `toTransparentUnion`,
  which is not printed: GCC chooses the member again from the argument's
  type. Its operand is printed, as a cast to the type of the member's
  values when it is a conversion; but when the operand is an assignment,
  pointer or null pointer conversion (`assign`, `pointerToPointer`,
  `nullToPointer`) of an argument for which GCC chooses, without a
  diagnostic, a member that receives the operand's value (a pointer
  member, for a pointer operand, or one of a type compatible with the
  operand's), the argument is printed without it, as it was written, so
  that the output elaborates to the same conversion (the operand's type
  need not lead to the member the argument does: a `char *` argument
  converts to the `void *` member of `union { int *p; void *v; }`, a
  `void *` one to the `int *` member). A conversion that the argument has
  itself (`__atomic_test_and_set`'s to `_Bool`) is kept. The definition
  of a transparent union has `__attribute__((transparent_union))` after
  the keyword.
- A subscript (`deref` with `subscript`) is printed as one, `(p[i])`
  (`i[p]` as `(p[i])` too), and every other `deref` with `*`.
- Every operator is parenthesised: `(a + b)`, `(*p)`, `(s.m)`, `(f(x))`,
  except that the left operand of a binary operator of the same
  precedence (C's binary operators associate to the left) is not: `(a + b +
  c)`, so that a long chain does not nest beyond the parser's limit.
  The outermost parentheses of an expression statement, a condition or a
  `return` value are omitted. A member of an anonymous member is accessed
  directly by its name.
- Operators are printed in their C form; the operands are already of the
  types the AST's typed forms say, so C applies no further conversion.
  `ptrAdd` is `p + i` (or `p - i`) on the pointer's own type, `ptrDiff`
  is `p - q`, compound assignments, `++` and `--` keep their C form.
- Integer constants carry the suffix of their type (`5U`, `5L`, `5UL`,
  `5LL`, `5ULL`). A 128-bit constant outside the range of `long long`,
  which C has no literal for, is a cast of `unsigned long long` halves,
  `((__int128)((((unsigned __int128)1ULL) << 64) | ((unsigned __int128)0ULL)))`,
  and one in that range a cast of a constant (`((__int128)5)`); a constant of a type narrower than `int`, of an enum
  type or of a `bits` kind is a cast (`((short)5)`, `((enum E)1U)`). A negative constant is a
  negation (`(-5)`), the most negative one `((-2147483647) - 1)`.
- `sizeofType` and `alignofType` are `sizeof (T)` and `__alignof__ (T)`
  (with `__extension__` for `void` and function types), so that the output
  elaborates to the same nodes, and `vlaSizeof` is its size expression
  (`sizeof (T)` would evaluate the bounds of `T` again, in new
  variables); a constant one whose operand type has a `[*]` bound, which a type
  name cannot have there, or, for `_Alignof`, an alignment of an aligned
  type on it or on its array elements, which the output does not spell
  (`Elab.typeQuerySpelled`), is its value. The output has no size
  expression for an `erasedVM` node (*Variably modified types*), so it
  elaborates to an unmarked one. An identity `conv cast` is a
  cast like any other.
- An object with an explicit alignment (`explicitAlign`) is declared with
  `__attribute__((aligned(N)))` of its alignment (`align`), not of the
  alignment requested: GCC applies an `aligned` attribute on a definition
  as written, even below the type's alignment, while the object may have
  its alignment from another declaration or from an aligned typedef the
  output does not spell. So the output's object has the same alignment,
  and an explicit alignment equal to it: the requested one when that was
  the alignment (`_Alignas(16) char g[16];`, the case explicit alignments
  are kept for), else its alignment (`extern int x
  __attribute__((aligned(2))); int x;` has `explicitAlign` 2 and
  `align` 4, and its output 4 and 4). One without gets the attribute only
  when its alignment is not its type's (and, for an array object, the
  ABI's minimum). The normalisation of *Idempotence* (`--emit=decls`)
  prints alignments, not explicit alignments. The output does not keep
  each declaration's specifiers either (`DeclLoc.alignas`, `gnuAligned`):
  it spells the object's alignment with the `aligned` attribute only. Nor
  does it keep a member's own specifiers (`Member.alignas`, `gnuAligned`).
- An `asm` operand's constraint is printed as resolved (`"d"` for `"Nd"`
  with a variable port), so `AsmOutput.written` and `AsmInput.written` are
  not kept; `--emit=decls` leaves them out.
- Every conversion with `fromCast` is printed as a cast, so it is one again
  in the output's elaboration (but for a conversion between types that
  differ only in an aligned typedef's alignment, which the output does not
  spell, and the casts to `[*]`-bounded types of static initialisers,
  printed through `void *`). The converse does not hold: the output makes
  most implicit conversions explicit casts (`pointerToPointer`,
  `usualArith`, `assign` and so on), which then elaborate with `fromCast`.
  The normalisation of *Idempotence* (`--emit=decls`) prints neither
  conversion kinds nor the flag.
- A folded round trip of a static initialiser is printed as the pointer
  constant it was folded to (`(F)impl` for `(F)(unsigned long)impl`), so
  the output's elaboration has no `replaced` record (*Conversions*).
- Floating constants are exact hexadecimal constants (`0x1.8p+1`,
  `0x1p-3F`); a negative one is a negation, an infinity `__builtin_inf()`
  (`__builtin_inff()`, `__builtin_infl()`).
- String literals are the arrays that hold them: `static char __str_N[n] =
  "...";` (the element type of the literal, `const` if the AST refers to
  it as `const`, as for `__func__`), except in an inline definition and
  in a program with file-scope `asm`, where they are literals (below).
  Every non-printable character, `"`, `\` and `?` is an octal escape.
- Builtins are printed back as calls, with their recorded spelling when it
  is one of the builtin's (`__builtin_clzl`, `__builtin_clzll`), and an
  embedder's under its name; `__builtin_va_start`
  gets the function's last named parameter as its second argument, or `0`
  when it has none (C23 `f(...)`, as in `<stdarg.h>`). Each operand is
  printed once.
  `__builtin_va_arg(ap, T)` and the `va_*` builtins get the `va_list`
  pointer of the AST on x86-64 (where `va_list` is an array, a pointer to
  its structure is what an array operand decays to), and `*ap` on targets
  whose `va_list` is not an array (`x` when the pointer is `&x`, which is
  what elaborating `x` gives).
- An atomic type is `_Atomic(T)`, except that an atomic type of a
  structure or union with the composite's own alignment where the usual
  atomic alignment is larger (one formed while the composite was
  incomplete, *Atomic types*) is printed as a typedef with its `const`
  and `volatile` qualifiers, `__lcf_atomic_TAG` (`_c`, `_v`, `_c_v`
  for the qualified ones), declared `typedef volatile _Atomic struct TAG
  __lcf_atomic_TAG_v;` (the qualifier form: `_Atomic(T)` also forms the
  unqualified type, in GCC as in the frontend) after the forward declarations and before the
  composites' definitions, so that it is formed while the composite is
  incomplete again, with its qualifiers (qualifying the typedef name would
  form another type). The atomic nodes are printed as what
  elaborates to them again: the lvalue conversion of an `_Atomic` object
  (a sequentially consistent `atomicLoad`) is the object; assignment to
  one (an `atomicStore` with a value) is `x = v`; an `atomicRMW` of an
  operator (sequentially consistent, on an `_Atomic` object) is `x op= v`,
  `x++` or `x--`. The others are the GCC builtins with the
  `__ATOMIC_*` order macros: `__atomic_load_n`, `__atomic_store_n`,
  `__atomic_exchange_n`, `__atomic_compare_exchange_n`,
  `__atomic_fetch_OP` and `__atomic_OP_fetch` on integers and pointers
  (an operand without the conversions the builtin adds), the generic
  `__atomic_load`, `__atomic_store`, `__atomic_exchange` and
  `__atomic_compare_exchange` through buffers on other types (the object
  the value is read from, a compound literal, or for a result a statement
  expression's local `__lcf_atomic_value`), `__atomic_thread_fence` and
  `__atomic_signal_fence`. The `libatomic` functions the elaborator calls
  are named like GCC's generic builtins, which take other arguments, so
  they are declared as `__lcf__atomic_load` and so on, with an `__asm__`
  label that keeps the symbol. An object of an atomic type (or with an
  atomic subobject) is declared with its initialiser, as one with a
  `const` subobject is; an atomic object with static storage duration is
  initialised as an object of its non-atomic type. A thread-local object is
  `_Thread_local`.
- A GNU statement expression is `({ ...; value; })`, and
  `__extension__ ({ ... })` outside the GNU dialects (which also covers the
  case ranges inside it). Likewise a local or member of a type that needs
  it (an array of zero elements, or of structures with a flexible array
  member) is declared after `__extension__`. One without a value
  ends with an empty statement `;`, so that its type stays `void` whatever
  its last printed statement is.
- A block-scope compound literal is the local object it names, declared at
  the start of its block: `(*(step, ..., &__compound_literal_N))` performs its
  initialisation steps and designates the object.

### Statements and automatic initialisers

- The automatic objects of a block are declared, without initialisers, at
  the start of the block that bounds their lifetime (`Stmt.block`'s
  `locals`); a statement expression declares its own at its start. This
  gives the same lifetimes: an object's lifetime is its whole block (C11
  6.2.4p6). An explicit register variable is declared `register`, with its
  register as its `asm` label: `register long r10 __asm__("r10");`. Its
  initialisation stays where it was, so the output adds no code between it
  and the `asm` that uses it. An object without an initialiser (an `init`
  with no steps) is the exception: it is declared at its `init`, `T x;`,
  so that reaching the declaration again makes its value indeterminate in
  the output too. A variably modified one is declared at its `vmDecl`,
  and its `init` prints nothing.
- An initialisation (`Stmt.init`) is printed as its steps, in order, at
  the point of the declaration:
  - `store`: an assignment to the subobject, `(*(x.a + 1)) = v`. A `const`
    subobject is written through a pointer to its type without `const`,
    `(*((int *)(&x))) = v` (for a bit-field, through a pointer to the
    containing object);
  - `zero` of a scalar or bit-field: an assignment of a zero of its type;
    `zero` of an aggregate: `__builtin_memcpy` from `__lcf_zeros`, a
    zero-initialised `unsigned char` array as long as the largest such
    subobject;
  - `string`: `__builtin_memcpy` of the whole array from a generated
    `static` array `__lcf_init` holding the code units followed by zeros.
- An object with a `const` subobject (a `const` object, or one with a
  `const` member or element at any depth) cannot be assigned to, so it is
  not declared at the start of its block. It is declared at its
  initialisation, with an initialiser that performs the steps: `T x = v;`
  for a single store of the whole object, otherwise a braced list of
  designated elements (`{ .a = v, [2] = w }`, a character array from a
  string as for static data). A `zero` step is left implicit (C11
  6.7.9p21) unless an earlier element overlaps it. Its values are then
  evaluated, and its subobjects stored, in the order the compiler of the
  output chooses (6.7.9p23), not necessarily the steps' (*Initialisers*),
  so where a value reads or writes the object (by name or through a
  pointer), the output can behave otherwise than the AST: with GCC 11 or
  14 at -O0, when the steps are not in layout order, and for a `volatile`
  object even when they are (its values are all evaluated before the
  stores): `volatile struct S { int a; const int b; } s = { (s.a = 9, 1),
  s.a };` gives `s.b` 1 in the AST and the interpreter, 9 compiled from
  the output (or from the source). This is a limit of the output, a
  debugging and differential-testing aid (above), not of the AST; the
  round-trip suites (`tests/emitc`, `tests/interp`) have no such program.
  A compound literal of
  such a type is printed as a compound literal, `((const T){ ... })`. In a
  dialect without empty initialiser braces (C99, C11 and C17 without GNU
  extensions), an all-zero aggregate is `{0}` rather than `{}`, here and in
  static data; but an object of internal or no linkage whose static data
  is all zero (`zero`, or an aggregate printed as `{}` or `{0}`) is
  defined without an initialiser (`static T x;`, zero-initialised: C11
  6.7.9p10, and 6.9.2p2 at file scope), which elaborates to `zero` again,
  where `= 0` would elaborate to a conversion of `0` (printed `0U`) and
  `{0}` to an explicit zero first element (printed `{ [0] = 0 }`). An
  external one keeps an initialiser, so that it stays a strong definition
  (a tentative definition is a common symbol under `-fcommon`, which an
  alias cannot target): a scalar's zero as a conversion prints it (`0U`,
  `0x0p+0`, `((T *)0)`), and an aggregate's `{}`, after `__extension__` in
  a dialect without empty braces, where `{}` is a GNU extension.
- The block a selection or iteration statement has (C11 6.8.4p3, 6.8.5p5),
  when its only objects are compound literals printed in place, is not
  printed: the statement alone elaborates to it again (in braces, it would
  gain a block each time the output was printed again).
- Every sub-statement of `if`, `while`, `do`, `for` and `switch` is printed
  as a block. `case` values are printed in the promoted type of the
  controlling expression; ranges as `case lo ... hi:`.
- A `for` statement with a first clause (`ForInit`) is printed with the
  clause in its header when the header can hold it: an expression,
  `for (i = 0; ...)`, when the block's other objects are compound literals
  printed in place; a declaration of one object whose type is not variably
  modified (and that is not an explicit register variable), `for (int i =
  0; ...)`, with its initialiser when its initialisation is one store of
  the whole object or it is declared at its initialisation (below). Such a
  block that is a sub-statement is printed in braces around the `for`.
  Otherwise the block is printed as any other, its declarations at its
  start and the loop as `for (; ...)`, which elaborates to a `for` without
  a first clause (`for (int i = 0, j = 1; ...)` becomes `{ int i; int j; i
  = 0; j = 1; for (; ...) }`).
- A `pragma` statement is a `#pragma` line, in a statement expression
  (printed on one line) a `_Pragma("...")` operator, whose string escapes
  only `\` and `"` (which is what `_Pragma` undoes); as written or inert
  as *Pragmas* above says. A loop pragma is printed as written when the
  statement after it is printed as a loop. A loop pragma before the block
  of a `for` statement whose header cannot hold its first clause is
  printed in that block, after the clause's statements and directly before
  the loop. A label whose statement is a pragma is followed by a null
  statement, `L: ;`, and the pragma goes on the next line.
- The `return 0` the elaborator adds at the end of `main` is not printed
  (the next elaboration adds it again).
- Variably modified types (*Variably modified types* above): a hidden
  bound is a `size_t` local `__vla_bound_N`, declared at the start of its
  block, and `vlaBound b e` is the assignment `__vla_bound_N = e;`. A
  variable length array is declared at its `vlaAlloc`, `T a[__vla_bound_N]`,
  and another variably modified object at its `vmDecl` (C fixes the type
  when the declaration is reached).
  `vlaFree` prints nothing and `vlaExit` its jump: C frees the arrays
  itself. `vmPtrAdd` and `vmPtrDiff` are `p + i` and `p - q`, and
  `vmPtrCompoundAssign` and `vmPtrIncDec` `p += n`, `p -= n`, `++` and
  `--` (C scales them). `vlaBoundExpr b e rest` is the comma
  `((__vla_bound_N = e), rest)`, its type name with the bound read back
  (`sizeof (int[e])` prints as `((__vla_bound_N = e), (__vla_bound_N *
  4UL))`). A cast to a parameter type with `[*]` (an argument conversion)
  is not printed, since a cast cannot spell `[*]`. Identifiers starting
  with `__vla_bound` are reserved, and the elaborator reads them back as
  bounds: an expression statement `__vla_bound_N = e;` (with a `size_t`
  local of that name and an integer `e`) is a `vlaBound`, a comma whose
  left operand is such an assignment, `(__vla_bound_N = e), rest`, is a
  `vlaBoundExpr`, and an array size that reads such a local is `variable`
  of it, so the output elaborates to the same AST (such a statement last in
  a statement expression, before the null statement that keeps it `void`,
  `({ f (); __vla_bound_0 = n++; ; })`, is a `vlaBound` too, but one
  that assigns a value other than an integer is the statement
  expression's value: `({ __vla_bound_0 = 1.5; ; })` is an `unsigned
  long`).
- A `stmtExpr` whose body prints nothing before its value but null
  statements and pragmas has `typedef int __lcf_rvalue;` before the
  value, which makes no code, so that the output does not read back as
  an lvalue GCC folds it to (`({ p; struct Q; }).m`, whose declaration
  prints nothing, is `({ typedef int __lcf_rvalue; p; }).m`; the name is
  one no identifier of the program has, `__lcf_rvalue_1` if one is
  `__lcf_rvalue`); one without a value ends with a null statement, and
  its last statement but null statements and pragmas, if it is an
  expression statement of a type other than `void`, labelled or not, is
  printed in a block (`({ f (); static int s; ; })` is `({ { f(); } ;
  })`, as is `({ f (); __attribute__((fallthrough)); })`, whose attribute
  statement is a null statement of the AST, #457, and `({ L: f (); static
  int s; })` is `({ { L: f(); } ; })`), so that
  neither reads back as the value.
- A definition's parameter with an `outerBound` is printed as the array
  declarator it was adjusted from, with the pointer's qualifiers and
  `static` in the brackets: `int a[const static 3]`; a variable bound as
  its size expression, `int a[static (n)]`, whose entry `vlaBound` is not
  printed (the declarator evaluates it once, on entry, like the bounds of
  a variably modified parameter, below), so that GCC sees it too. This
  is done only when the declarator keeps every evaluation of the size and
  their order: the size has no statement expression, compound literal,
  conversion to a variably modified type (other than a cast to a type
  name whose bounds it sets, `sizeof (*(int (*)[(n++)]) p)`) or
  `va_arg`, a type name with bounds in it is one the declarator prints
  with all of them (a cast's type, or a size, `sizeof (int (*[(n++)])[(m++)])`,
  #227), no floating-point operation in the scope of `FENV_ACCESS` when
  the definition is in the scope of a file-scope `FENV_ROUND FE_TONEAREST`
  (where `FENV_ACCESS ON` cannot be printed before it; elsewhere such an
  operation is printed as in the body, its discarded value stored to a
  `__lcf_fenv_s` object, *The floating-point environment*, #227), and no
  statement of the entry before its `vlaBound`
  stays in the body (other than those setting the bounds of variably
  modified parameters, which their declarators print), and the body does
  not refer to the bound. Otherwise, and for a K&R definition printed
  as a prototyped one (below), the parameter is printed in its adjusted form, `int *a` (`int *const a` for
  a K&R `int a[const n];`, in the parameter list, not as a local
  initialised from an incoming parameter), and the body sets
  the bound where the entry did, under a reserved name the elaborator
  reads back as the link: `__vla_bound_paramK = e;` for parameter `K`
  (from 0), `__vla_bound_paramK_static` with `static` (a `__vla_bound`
  assignment of the entry, as a statement or a `vlaBoundExpr`, or in a
  statement expression in it, so named links parameter `K` when it has no
  outer bound and is a pointer).
  The output's declarators set the bounds in the order the elaborator gives
  the entry's statements (the order of the parameters; C11 6.9.1p10 fixes none), which
  the interpreter follows and GCC 14 (the oracle) does, for the original
  and for the output alike. GCC 11 and older evaluate the outermost bounds
  of a definition's parameters after the bounds of all the variably
  modified ones (`int a[m (1)], int (*r)[m (2)]` calls `m (2)` first), the
  original's as the output's, so that with them both differ from the
  interpreter when such bounds have side effects (Codex review of #207;
  the unit test `typeofFallbackTests` checks the interpreter's order on the
  original and on the output).
- A compound literal in a parameter's size expression that a declarator
  prints (`int (*a)[(int){n}]`, of a prototyped definition or a K&R one
  printed in K&R form), or in an outermost bound the body sets
  (`__vla_bound_param1 = ((int){ n });` for `int a[(int){n}]`), is
  printed as a compound literal, as written (one of variably modified
  type with its type name's bounds as their expressions, `((int
  (*)[(n)]){ 0 })`), and not declared in the body: the declarator comes
  before the body, and the elaborated output's entry sets a bound only
  with the objects it makes itself (#510). Such a literal does not keep
  an outermost bound or a `typeof` operand out of its declarator
  (`declaratorSafe`). Two kinds cannot be printed there, and the output
  of a variably modified parameter with one does not compile (a limit of
  the output; no corpus program has one): a literal whose object the
  lowering names elsewhere (an initialiser's split read of a literal with
  a volatile part, `(struct T){ (struct S){...}, .s.c = 4 }`, reads the
  rest of the inner literal by its name), and one whose type name has an
  evaluated `typeof` operand (`(__typeof__ ((n++, (int (*)[n])0))){0}`).
  Outside a function, typing
  makes such a literal an automatic object of the definition (not a
  file-scope literal), declared at the start of its body when the entry
  evaluates it, and nothing in a prototype that is not a definition's,
  whose sizes are not evaluated, as GCC 14 does (#510).
- A definition's variably modified parameter is printed with its bounds'
  expressions in the declarator, `int (*a)[(n)]`; in them, a bound of an
  earlier parameter is that parameter's dimension through a null pointer,
  `sizeof (*(0 ? p : 0)) / sizeof (*(*(0 ? p : 0)))` (or `sizeof (*(0 ? p
  : 0))` for an element size), which reads nothing; the element is `*D`,
  not `D[0]`, whose subscript `sizeof` would evaluate, as arithmetic on a
  null pointer, when it is a variable length array (#219 review). A
  dimension through an array is reached so too, `(*(*(0 ? p : 0)))` for
  `(*p)[0]`. A bound the parameter
  shares with an earlier one (`__typeof__ (*p) *q`) is not printed by its
  size expression again: the array type with it is printed as
  `__typeof__` of a designator of the earlier parameter's dimension
  through null pointers, `__typeof__ ((*(0 ? p : 0))) *q`, which reads
  nothing and which the elaborator does not evaluate, so that the type
  shares the bound again; behind a function type, the earlier parameter's
  whole type, `__typeof__ (p) q`. Only when neither has the parameter's
  type is the bound printed as the earlier parameter's dimension, or,
  where that cannot be computed (elements of size 0, a function type), by
  its size expression. An operand of `typeof` of
  variably modified type that the entry evaluates between the bounds of
  the parameters (`__typeof__ (p[i]) *q`, whose `(void) p[i]` comes
  after `p`'s bounds and before those of later parameters) is printed in
  the declarator of the parameter with that type, as `__typeof__` of the
  operand (`const __typeof__ (p[i]) *q` with qualifiers added to the
  elements), so that it is evaluated where the original evaluated it.
  This is done only in the simple cases: one operand per parameter, which
  refers only to earlier parameters, matches a `typeof` of the
  parameter's declarator not enclosed by a bound of another parameter's
  that the declarator prints, and comes after the statements of the
  operands before it, and has no floating-point operation in the scope of
  `FENV_ACCESS` when the definition is in the scope of a file-scope
  `FENV_ROUND FE_TONEAREST` (elsewhere such an operation is printed as in
  the body, a discarded value stored to a `__lcf_fenv_s` object, #207);
  the first operand that is not such a case, and
  every one after it, stays in the body, as does one after every bound
  (which may then be evaluated after the bounds of later parameters,
  unlike in the original). A bound of a type name in a moved operand
  (`__typeof__ (p[m (sizeof (int[n]))]) *q`, `__typeof__ (*(int
  (*)[m (n)]) p) *q`, #207) is the declarator's; of a split parameter
  (below), the body sets those of its type from the incoming one's type,
  where the operand was. An outermost bound after such operands is
  printed in its declarator too when every one of them before it is: the
  bounds are placed taking the operands as printed in declarators, and if
  one before a bound so placed then is not, they are placed without them
  (`__typeof__ (*(int (*)[m (1)]) p) a[1 + m (2)]`, the operand first in
  the same declarator, #207). Such an operand stays in the body (as one that
  is not a simple case) when an outermost bound after it does, or when a
  conversion in it to a variably modified
  type is not a cast that sets every bound of its type (an implicit
  conversion of another operand to a cast's type has no name for the
  bound in a declarator; the same holds for an outermost bound's size).
  An operand that sets the outermost bound of a
  parameter declared with its type, `__typeof__ (*(int (*)[n++]) p) a`
  (whose pointer is not qualified and not `static`), is printed so, as
  that parameter's declarator (#227). A parameter with a bound over
  elements of size 0 that the body refers to (whose dimension is 0 / 0, so
  that the body could not recompute it from an incoming parameter's type)
  is not split, when the body reads each of its bounds that it refers to
  only in sizes (`b * s`, as the elaborator computes them): the body refers
  to them through the parameter's own type, a type with one as
  `__typeof__` of a designator through null pointers, `__typeof__ ((*(0 ?
  q : 0))) *w`, and a size as `sizeof` of it, `sizeof (*(0 ? q : 0))`,
  neither of which reads anything, so that each call has its own bounds,
  in its parameter's type (#207 and its Codex review: a file-scope object
  the declarator stored the bound to, for the body to read back, was
  overwritten by a recursive call from a later bound, and an inline
  definition's body may not refer to one). Otherwise, when the body refers to
  its bounds, the declarator names the incoming parameter `a_in`, and the
  body sets each bound from the incoming type, `__vla_bound_N = sizeof
  (*(0 ? a_in : 0)) / sizeof (*(*(0 ? a_in : 0)));`, which does not read
  `a_in` (C evaluated the expression once, on
  entry), then declares `T a = a_in;`; for elements of size 0, whose
  dimension that is 0 / 0, it sets the bound from its size expression
  again, as for a bound no dimension gives. A dimension behind a pointer that
  the parameter points to is reached through a null pointer of that
  pointer's type, `sizeof (*(0 ? (*a_in) : 0)) / ...` for `int
  (**a)[n]`, so that the body does not read `*a_in`, which C did not
  either (and which need not be valid). So is one behind an atomic
  pointer, `sizeof (*(0 ? a_in : 0)) / ...`, as for any pointer, and one
  behind a function type, through a call in the branch that is
  not evaluated, `sizeof (*(0 ? (*a_in)(0) : 0)) / ...` for `int
  (*(*a)(int))[n]` (an argument of a type that is not a scalar is
  `(*(T *)0)`); the local is then initialised from an atomic one by an
  atomic load. Printing that output again
  recognises such bounds and prints them the same way, so the output is a
  fixed point. The incoming parameter is not `volatile`, and the
  parameter declared in the body has
  the declared type; the declarators of later parameters refer to the
  incoming one, a volatile one through a volatile lvalue, `(*(__typeof__
  (a_in) volatile *)&a_in)`, so that the access stays volatile. `va_start` names the incoming parameter. A K&R definition with a
  parameter of variably modified type is printed in K&R form (#216): the
  identifier list, then a declaration of each parameter with its declared
  type, as above (`int f(a, n) int n; int a[2][(n)]; { ... }`, its
  outermost bound kept, and a split one as `a_in`), the parameters without
  bounds first and the others in the order the entry sets their bounds
  (which is the order of their declarations, C11 6.9.1p9), so that it
  elaborates to the same parameters and entry. The prototype declared
  first has the incoming types with incomplete arrays (`int (*)[]`), or,
  when more than one dimension is variable, with `[*]` bounds (`int
  (*)[*][*]`), which are compatible with the declared ones
  (`Elab.knrPrototypeParam`; `--emit=decls` lists it). A prototyped
  definition with an atomic type whose base is variably modified in a
  parameter (`int (*_Atomic *p)[n]`) is declared first without a
  prototype, `int f();`, before C23, when it is not variadic, every
  parameter has a type the default argument promotions leave unchanged,
  the definition alone gives the function's type (no earlier prototype
  added to it, `int (*)[3]` for the definition's `int (*)[n]`, and the
  return type has no `[]`), and nothing printed before the definition,
  its own parameters' declarators included, refers to it
  (`Emit.unprototypedFwd`, #226): GCC 14 drops such an `_Atomic` from the
  composite type of a prototype and the definition (`int (**)[0]`), so
  that later calls with the address of an atomic pointer would not
  compile. Elaborating the output gives the definition's type again
  (6.2.7p3). A type name
  with bounds inside a parameter declarator's size expression is printed
  in the declarator by its size, `sizeof (char[(n)][4])` (as itself,
  `sizeof (int (*[(n)])[(m)])`, when a bound is behind a pointer, which the
  size does not have, #207), or, in a cast or
  `typeof`, with its own size expressions in place of the bounds; the
  size of a `typeof` type name whose operand is evaluated as `sizeof
  (__typeof__ (x))` (or `sizeof (__typeof__ (x)[3])`); and a `sizeof` of
  an operand of variable length array type, which is evaluated, as
  `sizeof (x)` (a comma the program wrote, `((void) n++, 3)`, is printed
  as written).
- A lifted block-scope `static` of variably modified type is printed in
  the body at its `vmStatic`, with the declared type (`static int
  (*q)[__vla_bound_1][__vla_bound_0] = a3;`), followed by the lifted
  block-scope statics whose initialisers refer to it, each once (after the
  `vmStatic` of the last block-scope object it refers to); its references are
  its name. A global whose type has `[*]` (which C cannot declare
  elsewhere) only arises this way.
- An `asm` statement is printed as `__asm__ __volatile__ ("template" :
  outputs : inputs : clobbers);` (without `__volatile__` when it is not
  volatile), its constraints from the structured form, its operands as
  expressions and its clobbers as written (with the `%` of those in
  `percentClobbers`); a basic `asm` as `__asm__ ("template");`. A template whose
  bytes are not UTF-8 is printed from its bytes, each byte that is not
  ASCII as an octal escape (`\377`). An operand named
  like one of the keywords the output renames (`asm`, `typeof`, in strict
  C) is printed as `__lcf_kw_asm`, in the operand list and in the
  template's references alike.
- File-scope `asm` statements keep their place among the objects and the
  function definitions. GCC (at `-O0`) outputs those three in source
  order, an object or function at its `outputLoc` (else its `loc`), a
  file-scope compound literal just before the object it initialises, a
  string literal before the first definition that uses it, and the
  block-scope statics at the end; it does not change section around a
  file-scope `asm`, which runs in the section the output before it leaves
  and may measure where the objects before it are (`. - obj`), or define
  an assembler macro the inline `asm` of a later function uses. So with
  file-scope `asm` the printer orders the file-scope declarations the same
  way (`fileScopeOrder` in `LeanCFrontend/Emit/C.lean`): the `asm` before the
  first definition, the `extern` declarations (which do not make GCC
  output an object; without the `section` attribute, which would, and
  none for thread-local definitions, which would too), then by position
  the `asm`, the function definitions and the objects, each object
  defined there or declared as GCC outputs it there (`static T x;` or `T
  x;`, tentative definitions, or an `extern` declaration with its
  thread-local or section), and a function with a `section` declared with
  it there; the objects a definition refers to that are not declared yet
  (compound literals, string literals, the objects the printer creates for
  a function) just before it; and the remaining definitions of internal
  objects, and of objects declared at their position, at the end. The
  lifted block-scope statics are printed in their functions. As in an
  inline definition, string literals are printed as literals (so GCC
  outputs them as read-only constants, as the original's, not as objects
  among the others; a string C has no literal for is still an object
  `__str_N`, declared before its first use), and the sources of automatic
  initialisations (`__lcf_init`, `__lcf_zeros`) are `static const` objects
  of the function's body, which GCC outputs read-only at the end.
  Elaborating the output gives back the same order, so the output is a
  fixed point. Without file-scope `asm` the objects are printed before the
  function definitions.

### Declarations

- Linkage: an external object is declared `extern T x;` and defined `T x
  = init;` (or `T x;` when tentative); an internal one, or a lifted object
  of no linkage, is `static`. A declaration (`extern` without a definition)
  is only declared.
- The attributes `section`, `weak`, `visibility`, `used`, `aligned` and
  `tls_model` are printed on every declaration, `alias` on the defining
  one, and `common` on the tentative definition of a common symbol
  (`GlobalVar.common`), which is the last declaration of it the output
  has, so GCC makes it a common symbol again, and `nocommon` there on a
  `nocommon` object (`GlobalVar.nocommon`), so that it stays an ordinary
  definition under GCC's `-fcommon`; `noreturn`, `noinline` and
  `always_inline` on functions. With
  file-scope `asm`, the first declaration of an object or function defined
  with a `section` is printed without it (above).
- Static data is printed from the typed initialiser (`StaticInit`):
  designators for every member (`.m = v`, members of anonymous members
  directly) and element (`[i] = v`), so union members and pointers keep
  their C form. Zero members and elements are omitted, except the member a
  union initialiser selects; a zero aggregate is `{}`. A character array from a string is a string literal (without its
  trailing zeros); a wide one is a braced list of its nonzero code units.
- An inline definition with external linkage (`inlineOnly`) may not refer
  to identifiers with internal linkage (C11 6.7.4p3), so in its body string
  literals are printed as literals (`"hi"`, `L"\x78"`), and the lifted
  block-scope statics it uses and the sources of its automatic initialisers
  are `static const` objects declared at the start of its body. String
  objects only such bodies use are not printed. Lifted objects are named
  after their source name (`x.3` is `x`, or `x_1`, ... when taken).
- Inline functions (C11 6.7.4p7): the declaration printed first has
  `inline` exactly when the function has an inline definition only
  (`inlineOnly`). So for an `external` definition there is a file-scope
  declaration without `inline`, which makes the definition external, and
  for `inlineOnly` every declaration is `inline` without `extern`, which
  makes it an inline definition, in C99 inline semantics, which GCC uses
  in `gnu17` and `gnu2x`. `gnu_inline` is never printed: its effect is
  already in `definition`. Internal definitions are `static`.
- K&R definitions (except those with a parameter of variably modified
  type, printed in K&R form, *Variably modified types*) are printed as
  prototyped definitions whose parameters have the incoming (promoted) types. A parameter whose declared type
  differs gets a fresh name (`x_in`), and the declared parameter becomes a
  local declared and initialised at entry by an explicit conversion,
  `float x = ((float)x_in);` (an initialiser, since `x` may be `const`).
  The declaration printed first uses the same prototype. So calls to the
  function after the output's declaration are checked against the
  prototype: a call with the wrong number of arguments (undefined
  behaviour, C11 6.5.2.2p6) is rejected by GCC rather than compiled.
- A function is declared with one type, before every use: its prototype
  (`printedFunType`) when it has one, the composite of its declarations
  (C11 6.2.7p3). A reference to it may have another type, that of the
  declarations it sees (6.2.7p4): a K&R or `()` definition's, or an
  earlier `void f();` before a later `void f(void) {}`, where GCC 14
  accepts `f(3)`, undefined only if it runs (#438). (`--empty-params-as-void`
  does not change the AST type of a `void f() {}` definition, which stays
  `()` without a prototype; it only refuses the calls of `f` with
  arguments, docs/INTERFACE.md, *Empty parameter lists*, #460.) The decay and the address of such a
  reference are printed as a cast to the pointer to the reference's type,
  `((void (*)())f)` and `((void (*)())(&f))` (in C23 with `-fpermissive`,
  `((__lcf_noproto *)h)` for a reference after an implicit declaration,
  #425; `Emit.retypedFn`; not when
  the reference's type has an atomic type with a variably modified base,
  `_Atomic(int (*)[*])`, which GCC does not take in a cast), and a
  call through it as a call of that, `((void (*)())f)(3)`, which the
  prototype in scope does not check; a call whose arguments fit the
  prototype is printed as a direct call, `f()` (`Emit.castCallee?`). A
  conversion of such a pointer to the pointer to the declared type is not
  printed. Elaborating the output gives each cast as a cast of the
  pointer to the declared type, which prints as the same cast, so the
  output is a fixed point. (The cast was chosen over printing each
  reference at its own type, which would need the output to declare a
  function with each of the types its declarations give it, in the order
  of the source, where it now declares each function once.)

### Idempotence (PLAN.md, Testing 6)

Elaborating the output gives back the program, modulo this
normalisation:

- source locations, with the declarations' provenance (*Declaration
  provenance*), which the output cannot carry; fresh and mangled names;
  the order of the tables
  (composites defined inline get their entries later);
- string literals become internal-linkage globals `__str_N` (without
  file-scope `asm`), lifted block
  statics (without file-scope `asm`) and file-scope compound literals become internal-linkage
  globals, and the generated `__lcf_zeros` and `__lcf_init` arrays appear;
- in the scope of `#pragma STDC FENV_ACCESS ON`, the statement expressions
  that store an operation to a `__lcf_fenv_r` object, and the assignments
  of an operation to a `__lcf_fenv_s` object (internal-linkage
  thread-local `volatile` globals without an initialiser, whose C name is
  their symbol, not listed; an object `__asm__`-labelled so is the
  program's own) in parameter declarators, are the operation, a
  constant expression operand of an operation with the flag is its value,
  and the constants the printer writes as `__lcf_fenv` objects (*The
  floating-point environment*) become
  reads of those objects (internal-linkage globals, not listed, each read
  normalised as its constant); the `fenvAccess` flags are kept (`--emit=decls`
  prints them as `.fenv`);
- block-scope compound literals become locals initialised by comma
  expressions; automatic initialisations become assignments (and
  `__builtin_memcpy` calls), and the declarations of objects with
  initialisers move to the start of their block, where each is an `init`
  with no steps;
- a constant `sizeof` or `_Alignof` that the printer writes as its value
  (*Expressions* above) becomes that integer constant, and one with
  `erasedVM` loses the marker;
- `notRegisterable` is kept where the output takes the object's address
  (by `&`, an array's decay or a memory-only `asm` operand),
  and is otherwise unset: the printer does not write what the tree does
  not keep (an address taken in an operand that is not evaluated or that
  folds, or `_Alignas(0)`; *Function bodies*), and it writes an explicit
  alignment as an `aligned` attribute, not an alignment specifier;
- a 128-bit integer constant in the range of `long long` becomes a cast of
  one, and one outside it a cast of a combination of halves, folded back
  (shifts, `|` and `-` of integer constants are folded, the result in the
  range of the type); a constant of a `bits` kind becomes a cast; the
  promotion of a bit-field's value to a `bits` kind (which the printer
  leaves implicit) is dropped under a conversion to another type;
- the structure `__lcf_bits` that spells the `bits` kinds is not listed;
- the generated typedefs `__lcf_tN` (*Generated type names*) are expanded,
  as every typedef is, so the types are the program's; but the elaborated
  output has them as typedefs (`Program.typedefs`, in `--emit=json`), and
  the types written with them record their names (`QualType.written`),
  which `--emit=decls` does not list;
- for a binary64 `long double` (`x86_64-linux-ldbl64`), a rounding of a
  `long double` (`toIntegral`), which the printer writes as the `double`
  one between conversions (`(long double)__builtin_round((double)x)`:
  GCC lowers `__builtin_roundl` to a call of the C library's `roundl`,
  which on x86-64 glibc takes the x87 format), is that rounding of `x`
  again (`Normal.ldbl64Rounding?`); both conversions are exact there;
- the definitions of the helpers for the elementwise builtins (*Layout of
  the output*; `Emit.Elementwise.isHelper`: an `always_inline` inline
  definition only with external linkage, of a helper's name and type) are
  not listed, and a direct call of one is the builtin, with the
  `fenvAccess` flag for a `_fenv` helper (`Emit.Elementwise.raise`), so the
  flags are compared;
- the casts the printer adds become `cast`-kind conversions (`pointerToPointer`,
  `nullToPointer`, `toBool` and `toVoid` keep their kind), and integer
  constants of types narrower than `int`, negative constants and floating
  infinities become casts, negations and divisions;
- sub-statements become blocks; a statement expression without a value
  gets a final null statement;
- a `for` statement whose first clause the output does not write in its
  header (*Statements and automatic initialisers* above) has none
  (`ForInit.none`), the clause's statements staying in its block; a label
  whose statement is a pragma labels a null statement before it;
- file-scope pragmas move among the definitions (*Layout of the output*),
  and the positions of every pragma change; a pragma printed inert has the
  text `lean_cfront inert T`; a loop pragma before the block of a `for`
  statement whose header could not hold the first clause moves into the
  block, before the loop;
- initialisers lose their zero members, and a character array initialised
  from a wide string a braced list; an object of internal or no linkage
  with all-zero static data has no initialiser (a tentative definition at
  file scope);
- K&R definitions and unprototyped declarations of functions defined with
  `()` become prototyped (with the function's prototype, when it has one,
  and otherwise the promoted parameter types); calls to them gain the
  argument conversions of the prototype, and a pointer to such a function
  a conversion to the pointer type it had; so does a pointer to a function
  from a reference whose type is not the one the output declares it with
  (a reference between an earlier `void f();` and a later `void f(void)
  {}`, which sees the `()` type, C11 6.2.7p4, or one between `int
  f(int (*)[]);` and `int f(int (*a)[3]) {}`, #438), and the listing
  leaves out every conversion of the decay or the address of a function
  to the pointer to a type compatible with the function's whose composite
  with it is the function's type (one that adds nothing to it: a cast of
  `int (*f(void))[]` to `int (*(*)(void))[3]`, which sets the stride of
  what `f` returns, is listed);
- a variably modified parameter whose bounds the body uses is split into
  an incoming parameter and a local initialised from it after its bounds
  are recomputed from the incoming parameter's type (*Variably modified
  types*);
- the static assertions are checked and leave nothing in the AST;
- the `generated` flag of a call (*Calls the lowering generates*) is
  erased: the output calls the helpers as the program's own calls, so
  elaborating it gives none with the flag (`Program.helperSites` is
  empty), and the round trip does not claim identity across it;
- an atomic load, store, exchange or compare-exchange with an order on an
  object of neither integer nor pointer type (`__c11_atomic_store` on an
  `_Atomic float`) is printed as the generic builtin, a `buffer` form
  (*Atomic operations*), which copies the bytes of the value the original
  stores or reads: `--emit=decls` prints `buffer` only for objects of
  integer or pointer type.

The printer has no special mode for the round trip. `tests/emitc/run.sh`
compares the program with the elaboration of its output with
`--emit=decls` (`LeanCFrontend.Emit.Normal`, which does not use the printer).
It lists every object and function with its linkage, definition, type,
alignment and attributes (for a function, `inline` too), the composite and enum tables, the flattened
static data, and every function body, under the normalisation above:

- objects and functions by name, with generated names mangled (a lifted
  block-scope static or a file-scope compound literal by its base, `x` for
  `x.f.3`, as the output names it); composites
  and enums numbered in the order the listing reaches them, the bodies
  last (those that nothing reaches sorted by their contents, and those with
  the same contents in their order in the table), without tags or enumerator names; string literals and the generated objects not listed,
  an address of a string literal printed as its contents; a function with a
  body listed with the prototype of its body; tentative definitions as
  definitions, all-zero static data (without union selections) as none, no linkage as internal; objects of internal or no linkage
  that share a name are numbered in program order (`x#0`, `x#1`), the
  lifted block-scope statics of variably modified type separately (`x#v0`),
  since the output declares those in their functions; the other names of
  the symbols (`sharedGlobals`, `sharedFunctions`) by name, each after
  `shared NAME` and listed as an entry is (its symbol, own attributes and
  type), the body of one that is an inline definition among the bodies;
  a reference through one of them as `@SYMBOL/NAME`; such a name without
  `--emit=c`'s `__lcf_kw_` prefix (a name like a GNU keyword in strict C),
  and an object of internal or no linkage without its `__lcf` prefix before
  a builtin's spelling (`__lcf__builtin_x` is `__builtin_x`, *Names*); an entry's
  `ownAttrs` are not listed (its `attrs`, the symbol's, are);
- types structurally, as in *Generated type names*: a large type by its
  name `Tk`, numbered in the order the listing reaches the classes,
  defined at the end; the names follow from what the types print, so they
  are the same for the program and for the elaboration of its output;
- bodies one statement per line, expressions as typed prefix terms
  (`(+.s32 v1 2:int)`, the arithmetic kind after the operator). Locals and
  parameters are named `v1`, `v2`, ... in the order of their first use
  (parameters first), and a block lists its locals after its statements,
  sorted, so the position of declarations does not matter;
  `vmDecl` and `vmStatic` statements, which mark the start of the scope of
  a declaration, are not listed for the same reason. Blocks without locals are spliced
  into the enclosing sequence and null statements dropped, so a
  sub-statement printed as a block is the statement;
- a declaration without an initialiser (an `init` with no steps) is
  listed as `uninit v` where it is, unless no label (or `case` or
  `default` label) comes before it in its block or statement expression,
  at any depth, or it directly follows the `vmDecl` of its object: only
  entering the block (or the object's scope) reaches one of these, which
  makes the value indeterminate anyway, and the output declares objects at
  the start of their block, the objects it adds after the bounds of the
  parameters' types, and a variably modified object at its `vmDecl`,
  followed by an assignment of its initialiser. So the comparison catches
  a declaration moved above a label, where a backward `goto` no longer
  reaches it;
- an initialisation (`Stmt.init`, and the steps of a compound literal) is
  listed as the assignments the output performs: a store as an assignment
  to the subobject's lvalue (elements as `*(a + i)`), a zero step on a
  scalar as an assignment of zero, a zero step on an aggregate as `(zero
  lv)`, which the output's `__builtin_memcpy` from a `__lcf_zeros` object
  also is, and a string step as `(string lv units)` without trailing zeros,
  which the output's `__builtin_memcpy` from its `__lcf_init` object also
  is; for a subobject with a volatile part (the object's qualifiers, and
  those of the members on the way, included) both are the output's stores
  of their bytes, one by one through `volatile unsigned char` lvalues,
  which GCC does not drop as it may a `__builtin_memcpy`. Such a copy is collapsed only when its byte count is a constant equal
  to the size of the destination and the source is a `__lcf_zeros` object
  at least that large whose initialiser is all zero bytes, or the
  `__lcf_init` object of exactly that size; any other `__builtin_memcpy`
  (a shortened copy, for example) is listed as the call. A compound literal is the comma expression of its steps, then the
  address of its object, dereferenced; `*&x` is `x`;
- a constant `sizeof` or `_Alignof` is listed as `(sizeof T N)` or
  `(alignof T N)`, its operand type and value, unless the output prints it
  as its value (*Expressions* above), and then as that integer constant; a
  `vlaSizeof` as its size expression, as the output prints it;
- conversions are listed as casts to their type, without their kind;
  lvalue conversions and decays are not listed, and a conversion to the
  operand's own type (ignoring qualifiers, the alignments of aligned types,
  and whether a function type has
  a prototype) is dropped, as is one that only adds qualifiers to the
  element type of a string literal's decayed array (`__func__` is `const`;
  a string literal printed as a literal is not). Integer and enum
  conversions and negations of integer constants are folded, negations of
  floating constants are folded, and `1.0 / 0.0` (without the flag) is the infinity;
- a K&R parameter whose type changes is listed as an incoming parameter of
  the promoted type and a local initialised from it on entry (but not one
  declared as an array with qualifiers in its brackets, `int a[const n];`,
  whose type differs only by those, and which is listed with them, as
  the output declares it), and a call
  without a prototype to a function the output declares with one gets the
  conversions of its arguments to the parameter types, when a cast converts
  each of them, there are as many as parameters and the return types are
  the same (also for a call through the function's address or an object
  with linkage); a call that the output makes through a cast of the callee
  to the pointer to the call's type, because it declares the function (or
  the object) with another type, a compatible one (`Emit.castCallee?`: a
  call without a prototype whose arguments or return type do not fit the
  declared one, `((int (*)())f)(1, 2)`, or a call of another type than
  the declared one, which may be that of a declaration no longer in scope,
  #398), is listed as the call without the cast; `main`'s final
  `return 0` is not listed (the output omits it, and elaborating the output
  adds it back);
- a split variably modified parameter (a local declared on entry with
  `vmDecl` and initialised from a parameter) is the parameter, and the
  bounds of its type, which the output recomputes on entry, are the bounds
  of the parameter's type at the same positions. This applies only to the
  output's pattern: each bound must be set before the initialisation to
  exactly the recomputation `sizeof (*P) / sizeof (*P)[0]`, elaborated as
  `(w * B) / B` with `w` the parameter's bound and `B` the same
  side-effect-free expression twice (the positions are matched through
  pointers, arrays, atomic types and function return types, and the
  initialisation from an atomic parameter is an atomic load), and the
  local's type must have bounds of its own (for elements of size 0, each
  bound may instead be set again to the parameter's bound's
  side-effect-free expression, with only declarations, bounds and
  assignments without effects to other locals in between), and no
  statement after the initialisation may refer to the parameter, other
  than one setting a bound without an effect (the output's incoming
  parameter is not used after it). Any other local initialised from a
  parameter (`int (*q)[(++hits, n)] = p`, `int (*q)[n] = p`, or
  `__typeof__ (p) q = p`, whose type shares the parameter's bounds) is
  listed as written. The local's qualifiers must be the parameter's, except that
  a volatile local may stand for a parameter that is not (the output's
  incoming parameter of a volatile one) when every other reference to the
  parameter is a volatile view of it, `*(volatile T *)&P`: the parameter is
  then listed volatile, and those views as the parameter;
- a subscript is listed as `*` of its operand (`(* (ptr+ a i))`), and a
  `for` without its first clause, whose statements are listed in the
  block before it; a `pragma` statement as `pragma "text"`, where it is,
  with the text an inert pragma keeps (`lean_cfront inert T` as `T`), and a
  loop pragma before the block of a `for` statement in the block, before
  the loop; file-scope pragmas are not listed;
- an `asm` statement is listed with its structured form, an operand name
  `__lcf_kw_asm` being `asm`, both where the operand is declared and in
  the template's references to it (`%[__lcf_kw_asm]`, with modifiers
  `%x[...]`); the rest of the template, and a basic `asm`'s, is listed as
  written.

The script also runs the layout and static data cross-checks on the
program and on the output, and checks that the output is a fixed point:
`--emit=c` of the output is identical to it. Both hold with either
preprocessor: the output, and `--emit=c` of the output, are the same with
`--cpp=external` as with the built-in one. The cross-translation-unit
programs (`tests/emitc/multi`) are checked file by file in the same way
(cross-checks included), then linked: the originals, the
outputs, and (with the interpreter) both sets of elaborated units must
behave the same (`docs/INTERP.md`, *Several translation units*).

## JSON encoding

`lean-cfront --emit=json` writes the elaborated `Program` as one JSON
document (RFC 8259), so that a backend can be written in any language. The
encoder and decoder are `LeanCFrontend.Ast.JsonCodec.encodeString` and
`decodeString` (`Ast/Json.lean`). Decoding the encoding gives back exactly
the same program, which the test suite checks on every program it
elaborates (`--emit=json-roundtrip`). The JSON
Schema `docs/ast.schema.json` (draft 2020-12) describes the same encoding,
and `tests/json/run.sh` validates the encoder's output against it.
`lean-cfront --decode-json FILE` reads an encoding back, checks its round
trip, and writes its summary (or, with `--emit=json`, its encoding again).

### Versioning

The document is an object whose first members are

```json
{"format":"cfrontend/ast","version":1,"capabilities":["sizeof-erased-vm","used-externals"], ...}
```

This document describes version 1. **Version 1 is not frozen**
(decision 36, which replaces the freeze of issue #39 and decision 22):
the project has no consumers that need a stable format yet, so any
change to the AST, including a new constructor or kind, a new
enumeration string, or a change in the meaning, name or type of a
member, is made in place in version 1. Every change is announced in
`STATUS.md`, *Notes for consumers*, with the commit it starts at, and
a consumer that reads JSON should regenerate its documents with the
commit it pins. A document is therefore read only by a decoder of the
commit that wrote it (or a commit with the same encoding, by *Notes for
consumers*): the `version` member does not tell documents of different
commits apart. The version is raised (to 2) once a consumer needs
documents of different commits to stay compatible, and the rules for
reading older documents are set then.

`capabilities` lists guarantees of the producer that a consumer can
check on the raw document, before decoding it, without a new version: a
change that a consumer must be able to rely on, and could not tell from
the members alone, adds one (`Ast.JsonCodec.capabilities`). The encoder
writes the member in every document, from the commit that introduced it
on (#386); a document without it was written before. The capabilities:

- `"sizeof-erased-vm"`: every `sizeofType` and `alignofType` node whose
  operand as written had a size expression that the AST does not keep has
  `"erasedVM": true` (*Variably modified types*, *Size expressions the AST
  does not keep*). In a document without the capability, a node without
  the member may have dropped one.
- `"used-externals"`: the `usedExternals` member lists every external
  symbol the unit uses (*Used external identifiers*), and its absence
  means there are none. In a document without the capability, the member
  may be absent or list fewer.

A consumer tests whether a capability is in the array, not what the whole
array is: later commits add to it. The decoder accepts a document with or
without the member; when present, it must be an array of distinct
strings, and those the decoder does not know are accepted (it relies on
none of them). A decoded program does not hold its capabilities: the
encoder writes its own (`Ast.JsonCodec.capabilities`) unless given others
(`encodeStringAux p caps`), and a program decoded from a document is
encoded again with the capabilities it declared that this encoder has
(`declaredCapabilities`, `decodeBytesWithCapabilities`): `--decode-json
--emit=json` of a document without the member writes `"capabilities":[]`,
not a guarantee the document never made, and drops a capability this
decoder does not know, whose members it ignored.

`decode` checks `format` and `version` before anything else, and refuses
any other format (`json.format`) or version (`json.version`, "unsupported
format version N; this decoder reads version 1 only"). It reads version 1
only. It ignores unknown members, and refuses an unknown kind, constructor or enumeration string, a
member of the wrong JSON type, a missing required member and a key
given twice in one object, whether the decoder knows the member or not
(*Decoding*). A consumer in another language should do the
same.

The JSON Schema `docs/ast.schema.json` describes exactly the members that
the encoder of its own commit writes, and stays strict
(`"additionalProperties": false` on every object), so that the test suite
catches any member the encoder writes and this document does not
describe. Validate a document against the schema of the commit that
wrote it, if at all: another commit's schema, like another commit's
decoder, may describe a different encoding.

### General rules

- **Output.** Compact (no whitespace between tokens), UTF-8, with a single
  final newline. The output is deterministic: the same program always gives
  the same bytes. Object members appear in the order this section gives,
  which is the order of the fields in the Lean definitions.
- **Structures** (`Composite`, `GlobalVar`, ...) are objects whose keys are
  the Lean field names, every field present except the optional members
  this section names, which are omitted exactly when they have their
  default (or are none), and which the decoder then restores.
- **Inductive types whose constructors all lack arguments** (`IntKind`,
  `ConvKind`, `Linkage`, ...) are strings: the constructor name, exactly as
  in Lean (so `Visibility.protectedVis` is `"protectedVis"`). `IntKind`'s
  one constructor with arguments, `bits`, is written as its carrier's name
  with a sibling width member (`width`, `compatibleWidth` or `elemWidth`;
  *Types*).
- **Other inductive types** are objects whose first member is `"kind"`, the
  constructor name, followed by the constructor's arguments under their
  Lean names. A constructor without arguments is then an object with only
  `kind` (for example `{"kind":"break"}`).
- `Option` is the value, or `null`. `Bool` is `true` or `false`. `String` is
  a JSON string; `Array` and `List` are arrays.
- **Integers** (`Nat` and `Int` fields: sizes, offsets, values, widths,
  indices, lines) are JSON numbers when their magnitude is at most
  2^53 - 1 = 9007199254740991, and decimal strings otherwise (for example
  `"18446744073709551615"`, `"-9223372036854775808"`). Every number written
  is therefore exactly representable as an IEEE 754 double, so a consumer
  that reads numbers as doubles (JavaScript, many JSON libraries) still
  reads every value exactly, and a decimal string is never a small value.
  The decoder accepts either form for any value, as long as it is an
  integer; a string must be canonical (`-?(0|[1-9][0-9]*)`, at most 1000
  digits, no `-0`).
- **Floating-point bit patterns** (`floatConst`, the parts of
  `complexConst`, `float32`, `float64`, `float80`, `float128`) are strings:
  `0x` and lowercase hexadecimal digits, zero-padded to 8 digits for
  binary32, 16 for binary64, 20 for x87 extended and 32 for binary128. For
  example `1.5f` is `"0x3fc00000"`, `-2.25` is `"0xc002000000000000"`,
  `1.0L` is `"0x3fff8000000000000000"` on `x86_64-linux` and
  `"0x3fff0000000000000000000000000000"` on `aarch64-linux`. The pattern is
  exact: NaN payloads and the sign of zero are kept. The decoder takes the
  format of a `floatConst` or `complexConst` from the node's type and the
  program's `target`: binary32 for `float` and `float _Complex`, binary64
  for `double` and `double _Complex`, and for `long double` the target's
  `long double` format (x87 extended on `x86_64-linux`, binary128 on
  `aarch64-linux`, binary64 on `x86_64-linux-ldbl64`; binary64 for a target
  name it does not know, which the checker refuses). It refuses a constant
  of another type, or a pattern that does not fit the format; it accepts
  fewer digits than the padding. Since the format is not written,
  `--emit=json` and `JsonCodec.encodeChecked` refuse a program (built
  through the library, or by an elaborator bug, since the checker rejects
  one) with a floating constant whose pattern is not in its type's format
  (`internal.json-float`), which would otherwise decode as another program.
  They refuse an integer kind `bits` of a width that `IntKind.bitsWidthOK`
  does not allow, which the decoder refuses (`internal.json-width`; the
  elaborator makes none).
- **Types are interned.** Every `QualType` that occurs in the program is
  listed once in the top-level `types` table, and every type is written as
  its index in the table (a *type reference*, a JSON number). An entry
  refers only to entries before it, so the table can be read in one pass.
  Equal types (equal including the typedef name they were written with)
  share one entry.
- **Source files are interned** in the top-level `files` table, and a
  `SrcPos` is written as the array `[file, line, col, offset]`, where
  `file` is an index into `files`. As in `SrcPos`, lines and columns are
  1-based, column 0 means unknown, and `offset` is the token's byte offset
  in its file's text (*Source positions*; 0 also for a position that is
  not a token's).
- The tables `types` and `files` list entries in order of first use: the
  encoder writes the document in order, and adds a type (or file) to its
  table when it first writes a reference to it, after the type's own
  component types. So the first references to the types appear in the
  document (after the tables) in increasing order of index, apart from
  component types, which come just before the types that contain them.

### The program

| key | value |
|---|---|
| `format` | `"cfrontend/ast"` |
| `version` | `1` |
| `capabilities` | array of strings, `["sizeof-erased-vm","used-externals"]` for an elaborated program (*Versioning*; fewer for a program decoded from a document that declared fewer); the encoder always writes it, and the decoder accepts a document without it |
| `target` | the target's name, `"x86_64-linux"` |
| `files` | array of file names |
| `types` | array of type entries (below) |
| `composites` | array of `Composite` |
| `enums` | array of `EnumInfo` |
| `globals` | array of `GlobalVar` |
| `functions` | array of `FunctionDecl` |
| `strings` | array of `StringData` |
| `typedefs` | array of `{"name":S,"type":T}`, the file-scope typedef names by name |
| `fileAsms` | array of `{"template":S,"loc":P}` (and `"templateHex":S` when the bytes are not UTF-8, as for an `AsmInfo`), the file-scope `asm` statements; optional: absent means none, and the encoder omits it when there are none |
| `builtins` | array of `{"name":S,"params":[P...],"result":R}` (then `"variadic":true` for a variadic one), the embedder's builtins, in the form of the environment's JSON (`docs/INTERFACE.md`); optional: absent means none, and the encoder omits it when there are none |
| `pragmas` | array of `{"text":S,"loc":P}`, the pragmas outside function bodies (*Pragmas*); optional: absent means none, and the encoder omits it when there are none |
| `sharedGlobals` | array of `GlobalVar`, the other C identifiers of the objects' symbols (*Objects*); optional: absent means none, and the encoder omits it when there are none |
| `sharedFunctions` | array of `FunctionDecl`, the other C identifiers of the functions' symbols (*Functions*); optional, as `sharedGlobals` |
| `usedExternals` | array of strings, strictly increasing (each once, sorted by code point; the decoder refuses another order), the external symbols the unit uses (*Used external identifiers*); optional: absent means none, and the encoder omits it when there are none |
| `sections` | array of `[F,N]`, the sections (*Source positions*): `F` an index into `files`, `N` the offset of the section's first token; each file's starts increase strictly and two consecutive sections are of two files (the decoder rejects others); optional: absent means none, and the encoder omits it when there are none |

### Types

A type entry is a `QualType`: the members of its `CType` (a `kind` and that
constructor's fields), then `quals`, an object `{"const":B,"volatile":B,
"restrict":B}`, with a fourth member `"align":N` when the type has the
alignment N of an aligned typedef (*Types*; N a power of 2, at least 2;
absent for none, so older documents decode unchanged) and a member
`"mayAlias":true` when it is a may-alias type (*May-alias types*; absent
for false, and the decoder refuses `false`), then `written`,
the typedef name or `null` (*Types*, *Typedef names*).

| `kind` | other members of the `CType` |
|---|---|
| `void` | |
| `int` | `k`: integer kind |
| `enum` | `id`: index into `enums` |
| `float` | `k`: `"float"`, `"double"` or `"longDouble"` |
| `complex` | `k`: `"float"`, `"double"` or `"longDouble"` (the corresponding real type) |
| `pointer` | `pointee`: type reference |
| `array` | `elem`: type reference; `len`: `{"kind":"fixed","n":N}`, `{"kind":"incomplete"}`, `{"kind":"variable","bound":S}` or `{"kind":"unspecified"}` |
| `function` | `f`: a function type |
| `composite` | `id`: index into `composites` |
| `nullptr` | |
| `atomic` | `base`: type reference to the unqualified base type (no qualifiers, no typedef name); `size`: N; `align`: N (both 0 when `base` is an incomplete structure or union, *Atomic types*) |

For example `const char *` is two entries:

```json
{"kind":"int","k":"char","quals":{"const":true,"volatile":false,"restrict":false},"written":null}
{"kind":"pointer","pointee":0,"quals":{"const":false,"volatile":false,"restrict":false},"written":null}
```

An integer kind is one of `"bool"`, `"char"`, `"schar"`, `"uchar"`,
`"short"`, `"ushort"`, `"int"`, `"uint"`, `"long"`, `"ulong"`, `"llong"`,
`"ullong"`, `"int128"` and `"uint128"`. A `bits signed width` kind is
written as its carrier (`"schar"`, `"uchar"`, `"short"`, `"ushort"`, `"int"`, `"uint"`, `"long"`, `"ulong"`, `"int128"` or `"uint128"`)
with a member `"width"`, N, after `k` (`{"kind":"int","k":"ulong","width":40,...}`);
`width` is absent for every other kind, so older documents decode
unchanged, and a reader that ignores it sees the carrier type. An integer
kind outside the type table, `EnumInfo.compatible` and `StringData.elem`,
is written the same way, with its width in the member `compatibleWidth` or
`elemWidth` after it (#276); the decoder checks it as it checks `width`.

A function type (`FunType`) is not interned on its own: it is the object
`{"ret":T,"params":[T...],"variadic":B,"prototyped":B}` with type
references, both inside a `function` type entry and where it appears
elsewhere (`FunctionDecl.type`, `call`'s `fnType`).

### The tables

- `Composite`: `tag` (string or null), `isUnion`, `members`, `size`,
  `align`, `complete`, `hasFlexibleArray`, `packed`, `fileScope`,
  `inFunction`, the optional `"defRange":[P,P]` (absent means none),
  the optional `"transparentUnion":true` and `"mayAlias":true` (absent
  means false; *May-alias types*), and the optional
  `"linkedForward":[N...]` (absent means empty; the decoder rejects it on a
  complete or untagged entry, and an entry it names that is not a
  completion of the tag), and the optional `"linkedCompatible":[N...]`
  (absent means empty; the decoder rejects it on an incomplete entry, and
  an entry it names that is the entry itself, does not list the entry in
  turn, or is not a compatible definition of the entry's kind and tag as
  *The composite table* describes, `Ast.linkedPairError?`). The typed
  source tree's decoder refuses both lists, which only linking sets.
- `Member`: `name` (string or null), `type` (type reference), `offset`,
  `bitField` (null, or `{"unitOffset","unitSize","bitPos","width",
  "signed"}`), `align`, and the optional `"alignas":N`, `"gnuAligned":N`
  and `"declRange":[P,P]` (absent means none).
- `EnumInfo`: `tag`, `compatible` (integer kind), the optional
  `"compatibleWidth":N` (the width of a `bits` kind; absent for any other), `fixedUnderlying`,
  `enumerators` (array of `{"name":S,"value":I}`), `constantsHaveEnumType`,
  `complete`, `fileScope`, `inFunction`, and the optional
  `"defRange":[P,P]`.

A `GlobalVar` and a `FunctionDecl` are objects with their fields as named
in Lean, in order, ending with `loc`, and then the optional members
`"outputLoc":P` and `"declLocs":[D...]` (*Objects*, *Functions*), and for
a `GlobalVar` `"explicitAlign":N` (a power of 2, at most `align`) and
`"common":true` and `"nocommon":true`, and for both `"ownAttrs":A` (the symbol attributes, as
`attrs`; *Objects*), and for a `FunctionDecl` `"typeQuals":Q` (its
qualifiers, as a type's `quals`; *Qualified function types*): absent means
none (or false), and the encoder omits them then. The decoder rejects `"common":false` and `"nocommon":false`, `common` on an object that
is not an external tentative definition or is thread-local, and `nocommon` on one of those
or on a common object. A `DeclLoc` D is
`{"loc":P,"scope":"file"|"block","status":"definition"|"tentative"|"declaration","storage":"extern"|"static"|"none"}`,
with `"implicit":true` after them for an implicit declaration (absent
means false), and then the optional `"alignas":N` and `"gnuAligned":N`
(#111; absent means none, and the encoder omits them then: a document
written before them decodes as declarations without alignment
specifiers), and the optional `"spelling":{"type":S,"ret":S,"params":[S|null...]}`
(#193), each of its members optional (absent means none, or for
`params` empty), and the whole omitted when it has none; a document written
before it decodes as declarations without typedef names. Then the optional
`"provenance":{"system":B,"origin":"include"|"marker","sha256":S}` (#194;
*Declaration provenance*), with `sha256` omitted when it is none; the
whole is omitted when it is none, and a document written before it decodes
as declarations without provenance. Then the optional `"scopeStart":P` and
`"scopeEnd":P` (#117; *Objects*), each omitted when none; the decoder
rejects a line or column 0 in either, either on an implicit declaration, a
`scopeEnd` at file scope, a `scopeStart` before the identifier, and a
`scopeEnd` not after the identifier and `scopeStart`, in the order of the
unit (*Source positions*: by offset in one file, else by the document's
`sections`, not checked for two files that it has no sections of); a
document written before them decodes as declarations
without them. The decoder rejects a `sha256` that is
not 64 lower-case hexadecimal digits, and one with the origin `marker`. The decoder
rejects an empty `spelling`, a `params` whose elements are all `null`, and an implicit declaration that is not a
`declaration` without a storage-class specifier, a tentative definition at
block scope or with `extern`, and facts impossible for the entity: for an
object, an implicit declaration or a block-scope declaration without
`extern` or `static`; for a function, a tentative definition or a
block-scope `static` declaration, and alignments that are not powers of
2, an `alignas` on a function's declaration or on an implicit one, and a
declaration's alignment above its object's `explicitAlign`. (Before #77, `declLocs` was an array of positions P.)

### Expressions

An `Expr` is a single object: the node's constructor as `kind`, then the
expression's `type` (type reference), `cat` (`"lvalue"` or `"rvalue"`) and
`loc` (position), then the node's fields. The node fields are named as in
Lean, except that a field named `kind` in Lean is written `convKind`,
`arithKind` or `cmpKind`, so as not to collide with the constructor's
`kind`. `E` is an expression, `T` a type reference, `N` and `I` integers.

| `kind` | members after `type`, `cat`, `loc` |
|---|---|
| `var` | `v`: `{"kind":"local","name":S}` or `{"kind":"global","symbol":S}`, then, for a reference through another name of the symbol (*Objects*), `"name":S` (optional: absent means the entry's own name) |
| `intConst` | `value`: I |
| `floatConst` | `bits`: bit pattern |
| `complexConst` | `re`, `im`: bit patterns of the parts |
| `stringLit` | `symbol`: S |
| `sizeofType`, `alignofType` | `operand`: T; `value`: N; then `"erasedVM": true` when set (optional: absent means false; *Variably modified types*) |
| `vlaSizeof` | `operand`: T; `size`: E |
| `vlaBoundExpr` | `bound`: S; `size`: E; `rest`: E |
| `conv` | `convKind`: conversion kind; `e`: E; `fromCast`: B, written only when true (a missing member is false); `fenvAccess`: B, likewise; `replaced`: array of conversion kinds, written only when not empty (a missing member is empty; the decoder rejects an empty array) |
| `unary` | `op`: `"neg"` or `"bitNot"`; `arithKind`; `e` |
| `logNot` | `e` |
| `arith` | `op`: arithmetic operator; `arithKind`; `lhs`; `rhs`; `fenvAccess` (optional, as for `conv`) |
| `cmp` | `op`: comparison operator; `cmpKind`; `lhs`; `rhs`; `fenvAccess` |
| `ptrAdd` | `ptr`; `idx`; `elemSize`: N; `subtract`: B |
| `ptrDiff` | `lhs`; `rhs`; `elemSize` |
| `vmPtrAdd` | `ptr`; `idx`; `elemSize`: E; `subtract`: B |
| `vmPtrDiff` | `lhs`; `rhs`; `elemSize`: E |
| `logAnd`, `logOr`, `comma`, `assign` | `lhs`; `rhs` |
| `cond` | `c`; `t`; `e` |
| `deref` | `e`; `subscript`: B, written only when true (a missing member is false) |
| `addrOf` | `e` |
| `labelAddr` | `function`: S (the function's symbol); `label`: S |
| `member`, `bitField` | `e`; `composite`: N; `index`: N |
| `complexPart` | `imag`: B; `e` |
| `compoundAssign` | `op`; `arithKind`; `lhs`; `rhs`; `computeType`: T; `toCompute`, `fromCompute`: conversion kinds; `fenvAccess` |
| `ptrCompoundAssign` | `lhs`; `idx`; `elemSize`; `subtract` |
| `vmPtrCompoundAssign` | `lhs`; `idx`; `elemSize`: E; `subtract` |
| `intPtrAddAssign` | `lhs`; `ptr`; `elemSize`; `fromCompute`: conversion kind |
| `incDec` | `pre`: B; `inc`: B; `lhs`; `arithKind`; `computeType`: T; `fenvAccess` |
| `ptrIncDec` | `pre`; `inc`; `lhs`; `elemSize` |
| `vmPtrIncDec` | `pre`; `inc`; `lhs`; `elemSize`: E |
| `call` | `fn`: E; `args`: [E...]; `fnType`: function type; then the optional `"generated":true` (absent means false; *Calls the lowering generates*) |
| `builtin` | `b`: builtin; `args`: [E...]; `name`: S, the callee's spelling (always written; optional on reading, where its absence means the builtin's usual spelling, `__builtin_clz` for `clz w`); `fenvAccess` |
| `vaArg` | `ap`: E |
| `compoundLit` | `name`: S; `init`: [initialisation step...] |
| `stmtExpr` | `locals`: [S...]; `body`: [statement...]; `value`: E or null |
| `atomicLoad` | `obj`: E; `order`: memory order; `buffer`: B (optional, `false` when absent) |
| `atomicStore`, `atomicExchange` | `obj`; `val`; `order`; `buffer` (optional) |
| `atomicRMW` | `op`: read-modify-write operation; `obj`; `val`; `fetchOld`: B; `order` |
| `atomicCompareExchange` | `obj`; `expected`; `desired`; `weak`: B; `success`, `failure`: memory orders; `buffer` (optional) |
| `atomicFence`, `atomicSignalFence` | `order` |

- Conversion kinds: `"intPromotion"`, `"usualArith"`, `"lvalue"`,
  `"arrayDecay"`, `"functionDecay"`, `"toBool"`, `"nullToPointer"`,
  `"pointerToInt"`, `"intToPointer"`, `"pointerToPointer"`,
  `"defaultArgPromotion"`, `"assign"`, `"cast"`, `"toVoid"`,
  `"toTransparentUnion"`.
- Arithmetic operators: `"add"`, `"sub"`, `"mul"`, `"div"`, `"rem"`,
  `"shl"`, `"shr"`, `"bitAnd"`, `"bitXor"`, `"bitOr"`. Comparison
  operators: `"lt"`, `"gt"`, `"le"`, `"ge"`, `"eq"`, `"ne"`.
- `arithKind`: `{"kind":"signed","width":N}`, `{"kind":"unsigned",
  "width":N}`, `{"kind":"float"}`, `{"kind":"double"}`,
  `{"kind":"longDouble"}`, `{"kind":"complexFloat"}` or
  `{"kind":"complexDouble"}`. `cmpKind`: the
  same, or `{"kind":"pointer"}`.
- Memory orders: `"relaxed"`, `"consume"`, `"acquire"`, `"release"`,
  `"acqRel"`, `"seqCst"`. A read-modify-write operation (`AtomicRMWOp`) is
  `{"kind":"arith","op":O,"arithKind":A,"computeType":T,"toCompute":C,
  "fromCompute":C}` (then `"fenvAccess":true` when the flag is set; a
  missing member is false), `{"kind":"nand","arithKind":A,"computeType":T,
  "toCompute":C,"fromCompute":C}`, `{"kind":"ptrAdd","elemSize":N,
  "subtract":B}` (with `"address":true` when set) or
  `{"kind":"intPtrAdd","elemSize":N,"fromCompute":C}`.
- Builtins: `{"kind":K}` for `vaStart`, `vaEnd`, `vaCopy`, `unreachable`,
  `trap`, `fabs`, `sqrt`, `memcpy`, `complex`, `copysign`, `vaArgPack`,
  `vaArgPackLen` and `embedder`; `{"kind":"elementwise","op":O}` with `O`
  one of `"minimum"`, `"maximum"`, `"minimumNumber"`, `"maximumNumber"`;
  `{"kind":"toIntegral","op":O}` with `O` one of `"floor"`, `"ceil"`,
  `"trunc"`, `"round"`, `"rint"`;
  `{"kind":K,"width":N}` for `bswap`,
  `clz`, `ctz` and `popcount`; `{"kind":"overflow","op":O}` with `O` one of
  `"add"`, `"sub"`, `"mul"`; `{"kind":"overflowP","op":O,"signed":B,
  "width":N}`; `{"kind":"objectSize","type":N}`, then `"dynamic":true`
  when the flag is set (a missing member is false);
  `{"kind":"alloca"}` for `alloca none none`, then `"align":N` when
  `align` is `some N` and `"max":N` when `max` is `some N` (a missing
  member is `none`; `max` may be larger than 2^53, a decimal string then).

For example, the lvalue conversion of a local `x` of type `int` (type
reference 3, file 0, line 4, column 10, byte offset 57 in file 0's text):

```json
{"kind":"conv","type":3,"cat":"rvalue","loc":[0,4,10,57],"convKind":"lvalue",
 "e":{"kind":"var","type":3,"cat":"lvalue","loc":[0,4,10,57],"v":{"kind":"local","name":"x"}}}
```

(shown on two lines here; the encoder writes no whitespace).

### Initialisation steps and statements

A subobject step is `{"kind":"member","composite":N,"index":N}` or
`{"kind":"element","index":N}`; a path is an array of steps.

| `InitStep` `kind` | members |
|---|---|
| `store` | `path`; `value`: E |
| `zero` | `path` |
| `string` | `path`; `units`: [N...]; `count`: N |

| `Stmt` `kind` | members |
|---|---|
| `expr` | `e`: E |
| `init` | `name`: S; `steps`: [initialisation step...] |
| `block` | `locals`: [S...]; `body`: [statement...] |
| `ite` | `c`: E; `t`, `e`: statements |
| `while` | `c`; `body` |
| `doWhile` | `body`; `c` |
| `for` | `cond`: E or null; `step`: E or null; `body`; `init`: `{"kind":"expr"}` or `{"kind":"decl","objects":[S...]}`, optional: absent means `none`, and the encoder omits it then |
| `switch` | `e`; `body` |
| `case` | `lo`: I; `hi`: I; `s`: statement |
| `default` | `s` |
| `label` | `name`; `s` |
| `goto` | `name` |
| `computedGoto` | `target`: E |
| `break`, `continue`, `null` | |
| `ret` | `e`: E or null |
| `vlaBound` | `bound`: S; `size`: E |
| `vlaAlloc` | `name`: S; `size`: E; `align`: N |
| `vmDecl` | `name`: S |
| `vmStatic` | `symbol`: S; `type`: T |
| `vlaFree` | `names`: [S...] |
| `vlaExit` | `names`: [S...]; `jump`: statement |
| `asm` | `info`: an `AsmInfo`; `outputs`: [E...]; `inputs`: [E...] |
| `pragma` | `directive`: `{"text":S,"loc":P}` |

An `AsmInfo` is `{"template":S,"basic":B,"volatile":B,"outputs":[...],
"inputs":[...],"clobbers":[S...],"loc":P}`, an output
`{"name":S or null,"mode":"write" or "readWrite","constraint":C}`, an input
`{"name":S or null,"constraint":C}`, each with the optional member
`"written":S` last (#114; absent means the constraint was written as
`C` renders, and the decoder rejects a `written` equal to the
rendering), and a constraint C
`{"places":[...],"earlyClobber":B}`, whose places are
`{"kind":"reg","cls":R}` (R one of `"r"`, `"q"`, `"a"`, `"b"`, `"c"`, `"d"`,
`"S"`, `"D"`, `"x"`), `{"kind":"mem"}`, `{"kind":"imm"}`,
`{"kind":"immNum"}` and `{"kind":"matching","n":N}`. An `AsmInfo`, and a
file-scope `asm`, has the optional member `"templateHex":S` when its
template's bytes are not UTF-8 (`bytes`): the bytes as lowercase
hexadecimal digits, two per byte; it is absent otherwise (a decoder
accepts either case). An `AsmInfo` has the optional member
`"percentClobbers":[N...]` last, absent when empty (the decoder checks
that the indices increase and are indices of `clobbers`).

### Objects, functions and strings

- `GlobalVar`: `name`, `symbol`, `type` (T), `linkage` (`"external"`,
  `"internal"` or `"none"`), `status` (`"definition"`, `"declaration"` or
  `"tentative"`), `threadLocal`, `tlsModel` (null, `"globalDynamic"`,
  `"localDynamic"`, `"initialExec"` or `"localExec"`), `align`, `attrs`,
  `init` (null or a `GlobalInit`), `readOnly`, `loc`, then the optional
  members above (`outputLoc`, `declLocs`, `explicitAlign`, `common`,
  `nocommon`, `labelOwner`).
- `SymbolAttrs` (`attrs`): `sectionName`, `aliasOf` (strings or null),
  `weak`, `visibility` (null, `"default"`, `"hidden"`, `"protectedVis"` or
  `"internalVis"`), `used`.
- `GlobalInit`: `typed` (a static initialiser) and `flat` (array of data
  items), then the optional `"freeFloat":P`, omitted when absent (a
  document without it decodes as before), then the optional
  `"flexCount":N` (N ≥ 1), omitted when 0.
- Static initialisers (`StaticInit`): `{"kind":"scalar","e":E}`,
  `{"kind":"array","elems":[...]}`, `{"kind":"string","units":[N...]}`,
  `{"kind":"struct","members":[...]}`, `{"kind":"union","index":N,
  "init":...}` and `{"kind":"zero"}`.
- Data items (`DataItem`): `{"kind":"zeros","n":N}`, `{"kind":"int",
  "width":N,"value":N}`, `{"kind":"float32","bits":"0x........"}`,
  `{"kind":"float64","bits":"0x................"}`,
  `{"kind":"float80","bits":"0x...................."}` (20 digits: the x87
  pattern, whose item covers 16 bytes),
  `{"kind":"float128","bits":"0x................................"}` and
  `{"kind":"addr","symbol":S,"offset":I}` and
  `{"kind":"labelAddr","function":S,"label":S}`.
- `FunctionDecl`: `name`, `symbol`, `type` (a function type, not a
  reference), `linkage`, `definition` (`"none"`, `"external"`,
  `"inlineOnly"` or `"internal"`), `isInline`, `noreturn`, `alwaysInline`,
  `noinline`, `attrs`, `align` (null or N), `body` (null or a
  `FunctionBody`), `loc`.
- `FunctionBody`: `params` (array of `{"var":L,"incoming":T}`, then
  `"fenvAccess":true` when the parameter's flag is set and
  `"outerBound":{"len":A}` when it has one, with an array length `A` (as a
  type's `len`) and then `"static":true` when it has `static`), `locals`
  (array of L), `knr`, `body` (a statement). A local variable `L`
  (`LocalVar`) is `{"name":S,"source":S,"type":T,"align":N,"loc":P}`, then
  the optional `"explicitAlign":N` (absent means none; a power of 2, at
  most `align`), the optional `asmRegister` (S, the register of an
  explicit register variable; absent when none) and the optional
  `"notRegisterable":true` (absent means false, and the decoder rejects
  `"notRegisterable":false`).
- `StringData`: `symbol`, `elem` (integer kind), the optional
  `"elemWidth":N` (as `compatibleWidth`), `units` (array of N),
  then the optional `"func":true` for a function's `__func__` (absent
  means false).

`StorageDuration` is not part of a `Program` and has no encoding.

### Decoding

The decoder (`decode`, and `--decode-json`) is strict about everything
but unknown members (*Versioning*): every object must have the required
members listed here, with the JSON types and values given, and may have
the optional ones; members not listed here are ignored, without looking
at their values. No key may occur twice in an object, that of an ignored
member included (RFC 8259 leaves the meaning of a repeated name open). Every `kind` and enumeration string must be known, and every index (type references, file indices, and the
composite and enum indices of type entries, used or not) must be in
range; a type entry may refer only to earlier entries. An error names the
place in the document, for example `AST JSON decode error at
$.functions[3].body.body.body[2].e.lhs: unknown expression kind "x"`. The
diagnostic identifiers are `json.read` (the file cannot be read),
`json.parse` (not JSON), `json.format`, `json.version` and `json.decode`.

The JSON parser (`LeanCFrontend/Util/Json.lean`) is RFC 8259, with an
explicit stack instead of recursion, so no input can exhaust the native
stack. It refuses nesting deeper than 10,000 arrays and objects, and
numbers with more than 1000 digits, with an error that gives the line and
column. The encoding of any program the elaborator accepts is far within
both limits: the parser's nesting bound (1024 levels) gives at most about
2,100 levels of JSON, and types, however deep, are flat in the `types`
table. A program built otherwise (through the library) may nest more
deeply; `--emit=json` and `JsonCodec.encodeChecked` refuse to encode one
whose document would nest more than 10,000 levels (`unsupported.json-depth`)
rather than write a document the decoder cannot read, and
`decode (encode p) = p` holds for every program within the bound.

`--decode-json` runs `Check.checkWellTyped` on every decoded program, for
the target the file names, unless `--no-check` is given (PLAN.md,
Outputs). A program that decodes but is not well typed is refused with
the diagnostic `json.check`, and nothing is written.

## The typed source tree

From milestone 18 elaboration is two stages (PLAN.md, *Staged
elaboration*): *typing*, which gives the typed source tree
(`LeanCFrontend.TypedSource.Program`, `LeanCFrontend/TypedSource/`), and
*lowering*, `TypedSource.lower : Program → Except LowerError Ast.Program`,
which gives the elaborated AST this document describes. `typeSource`,
`typeSourceBytes`, `typePreprocessed` and the IO forms
(`docs/INTERFACE.md`) return the tree; `lean-cfront --emit=typed-json`
prints it. The elaborated AST, its JSON and every other output are the
same as before the split, byte for byte, but for decision 56's deliberate
change: no `__initv` temporaries, each initialiser value at its own step,
and the later temporaries and objects numbered without them.

### Shape

The tree is the AST with typed bodies: `Program` has the AST's tables,
objects (`Ast.GlobalVar`, without their `init`: see `globalInits` below),
strings, typedefs, file-scope `asm`, builtins, pragmas and shared
declarations, the full `Target` (with its layout facts and lock-free
sizes), `earlyAtomics` (lowering then applies `Link.fixAtomics`, as
`elaborate` always did for such a unit) and `functions`, each an
`Ast.FunctionDecl` whose body's statements are `TypedSource.Stmt`, and
`sourceOnly` (`SourceOnly`): what typing made for the expressions it
checks but does not evaluate and does not keep (the payload string of
`__builtin_nan`, and the string literals and objects with static storage
of a generic selection's other associations, of the operand of
`__builtin_constant_p` and of a compound literal's type name taken as a
list), which lowering never reads and the
AST does not have, so that those expressions, kept as written, refer to
entries that exist: their composites and enumerations, whose ids are
`sourceIdBase` (2^32) and up (renumbered by `TypedSource.IdMap` when the
expression is typed), string literals, objects with static storage (with
their typed initialisers), functions and automatic objects. Their
generated names are typing's own (`base.sN`, numbered apart,
`Elab.freshName`, `freshOwned`), so none names a part of the program,
whose generated names are as without them.
`TypedSource.Expr`, `ExprNode`, `InitStep` and `Stmt` have the AST's
constructors, with the same fields and meaning, and in addition:

- every expression has a **span**, `Span` (`first`, `last`): the indices
  of its first and last token in the translation unit's token stream
  (`Syntax.Loc.first` and `last`; `FrontendResult.tokens`, and
  `TokenOrigins.pieces` for the source text). An expression the
  elaborator makes rather than reads (an implicit conversion, a
  temporary of an atomic operation, a variable length array's
  size, an `asm` immediate) has the span of the source expression, or
  failing that the statement or declaration, it comes from (the
  `return 0` that ends `main` is lowering's, not the tree's: *Lowering*);
- `enumConst (name value)`: an enumeration constant as written, its name
  and its value, which lowering gives as `intConst value` (and which
  `Expr.node` sees as that node; #487). The read of a C23 `constexpr`
  object of arithmetic type is its constant, as in the AST, with the
  read's span;
- `paren (e inner)`: parentheses as written, with the span from `(` to `)`.
  Its type, category and position are `e`'s. Directly nested pairs
  (`((e))`, each pair's first and last token right inside the next's) are
  one node: `inner` is the number of pairs inside the outermost, the
  `i`-th of which has the span `[first + i, last - i]`, so a chain of
  parentheses costs one node, and `Expr.node` looks through it in one
  step. Spans are packed in one number (`Span.ofPair`; token indices
  below 2^32);
- `sizeofExpr (operand value)`: `sizeof` of an expression, with the
  operand as written (typed, not evaluated) and `value`, the AST
  expression `sizeof` gives (`sizeofType`, or `vlaSizeof` with the
  operand's evaluation where 6.5.3.4p2 needs it), whose type, category and
  position the node has (a `sizeof` of an expression of fixed size);
- `offsetof (type designators indices value)`: `__builtin_offsetof` as
  written: the type, each designator resolved (`OffsetofDesignator`: a
  member, `member name path`, with the composites and member indices
  that reach it, the anonymous members containing it first, or an index,
  `index value`, with its value; each with its `span` as written, the
  first one's its identifier's, another's from its `.` or `[` to its name
  or `]`, #527), the typed index expressions in order,
  and `value`, the offset, a `size_t` constant, whose type, category and
  position the node has. Each index is within its array (C11 7.19p3:
  `&(t.designators)`, with `static type t;`, is an address constant): from
  0 to the element count, which only the last designator may reach (one
  past the end), with no upper bound for a flexible array member or a
  zero-length array that ends the type (GNU's flexible array: the last
  member of each structure on the way, or any alternative of a union); the
  offset fits in `size_t` after every designator. GCC folds any index; the frontend rejects one out of
  bounds (`expr.offsetof-bounds`, #336);
- `typesCompatible (a b aBounds bBounds value)`:
  `__builtin_types_compatible_p` as written: its two types, the hidden
  bounds of the variable length array declarators of each (name and size
  expression, typed, not evaluated; an empty name for a variably modified
  `typeof` operand), and `value`, the `int` constant 1 or 0, whose
  type, category and position the node has;
- `alignofExpr (operand value)`: GNU `__alignof__` of an expression as
  written, the operand typed and not evaluated, and `value`, the
  alignment typing gave it (an `alignofType` node, or a `size_t`
  constant), whose type, category and position the node has (#503);
- `unevaluatedBounds (bounds e)`: the size expressions of a type name's
  variable length array declarators that are not evaluated (*Size
  expressions the AST does not keep*), as written: each hidden bound's
  name and its size expression, typed, not evaluated (an empty name for a
  variably modified `typeof` operand, as `typesCompatible`'s), around `e`,
  the expression they are written in, whose type, category and position
  the node has: the `sizeofType` of `sizeof (int (*)[++n])` (a type name
  that is not a variable length array), the `alignofType` of `_Alignof
  (int (*)[n])`, and the conversion of a cast to a variably modified type
  in a static initialiser, `(int (*)[n])0`, whose bounds are not
  evaluated either (#503). Those of a parameter's declarator in a
  prototype in the type name, `sizeof (void (*)(int, int[n++]))`, are in
  `writtenParts` (below, #508). `Expr.node`, and `Expr.rawNode`, which the elaborator matches,
  see `e`, as they see `alignofExpr`'s `value` and `enumConst`'s
  `intConst`; `Expr.ownNode` is the node itself;
- `folded (written value)`: an expression as written, `written`, typed
  and not evaluated, that typing folded to `value`, whose type, category
  and position the node has, and which lowering gives (#508): the read of
  a `constexpr` object folded to its value (C23 6.7.1; `written` is the
  `var`), `__builtin_complex` of constants and the complex `*` and `/` of
  constants folded to a `complexConst`, and a statement expression's
  value that GCC folds to an lvalue, `({ (0, y); })` (`written` the comma,
  `value` the `var` of `y`; one that is the lvalue itself is not wrapped),
  and an `asm` immediate, folded to its integer constant or, its
  conditions decided, to its pointer constant (#514).
  `value` is typing's (the `var` read, or a constant); for a statement
  expression, whose `written` holds the lvalue too, `value` is that
  lvalue with each `folded` node in it replaced by its `value`
  (`unfoldE`), so that what is folded is held once, in `written`, and
  nested ones do not double at each level;
- `foldedArgs (args e)`: the arguments as written that typing folded into
  a builtin's call `e`, typed, not evaluated, in source order (#508): a
  constant memory order (`__atomic_load_n (p, 2 + 3)`) and a constant weak
  flag of the `__atomic` builtins, the weak flag that the generic
  `__atomic_compare_exchange` of an object of a size with no sized
  operation drops (GCC does not evaluate it), the size and the pointer of
  `__atomic_always_lock_free` and `__atomic_is_lock_free` when they fold
  to a constant (and those `__c11_atomic_is_lock_free` folds), the type
  selector of `__builtin_object_size` and
  `__builtin_dynamic_object_size`, the alignment (and the maximum) of
  `__builtin_alloca_with_align` (`_and_max`), the named parameter of
  `va_start` before C23 and its second argument in C23 (typed, with its
  declarations discarded, as GCC does; #514), and the expected value of
  a `__sync` compare-and-swap at file scope, which typing replaces
  (#514). `e` (a `builtinCall`, the `builtin` call itself,
  or the constant it folds to) has the type, category and position;
- `extension e`: GNU `__extension__ e` as written, with the span of the
  keyword and `e` (#508);
- `plus e`: unary `+` as written, with its span, around `e`, its operand
  promoted (#508);
- `calleeWrappers (wrappers e)`: a call of a builtin, or of `alloca`,
  whose name is written inside parentheses or after `&` or `*`
  (`(__atomic_load_n) (p, 0)`, `(&alloca) (n)`), around `e`, the call
  as typing made it, whose type, category and position the node has:
  the operators around the name, outermost first (`paren`, `addrOf` or
  `deref`, each with its span; #514);
- `staticCompoundLit e`: a compound literal at file scope, whose object
  typing makes a static object, around `e`, the `var` of that object
  (#514);
- `realImag (imag e)`: GNU `__real__` or `__imag__` of an operand of
  real type (`imag` for `__imag__`), around `e`, what typing made of it
  (the operand itself for `__real__`, the zero of its type for
  `__imag__`, or a comma that evaluates the operand first; #514);
- `vlaSizeofExpr (operand size evaluate)`: `sizeof` of an expression of
  variable length array type, with the operand as written (typed), the
  size expression (as `vlaSizeof`'s) and whether the operand is evaluated
  (6.5.3.4p2; not when its evaluation would only read a pointer,
  `Elab.trivialSizeofOperand`). The operand is stored once: lowering
  builds its evaluation. Its type is `size_t`, an rvalue.
- `builtinCall (name args unevaluated value)`: a call of a builtin that
  the AST has as another node (`__builtin_expect`, as its first argument
  converted to `long`; `__builtin_constant_p`, `__builtin_huge_val`,
  `__builtin_inf` and `__builtin_nan` and their variants, as constants; a
  library builtin, `__builtin_strlen` or `__builtin___memcpy_chk`, as the
  call of the library function; an atomic builtin, `__atomic_*`,
  `__sync_*` and `__c11_atomic_*`, as the atomic operation typing
  resolved, below), as written: the builtin's
  name, its typed evaluated arguments `args` (none for an atomic builtin,
  whose operands are in its operation), the arguments written after them
  that are typed and checked but not evaluated, `unevaluated` (the hint of
  `__builtin_expect` that is dropped; one that is evaluated is its second
  argument, converted to `long`, in `args`; the operand of
  `__builtin_constant_p`, the payload
  string of `__builtin_nan` and its variants, as a generic selection's
  other associations), and `lowering`, what typing chose that it lowers
  to (`BuiltinLowering`): `arg`, the first argument, possibly converted
  (`conv`, with the conversion's kind and flags, `__builtin_expect`'s);
  `sequencedArg`, the same as the value of a statement expression with no
  objects whose statements evaluate the other arguments, `(void) b`, in
  order (`__builtin_expect` with side effects, *Builtins*), the node that
  `Expr.node` stops at, or, with a temporary (`temp`, AArch64), of one
  that evaluates the first argument into the temporary first;
  `intConst` and `floatConst`, a constant; `libCall`, the call of the
  library function `fn` (a reference to it) with the arguments, `declared` being the type
  of its declaration and `called` the builtin's prototype (through a
  pointer to `called` when `declared` has none; the call is not
  `generated`, as it is a libc builtin's); and `atomic`, the atomic operation typing
  resolved (`AtomicLowering`, below; its calls of the libatomic helpers
  are `generated`, *Calls the lowering generates*). Lowering builds the
  expression, of the node's type, category and position, from the choice
  and the arguments (`lowerBuiltin`, as `Expr.builtinValue` builds it for
  `Expr.node`, which looks through the node to it; for an atomic
  operation, `AtomicLowering.toAst`, and `Expr.node` looks through a
  native one only). Each argument is
  stored once, and nested builtin calls cost what they are written as.
  The builtins the AST has as
  `builtin` nodes keep that node, which has the name as written;
- `atomicCompound (op lhs rhs value)`: a compound assignment (`op` is
  `"+="` and the like) or an increment or decrement (`"++x"`, `"--x"`,
  `"x++"`, `"x--"`) of an atomic object, as written (C11 6.5.16.2p3,
  6.5.2.4p2): the object, the operand (an rvalue, `none` for `++` and
  `--`) and `value`, the atomic read-modify-write typing resolved
  (`AtomicLowering`: a native `atomicRMW` node, or a compare-exchange
  loop), whose expansion has the node's type, category and position.
  `Expr.node` looks through a native one to its node;
- `atomicOp (value)`: the read (lvalue conversion) or the assignment of
  an atomic object that is not lock-free, as typing resolved it
  (`AtomicLowering`: a `load`, or a `store` with its value), which
  lowering expands (*Atomic operations*). Its type is the object's value
  type, and it is an rvalue;
- an atomic operation as typing resolved it, `AtomicLowering`, which
  lowering expands (`TypedSource/LowerAtomic.lean`, *Atomic
  operations*): typing has chosen whether the object is accessed by
  instructions or through the generic `libatomic` functions, declared
  those functions (`LibFn`: the reference, the declaration's type and the
  ABI prototype), converted the operands, computed the sizes, told
  constant orders from those computed at run time (`AtomicOrder`), and
  reserved the temporaries (`__atomic_tmp` and `__atomic_val`, each a
  `LocalDecl` with its `TempId`, *What typing makes*), which lowering
  names. `native e`: an
  operation on a lock-free object with constant orders, or outside a
  function, the tree's atomic nodes as typing made them; `libCall`: a
  call of a `libatomic` function with arguments of its parameters' types
  (the generic builtins with their own buffers, `__atomic_is_lock_free`);
  `load`, `store` (with `value`, the assignment's value after it),
  `exchange` and `compareExchange`: the `libatomic` call with its
  temporary (`tmp`) and compound literal of the value (`val`);
  `rmwLoop`: a read-modify-write of an object that is not lock-free, as a
  compare-exchange loop, with its temporaries (the order computed at run
  time, the address unless the object is named, the operand unless it is
  a constant, the old and new values); `syncCas` and `syncValLoop`:
  `__sync_bool_compare_and_swap` and `__sync_val_compare_and_swap`;
  `unseq`: operands evaluated unsequenced before the operation, each into
  its temporary or only for its effects; `withPre`: an evaluation before
  it. Each operand is a typed expression, stored once;
- `generic (control selected types others index)`: a generic selection
  (C11 6.5.1.1) as written: the controlling expression (typed, without
  lvalue conversion, not evaluated), the selected association's
  expression, whose type, category and position the node has, the type
  of each association in order (`none` for `default`), the expressions of
  the other associations in order, and the selected one's index among
  all. The controlling expression and then each association, its type
  name and then its expression, are typed in source order, and the others
  are typed and checked (6.5.1.1p3) but not evaluated, as the operand of
  `sizeof` is: the names in them resolve as they do in place, a tag or an
  enumerator they declare is in scope from there on (C17 6.2.1p4, p7;
  #344), and the composites, enumerations, functions and automatic
  objects they make are the program's (lowering drops the expressions,
  and declares their automatic objects as it does those of code typing
  drops, below), with generated names of typing's own (`base.sN`,
  numbered apart, `Elab.freshName`, `freshOwned`), so the program's other
  generated names are as without them. Their string literals and objects with static storage
  (with their initialisers), to which nothing the program keeps refers,
  are kept in the source-only storage (`Program.sourceOnly`, below;
  `Elab.State.discarding`). A `default` before an association with a type
  is typed as selected only when it is. `Expr.node` looks through it to the
  selected expression, as through `paren`;
- `stmtExprValue (e temp after)`: the `value` of a statement expression
  whose body allocates variable length arrays, which must be computed
  before they are freed: the rvalue `e` (converted as typing chose), the
  declaration of its temporary (`__stmt_expr_value`) and the statements
  `after` it (the null statements, pragmas, static assertions and
  declarations after the value's expression statement, and the
  declarations of objects
  typing dropped, `Elab.closeScope`). Lowering follows the body with the
  temporary's declaration, its `init` from `e` and `after`, and makes the
  value the temporary's lvalue conversion, of the node's type and
  position (`ExprNode.toAst`);
- `vaListCopy (e temp)`: a `va_list` value that is not an lvalue
  (`va_copy (d, get ())`) on a target whose `va_list` is a structure
  (AArch64), whose address the builtin passes: the value and the
  declaration of the temporary (`__va_list`) that lowering makes a
  compound literal initialised with it. It is an lvalue of `e`'s
  unqualified type;

- the **declarations** of the automatic objects (`LocalDecl`): the
  object (`Ast.LocalVar`), its `index`, its place in the order typing
  made the function's objects, which is the order of the AST's lists but
  not that of the tree (`int x = ({ int y; y; }) + (int){1};` makes `x`,
  `y`, then the literal), and `inBlock`, false for an object only the
  function's `locals` lists: a variable length array object, and an
  object of a scope in code typing drops (below), and `vmScope`, true
  for an object of variably modified type, other than a variable length
  array, that a declaration declares, whose scope there begins for the
  jump rules (C11 6.8.6.1p1, as typing classified its type). The
  tree has no lists of objects: the statement `block (scope body)` and the
  expression `stmtExpr (scope body value)` have the number of their
  scope in the function instead (`scope`: from 1, the body's block, in
  the order typing opened them; 0 for a block typing reads back from the
  AST), nor has the `FunctionBody` a list, which has instead `addressTaken`, the objects whose
  address the source takes, by name in the order they were made, which
  lowering marks `notRegisterable` (a declaration's object has the flag
  only from an alignment specifier), `start`, the position of the
  definition's first token, that of the `return 0` that lowering ends
  `main`'s body with, and `ret`, the return type as the definition
  declares it. Each declaration is where typing
  made its object: the statement `declare d`, for an object a
  declaration declares (after its bounds, before its `init` or
  `initObject`), a variable length array object (before its
  `vlaObject`) and a bound of a type name in a parameter's declarator
  (at the start of the body); and a field of the node that makes an
  object: `compoundLit`'s `decl`, and the temporaries (*What typing
  makes*), `vlaBound`'s `decl` (a hidden bound), `stmtExprValue`'s and
  `vaListCopy`'s `temp`, a `rangeValue`'s `temp` and those of an atomic
  operation. A declaration
  may be in the tree more than once (a value that a split GNU range
  copies, `[0 ... 4] = &(int){1}, [2] = 0`, holds its literal at each
  copy): it is one object. An object made in code that typing drops (a
  constant expression, `int a[sizeof (int){1}];`, the operand of `sizeof`
  or `__alignof__`, an unevaluated `typeof` operand, a generic
  selection's controlling expression, the size expressions of a type
  name that are not evaluated, kept as written (`unevaluatedBounds`: the
  type name of a `sizeof` or `_Alignof` that is not a variable length
  array, `sizeof (int (*)[(int){n}])`, and of a cast in a static
  initialiser, as those of `__builtin_types_compatible_p`), those of the
  type name of `_Alignas` and of a parameter's declarator in a prototype
  that is not a definition's (`int (*fp)(int (*)[(int){n}]);`, #509), an initialiser that a later
  designator overrides, a range temporary whose range is overridden
  entirely) is declared by a `declare` statement at the end of the scope
  it was made in, as the AST lists it there; when that scope is in the
  dropped code too (`int a[sizeof ({ int x; x; })];`, and `sizeof (({
  sizeof ((int){n}); }))`, whose literal the inner `sizeof` drops, #509),
  at the end of the body, with `inBlock` false, as only the function's
  `locals` lists it. So is one of variably modified type (`sizeof ((int
  (*)[n]){0})`, `sizeof (int (*)[!!(int (*)[n]){0} + 1])`), whatever its
  scope: its bounds are never set, and a block that listed it would begin
  the scope of a variably modified identifier, which a jump into the block
  (`case 1: return sizeof ((int (*)[n]){0});`) must not pass (6.8.6.1p1),
  #509.
  One made in an expression that is checked but not evaluated, whose
  objects typing does not keep (`Elab.typedOnly`), is the source-only
  storage's (below), and its `index` means nothing. The statement `seq (body)` is statements in sequence
  where one is written, in the enclosing scope (a `#pragma` before a
  statement), which lowering makes a block without objects; `ret (e)` of
  an expression of type `void` in a function returning `void` (GNU) is
  kept as written, and lowering gives `e; return;`, in a block without
  objects (#527); and the `else` of `ite (c t e)` is `none` (JSON `null`)
  when none is written, a written `else ;` being a `null` statement, which
  lowering gives for both (#527);
- `compoundLit (name init decl)` and the statement `initObject (name type
  init)`: a compound literal, and the declaration of an automatic object
  with an initialiser, with the initialiser as written (`Init`), from
  which lowering makes the steps. `Init` is the initialiser as written,
  the same for an object with static storage (below): `none` (not
  explicitly initialised), `empty key loc span` (empty braces, with
  their position and span), `expr e key` (a
  value converted to the subobject's unqualified type), `scalar e value
  pointer key` (the same, folded: only in a static initialiser, below),
  `rangeValue temp e key` (the value of a GNU range designator that has
  side effects or reads an object, which every element of the range reads
  from the temporary `temp`, an automatic object of the function: at the
  first piece of the range in layout order that later designators leave,
  the other pieces reading `temp`, so that `e` is stored once), `string
  e units key` (a character array from a string literal: the literal as
  written, `e`, with any parentheses around it and its span,
  `char s[] = (("abc"));`, typed and not evaluated, its string in
  `sourceOnly`, and the code units, which lowering stores; #503), `list items loc span` (a braced list, or a scalar's or
  string literal's braces, with the position and span of its braces),
  `compound type loc span init` (a compound literal of the object's type
  as its initialiser, `T s = (T){ .x = 1 };`, which GCC takes as the
  literal's list, an extension: the literal's type name as written, with
  its typedef names, its position and span, and its list, `init`, or its
  empty braces, `(T){}`, which lowering lowers as if written alone) and `steps` (steps already made,
  which lowering keeps in order: the compound literal of an AST
  expression typing reads back, `Expr.ofAst`). Each item of a list (`InitItem`, in list order) has its
  `designators` as written (`member name loc span`; `index e value span`
  and `range lo hi loValue hiValue span`, each index typed, with the value
  typing folded it to), each with its own span, from its `.` or `[` to
  its name or `]` (#527), the subobject typing resolved it to (`path`, from the list's
  own object: each step `(lo, hi)` the elements `lo..hi` of an array, or
  the member `lo` of a structure or union; brace elision makes it longer
  than the designators, and an item without designators has the path of
  the subobject after the previous one, C11 6.7.9p17), its initialiser,
  and what lowering makes of it (`use`, `ItemUse`): `live`, lowered;
  `overridden`, when later items override all of what it initialises
  (6.7.9p19; the diagnostics, the `init.override` warning among them, are
  typing's); or `noop`, when it initialises and overrides nothing (empty
  braces for the whole of a flexible array member of an object with
  static storage, which GCC ignores). Each item also has, from #530, its
  own `span` as written (from its first designator, or its initialiser,
  to the end of its initialiser; empty, `[0, 0]`, for an item of the split
  read of a compound literal, which is not written) and its
  `designatorList`'s (from its first designator to its last, without the
  `=`; omitted for an item without designators). Lowering lowers nothing of an item
  that is not `live`. Each explicit initialiser's `key` is its position in the
  initialiser list (increasing in list order). Lowering resolves the
  initialiser (`TypedSource/Resolve.lean`): it applies the items of each
  list in order, each replacing what earlier ones gave the parts it
  initialises (as typing did, the items not `live` aside), so that it lowers no
  expression of an initialiser a later one overrides, and makes the steps
  of what is left, a designator-free sequence in layout order with
  explicit zero fills (`Resolved.toSteps`), in list order (`initSteps`;
  *Initialisers*). The
  statement `init` keeps the AST's meaning, with explicit steps: a
  declaration without an initialiser (no steps);
- the variably modified declarators as written (*Variably modified
  types*). A declaration's bounds are its `vlaBound` statements, each the
  promoted size expression of one of its declarator's (or specifiers')
  variable lengths, in order, before the declaration, as in the AST. The
  statement `vlaObject (name type elemSize align loc)` declares a variable
  length array object of type `type`: its size is not in the tree, but
  computed by lowering from the type, `elemSize` being the size of its
  innermost element that is not a variable length array. `vmTypeName
  (bounds e)` is an expression `e` (a cast, `sizeof`, `va_arg` or compound
  literal) of a type name of variably modified type, after its bounds as
  written: `vlaBound` statements, and the evaluations of `typeof` operands
  (`typeofOperand`). It has `e`'s type and is an rvalue.
- the statement `typedef (name type)`: a typedef declaration at block
  scope (C11 6.7.8), after the statements that set its bounds when it is
  variably modified (6.7.8p3), with the declared type;
- `typeofOperand (operand value)`: the evaluation of an operand of `typeof`
  of variably modified type (C23 6.7.2.5p2), among the bounds of the
  declaration or type name it is in, in order: the operand as written
  (typed, without lvalue conversion or decay) and `value`, `(void)
  operand`. An operand of `typeof` that is not evaluated (of a type that
  is not variably modified, or that only names an object or designates
  through a null pointer constant) is kept, typed, in the
  `typeofOperands` of the function body it is written in, or of the
  program when it is written outside a function body (at file scope, in
  a member or in a parameter list), in source order; lowering drops it;
  The hidden bounds (`__vla_bound`) have the ids typing reserves and
  lowering names (`TempId`, *What typing makes*), and each is declared
  by its `vlaBound` statement
  (`decl`; `none` for a bound of a type name in a parameter's
  declarator, which a `declare` statement at the start of the body
  declares). The tree has no `vlaFree`, `vlaExit` or `vmDecl` statement:
  lowering makes them (*Lowering*). A block-scope `static` object of
  variably modified type is declared by its `vmStatic` statement, as in
  the AST: its global, with the type lowered, is typing's (its layout
  and its static initialiser are typed against it), and so is the
  reference to it as declared, `*(T *)&g`, which is what its name
  denotes in the function.
- the **integer constant expressions** whose values the AST holds folded,
  in its tables, its types and its statements (`ConstExpr`, #487): each
  as written, typed and not evaluated, with its span, its `sizeof`
  operands and typedef names, beside the value typing folded it to
  (`value`, the expression's own, before any conversion its place
  makes), which is what the AST holds and lowering uses (lowering drops
  the expression, so the AST is as without it). `site` (`ConstSite`) is
  its place: `enumerator enum name`, the value of an enumerator, by its
  enumeration's id and its name; `arrayBound`, the length of an array
  declarator of fixed length (`ArrayLen.fixed`), in any declarator or
  type name, a typedef's, a member's, a parameter's or a cast's
  included; `bitWidth member`, the width of a bit-field (`none` for an
  unnamed one); `alignas`, the operand of `_Alignas`; `aligned`, the
  argument of `__attribute__ ((aligned (e)))`; `staticAssert`, the
  condition of `_Static_assert`, which the AST does not keep at all; and
  `alignasType`, the type name of `_Alignas (type)`, as an
  `alignofType` with the type name's span (in an `unevaluatedBounds` when
  it has bounds), its value the alignment (#508);
  `caseLabel`, `caseLow` and `caseHigh`, the value of a `case` label and
  the ends of a GNU case range (the `case` statement's `lo` and `hi` are
  the values converted to the promoted type of the controlling
  expression, 6.8.4.2p5; an empty range makes no statement, but its ends
  are kept). They are in the `constExprs` of the function body they are
  written in, as `typeofOperands` (an old-style definition's parameter
  declarations included), or of the program when written outside a
  function body, in source order (`ConstExpr.sourceOrder`: by the first
  token of the span, an expression before those inside it, so that
  `int a[sizeof (int[2])]` has the bound `sizeof (int[2])` and then
  `2`); those of an expression checked but not evaluated whose objects
  typing does not keep are kept with it, renumbered as it is, and those
  of a type name typing does not type again (a compound literal it
  rewrites as its list, `int a[2] = (int[1 + 1]){3, 4};`) are kept too. An
  object with static storage that code checked but not evaluated declares
  (a generic selection's other association, `({ static int m; m; })`)
  is in the source-only storage, and what the tree keeps of that code
  refers to it by its symbol there. Each is
  where its value was folded once: a typedef's bound is kept at the
  typedef, not at each use. A constant expression elsewhere is already
  in the tree as written: an array designator's index (`index e value`),
  an offsetof index, an `asm` immediate, or a static initialiser's
  scalar (`scalar e value`).
- the **parts of declarations as written** that the AST does not hold
  (`WrittenPart`, #508): `prototypeBound bound size`, the size expression
  of a variable length array declarator of a parameter of a prototype
  that is not a definition's (`void g(int n, int a[n++]);`, the
  parameter types of a function pointer's, in a declarator or a type
  name, `sizeof (void (*)(int, int[n++]))`), typed and not evaluated, with
  its hidden bound's name and the parameters in scope there, which its
  `local` references name (those before it in its prototype, then those
  of each prototype around it, innermost first, each by name and
  adjusted type: in `int k(int n) { void q(int n, int c[n]); }`, `q`'s
  `n`; a definition's own parameters' bounds are in its parameters), by
  reference, `scope count`: the first `count` parameters of the
  `prototypeParams span params outer` part of the same `writtenParts`
  whose `span` is `scope`, then those its `outer` gives. That part, kept
  once for each prototype a bound is in (or that is around one), lists the
  prototype's parameters (`params`, those its declarations name, in order,
  by name and adjusted type), its `span` that of its parameter
  declarations (from the first's first token to the last's last), and
  `outer`, for a prototype in a parameter declaration of another
  prototype, the other's span and how many of its parameters are in scope
  there (in `void h(int n, void (*f)(int m, int b[n + m]));`, `f`'s part
  has `m` and `b`, and `outer` `h`'s span and 1). Listing them once per
  prototype keeps the tree linear in the source: a definition with n
  callback parameters `void (*p)(int[n])` listed Θ(n²) at its bounds
  (#546; the decoder refuses a `scope` or `outer` no such part has, an
  `outer` whose span does not strictly enclose the part's, and two
  different such parts of one span); `attrExpr attr index e value`, an expression argument
  of an attribute (`alloc_size`, `alloc_align`, the index of `malloc`,
  and `assume`'s, wherever it is written, #520, and GNU `fallthrough`'s,
  #544: *Attributes*), typed, not evaluated, with its value when it is an
  integer constant;
  and `attrName attr index name wrappers loc span`, an identifier
  argument (the machine mode of `mode`, the deallocator of `malloc`), its
  span the identifier's, with the operators written around it, outermost
  first (`paren`, `addrOf`, `deref`, each with its span: `malloc ((&f),
  1)`). And, from #514: `star loc span`, the `*` of an array declarator
  of unspecified size (`[*]`), as the type has it as
  `ArrayLen.unspecified` but a parameter's own array is adjusted to a
  pointer, so that `void f(int a[*]);` and `void f(int a[]);` have the
  same type; and, from #530, `vlaDeclarator bound loc span`, a variable
  length array declarator (its size not an integer constant expression,
  or `[*]`, whose `bound` is `null`; otherwise the id or name of its
  bound), with its span, from the declarator's first token (its `[` in
  an abstract declarator) to its `]` (`a[n]`, `(*p)[n]`, `[n]` in
  `sizeof (int[n])`, both `w[n]` and `w[n][m]`), in every declarator and
  type name (objects, typedefs, casts, `sizeof`, compound literals,
  parameters, with `static` or qualifiers in the brackets), which the type
  does not keep: a parameter's own array is adjusted to a pointer;
  `typeofType unqual type loc span`, a `typeof (type-name)` or
  `typeof_unqual (type-name)` specifier, with the type name's type as
  written (with its typedef names and qualifiers, which `typeof_unqual`
  removes from the declared type); `text owner index value loc span`, a
  string literal typing reads as text, the argument `index` of the
  attribute `owner` (`section`, `alias`, `visibility`, `tls_model`,
  `deprecated`, `nodiscard`) or the message of `_Static_assert` (owner
  `_Static_assert`, index 1), or, from #524, the assembler name of a
  declarator (owner `asm`, index 0: `int x asm ("y");`, whose symbol, or
  an explicit register variable's register, holds only its value);
  `boundSize bound size`, a size expression
  of a variable length array declarator that the tree holds nowhere
  else (in the type name of a compound literal that GCC takes as its
  object's initialiser list, not evaluated; or one that reads a bound,
  a `__vla_bound` object of `--emit=c` output, whose array has that
  bound); and `boundAssign bound written loc span`, the assignment of a
  `__vla_bound` object of `--emit=c` output that typing takes as the
  `vlaBound` statement, with the constructs written for it (`paren`,
  `assign`, `var`, each with its span); `typeName name type loc span`, the
  type name as written of an expression whose node does not hold it
  (`va_arg`'s, whose node has the type unqualified, as the AST has it),
  or, from #530, the type name of `sizeof`, `_Alignof`, `__alignof__`,
  `typeof`, `typeof_unqual` or `__typeof__` at the type name's own span,
  or the type the specifiers of a declaration that declares nothing give
  (`typedef int T; void f (void) { T; }`), at the declaration's span,
  or the type a typedef declaration gives a name, as written, at the
  identifier's position, with the init-declarator's span and, from #524,
  the name declared (`name`; none for the others: the name's
  type in `typedefs` has the name itself as its spelling, so `typedef A
  B;` has no `A` there, and a redefinition keeps the first's), or an
  enumeration's underlying type as written (the enumeration keeps only
  its integer kind);
  `parens spans`, the parentheses around a compound literal that
  GCC takes as its object's initialiser list (`Init.compound`) or around
  a string argument of an attribute (a `text`), and, from #524, those of
  a parenthesised declarator, in every declarator (`int (c)[2];`, `int
  (*(d))(void);`, `sizeof (int (*)(void))`, a parameter's, a member's, a
  K&R parameter's declaration, a function definition's), which only
  group it, each pair's span, outermost first; and, from #518, `atomicBase type loc span`, the type
  `_Atomic` makes atomic, as written, with its typedef names and
  qualifiers, which the atomic type does not keep (its base,
  `CType.atomic`, is an unqualified type without a typedef name: with
  `typedef int T;`, `_Atomic (T)` and `_Atomic T` are `_Atomic(int)`):
  the operand of an `_Atomic ( type-name )` specifier, with the
  specifier's span, or the type the other declaration specifiers give
  (before their qualifiers; with `__auto_type`, the type inferred from
  the initialiser) for an `_Atomic` qualifier among them, with the
  qualifier's span (the last one's, if there are several); `_Atomic` in
  a pointer declarator or in a parameter's array brackets has none (its
  base is the pointer type the declarator forms, whose pointee keeps its
  typedef names); `modeBase type loc span`, the type that `mode`
  attributes replace, as written, before the first applies, when together
  they change it (`T x __attribute__ ((mode (QI)));` with `typedef int T;`
  has the type `signed char`; none for `mode (SI)` there, which gives `T`
  and keeps it), with the span of the last attribute applied (its name and
  arguments); and `voidParam type loc span`, the sole parameter of type
  `void` (`(void)`, and one written with a typedef name, `(V)` with
  `typedef void V;`), with the parameter declaration's span, which the
  function type, without parameters, does not keep; C23's `()`, the same
  type, has none (#527). From #524: `declaredType type loc span`,
  the type one declaration of an object or a function declares, as
  written, at its identifier's position, with the identifier's span,
  when that type has a typedef name below the outermost ones its
  `DeclLoc.spelling` records (`int (*)(T)` as a parameter's type, `T *`
  as an object's): the type of an entity declared more than once is
  composed from its declarations and has the names of one of them
  (`void f (int (*)(T)); void f (int (*)(U));` has the first's), and the
  spelling only the outermost ones of each; not for a declaration
  through a typedef name of function type (`F f;`), whose names the
  typedef's declaration wrote; and for every declaration in the argument
  of an `assume` attribute, whose `DeclLoc` the entity does not get
  (#520), whatever its names. And `param name type adjusted static loc span`, a
  parameter declaration of a parameter type list (of a declaration, a
  definition, a nested declarator, a type name), with the declaration's
  span, for every declaration but a sole `void` one (`(void)`, and `(V)`,
  its `voidParam`), so that the list as written is there: its
  identifier (none for an abstract declarator; only a definition's
  parameter is an object), the type its declarator gives, before `mode`
  attributes and the adjustment (C11 6.7.6.3p7–8: `int a[]` and `int
  *a` give the function type the same parameter, as do `int g(void)` and
  `int (*g)(void)`), whether its outermost array declarator has
  `static` in its brackets, and its type after them, `adjusted`, with
  its qualifiers (the declaration's, and those in the brackets of an
  array declarator, `int a[const 2]`), which the function type drops
  (C11 6.7.6.3p15: `void f (const int);` is `void f (int);`). Its type
  is the declaration's own, with its typedef names, so that a
  parameter's names are kept where the type of a function declared more
  than once has another declaration's. Lowering drops them, as every written part;
  the AST is unchanged. They are in the
  `writtenParts` of the function body they are written in, or of the
  program, in source order (`WrittenPart.sourceOrder`), as `constExprs`.
  An attribute typing ignores or refuses keeps nothing.

`Program.globalInits` and `sharedGlobalInits`, aligned with `globals` and
`sharedGlobals`, keep each object's static initialiser as written (the
`Init` above, in `TypedSource.StaticObjInit`), each scalar that a later
item does not override folded: `scalar e value pointer key`, the typed
expression converted to its subobject's type, with its parentheses,
`sizeof` operands and typedef names, the value typing folded it to
(`value`, an AST expression: the arithmetic constant, or the address
constant with the conditions on its path folded, that
`Ast.StaticInit.scalar` holds) and the pointer constant the object's bytes
hold for it (`pointer`, `TypedSource.PtrConst`: `int`, `addr` or `label`,
as the data item that holds it; that of the operand of a conversion to
`_Bool` or of a pointer to an integer, of which the bytes hold the truth
or the bits; `none` for an arithmetic constant). An overridden scalar may
be an `expr`, unfolded. `StaticObjInit` also has where the folding first
evaluated a floating operation whose result is free (`freeFloat`) and the
number of elements of a flexible array member it gives (`flexCount`);
`none` for an object with no initialiser (a block-scope `static` object
without one has the initialiser `none`). The tree's objects themselves
have no `init` (`Ast.GlobalVar.init` is `none`). Typing folds each scalar
once (it reports the diagnostics of the folding); lowering makes the
object's `Ast.GlobalInit` from the tree (`TypedSource/StaticData.lean`,
`StaticObjInit.lower`), evaluating nothing. It resolves the initialiser
as for an automatic object (`Init.resolveStatic`: the items applied in
order, each path naming a subobject of the object, with the flexible
array member given as many elements as typing allowed, `maxInitElements`,
so that an item replays as typing placed it, whatever extent later
items give the member; empty braces for the whole member give it none,
and override nothing, as typing resolves them) into
the typed initialiser `TypedSource.StaticInit`, which follows the object's
type (`zero`, `scalar e value pointer`, `string`, `array` of disjoint
index ranges `(lo, hi, init)` in increasing order, `struct`, `union`),
refusing a part initialised by an expression typing did not fold. From
it, it makes `typed`, with every element of each array
(`StaticInit.dense`), and `flat`, the bytes, from the values and the
pointer constants and the program's layout facts (`StaticCtx`). It first
checks that the resolved initialiser is one typing builds for the
object's type (`StaticInit.check`: each part of its type's shape, an
array's ranges disjoint, in increasing order and within its bounds, a
structure's initialiser per member, a union's member one of its own, a
bit-field's value an integer constant, and a pointer constant for every
scalar whose value is not an arithmetic constant), and refuses any other
(a `LowerError`), as it does an object of the tree with an `init`. A
`constexpr` object's value, which typing reads, is `StaticInit.dense` of
its typed initialiser too (`Elab.staticTyped`). The layout uses the
member's `flexCount` elements. When no part of the object is initialised
twice by the items lowering lowers (the common case: typing marks the
items later ones override entirely), lowering makes `typed` and `flat`
in one pass over the items instead, in list order, placing each leaf
straight at its subobject (`Init.lowerDirect`); the result is the same
(the tests compare the two), and a part initialised twice (a GNU range a
later designator splits, a string literal into which one designates, a
union whose member changes) makes it resolve the initialiser.

Typedef names are kept as the AST keeps them (`QualType.written`,
*Typedef names*). Compound assignments, increments and decrements and
statement expressions are the AST's nodes, as written.

`__extension__` is not a node: its expression is the operand's, with the
operand's span.

The declarations of objects and functions (`Ast.DeclLoc`, in each
object's and function's `declLocs`, the shared ones' and the
`sourceOnly` ones' included) are the AST's, with the fields each
declaration's typing gives it where it declares it (#305, decision 71b):
`scopeStart`, the position of the last token of the declarator, after
which the scope begins (C11 6.2.1p7); at block scope `scopeEnd`, the
position of the last token of the innermost block being typed, where it
ends (6.2.1p4: a compound statement, function bodies and statement
expressions' included, or a `for` statement, whose first clause is in
it; the other selection and iteration statements and their
sub-statements hold a declaration only inside one of these); and
`provenance`, from the preprocessor's record of the identifier's token
(*Declaration provenance*). An implicit declaration of a function (with
`-fpermissive`) has neither position, though its identifier is bound at
file scope from the call on (*Objects*); its provenance is that of the
call's identifier. Typing reads the tokens the syntax tree was parsed
from, and the preprocessor's record, from `Elab.DeclSource`, which
`Frontend.declSource` makes; its `provenance?` decides the provenance
alone, so the scopes need only the tokens. Which callers give what:

- every entry point of the library (`elaborate`, `elaborateBytes`,
  `typeSource`, `typeSourceBytes`, their `IO` and `With` forms,
  `typePreprocessed`, `elaborateFile` and `typeFile`) and `include_c`
  give both, so their declarations have scopes and provenance;
- `lean-cfront` on one file gives the tokens for every output, and the
  provenance only for the outputs that show it, `--emit=json`,
  `--emit=typed-json` and their round trips, and for `--run`, whose link
  check takes a declaration in system-header context to be the C
  library's (`Link.checkUses`; the others, which do not need it, are
  spared the hashing); `--run`, `--emit=json` and `--emit=json-roundtrip`
  on several files elaborate each with `elaborateFile`, so with both;
- a caller of `Elab.typeFull`, `typeTranslationUnit`, `elaborateFull` or
  `elaborate` gives what it passes: by default nothing, so neither scopes
  nor provenance; `declSource toks origins (provenance := false)`, the
  scopes without provenance.

`lower` copies the
declarations as they are, so the AST's are the tree's, and no pass after
typing reads the tokens or the syntax tree again. The JSON encoding
writes them as the AST's does (*JSON*, `declLoc`).

### Lowering

`lower` is total and structural (`TypedSource.Expr.toAst` and the
functions beside it, which read the program's composite table,
`LowerCtx`): each node becomes the AST node of the same name; a
`paren` node becomes its operand, a `sizeofExpr`, `alignofExpr`, `offsetof` or
`typesCompatible` node its `value`, an `unevaluatedBounds`, `foldedArgs`, `extension`, `plus`, `calleeWrappers`, `staticCompoundLit` or `realImag` node its `e`, a `folded` node its `value`, a `generic` node its selected expression, a `builtinCall` what its
`lowering` gives, an `atomicCompound` and an `atomicOp` the expansion of
their atomic operation (`AtomicLowering.toAst`, below), and a
`vlaSizeofExpr` node `vlaSizeof` of its size, after a comma that
evaluates the operand (converted to `void`) when `evaluate` is set.

A `vlaObject` becomes the `vlaAlloc` of its size (`vlaSizeAst`, from the
program's target): `len * size(elem)` in `size_t`, where `len` reads the
hidden bound (or is the constant length) and `size(elem)` is the
element's, computed the same way for a variable length array element and
`elemSize` otherwise, each node at the declaration's position. A
`typeofOperand` becomes the expression statement of its `value`, and a
`typedef` statement is removed, and an `initObject` becomes the `init`
statement of its steps (below) (the statements of a block or statement
expression are lowered by `Stmt.toAsts`, which gives each statement's,
none for a `typedef`). A
`vmTypeName` becomes `e` after its bounds (`lowerBounds`): a
`vlaBoundExpr` for each `vlaBound`, whose size stays a subexpression of
the enclosing expression, and `(({ s; })), rest` for each other
statement, outermost first, each at the node's position.

An initialiser (`compoundLit`, `initObject`) is resolved
(`Init.resolveAst`, its items applied in list order, what a later item
overrides not lowered) and becomes its steps (`Resolved.toSteps`,
`initSteps`; *Initialisers*): in layout order, the
members and elements not explicitly initialised zero-filled (`zero` of
an aggregate that nothing initialises, of each other element and member
otherwise, but unnamed bit-fields, and a flexible array member that
nothing initialises), a string's code units as many as the array has
elements, each element of a range given the range's initialiser; then
in initialiser-list order (by key, a `zero` step after the explicit
step that precedes it in layout, steps of one key in layout order). Of
the stores of a `rangeValue`, the first in that order assigns the
temporary (`temp = e`) and the others read it. An `initObject` whose
steps are none (an aggregate with only unnamed bit-fields) gets `zero
[]`, as `init x []` is only a declaration without an initialiser.
Typing's constant evaluator reads a cheaper lowering,
`TypedSource.Expr.toAstConst`, which keeps the nodes it evaluates and
replaces the operands it never reads by placeholders (so a constant does
not cost the lowering of every subexpression again).
`lower` reports no diagnostic about the program: every error and warning
comes from typing, and `LowerError` (`internal.lower`, a frontend bug) is
reserved for a tree that typing did not make. Lowering fails only on
such a tree, in the static initialisers: an object of the tree that has
an `init` of its own; an initialiser (`StaticObjInit.lower`) with an item
whose path names no subobject of the object (`InitCtx.pathType`), or a
part, once resolved, initialised by an unfolded `expr`; or one, resolved,
that `StaticInit.check` refuses, not shaped like its object's type (an array's
ranges out of order or out of bounds, a structure without one
initialiser per member, a union naming no member, a bit-field given an
aggregate or a value that is neither an integer constant nor an address
it can hold, a scalar whose
bytes are an address constant without its pointer constant), or that
gives a flexible array member's count to an object without one. Typing
never builds such a tree: it refuses each of these initialisers with a
source diagnostic (an address in a bit-field narrower than a pointer,
for one, is `init.not-constant`), and on the corpus
and the real code lowering does not fail.

An atomic operation (`AtomicLowering`, in `builtinCall`, `atomicCompound`
and `atomicOp`) becomes its expansion (`AtomicLowering.toAst`, with the
builders of `TypedSource/LowerAtomic.lean`, from the program's target),
at the node's position and of its type: a `native` one its expression;
`libCall` the call; `load` and `exchange` `(call, tmp)`, `store` the call
(then, with `value`, the literal's value) and `compareExchange` the
call, each passing the compound literal of its value and its temporary
by address (*Atomic operations*); `rmwLoop` the statement expression of
the compare-exchange loop; `syncCas` the compare-exchange of the
literal of the old value (native, or through `libatomic`), then, for the
value form, the literal's value; `syncValLoop` the load and the loop;
`unseq` `(void)(L1 + ... + Ln), inner`, the leaves in GCC's order of
evaluation of the target's arguments (backwards on x86-64); `withPre`
`pre, inner`. The temporaries are the ones typing declared.

The AST's lists of automatic objects are built from the declarations
(`TypedSource/Locals.lean`), in one traversal of the body
(`collectBody`), each list in the order of `index`: a function body's
`locals` has every declaration in it, each object once, its objects
whose address the source takes (`addressTaken`) marked
`notRegisterable`; the list of a block or statement expression (by its
`scope`), the declarations in it but not in a block or statement
expression inside it, where an object first occurs, and with `inBlock`.
The hidden bounds of a statement expression's value's type
(`typeBounds`) are read after it, and so are the enclosing scope's,
through as many enclosing statement expressions as return them
(`Collected.keeps`, recorded once for each statement expression). The
declarations lowering reads are those of what it lowers, not of the
operands it drops (a `sizeof`'s operand, a generic selection's
controlling expression and other associations, the written operands of
an atomic compound assignment, which its operation holds). A `declare`
statement is removed, and a `seq` becomes a block without objects.

Lowering makes the statements that end the lifetimes of variable length
arrays and that mark the declarations of variably modified objects
(*Variably modified types*), from the scopes of the tree: the statements
of a body (a block's or a statement expression's) are lowered in turn,
each in the scope the statements before it leave (`LowerCtx.after`: a
`vlaObject` puts its array in scope), and

- a body that allocates variable length arrays ends with the `vlaFree`
  of them, innermost first (`LowerCtx.freeing`): a statement
  expression's after its statements (and after the store of its value
  to its temporary, `stmtExprValue`), and
  the function body's after the `return 0` that ends `main` (below);
- a `goto`, `break`, `continue` or `return` that leaves the scope of
  variable length arrays is wrapped in the `vlaExit` that frees them,
  innermost first (`LowerCtx.exit`): those in scope where it is but not
  where it jumps to, the label (whose number of arrays in scope the
  traversal of the declarations records, `Collected.labels`), the end of
  the innermost loop or `switch`, or out of the function. Typing has
  refused every jump into the scope of a variably modified declaration,
  so that the arrays in scope at the target are the outermost ones at
  the jump;
- the `declare` of an automatic object with `vmScope` (one that a
  declaration declares of variably modified type, other than a variable
  length array) becomes `vmDecl` (`declareAst`), where its scope begins;
  every other `declare` is removed.

The body of `main`, when its definition declares it to return `int` (the
body's `ret`: not the function's type, which composes it with the other
declarations', so that `enum E main(void) {}` after `int main(void);`
gets none), ends with `return 0` (C11
5.1.2.2.3: reaching its closing brace returns 0; `bodyBlockAst`): after
the body's statements, before its `vlaFree`, at the body's `start` (the
position of the definition's first token), the `int` constant 0, wrapped,
as any `return`, in the `vlaExit` of the arrays in scope at the end of
the body. The tree does not have it: the source does not write it.

### What typing makes

The tree records what the source wrote and the choices typing resolved,
and lowering makes the rewrites (PLAN.md, *Staged elaboration*): the
`vlaFree`, `vlaExit` and `vmDecl` statements and the `return 0` that
ends `main` (*Lowering*), the expansions of builtin calls (`lowerBuiltin`)
and of atomic operations (`AtomicLowering.toAst`), the `vlaAlloc` of
each `vlaObject` and the steps of each initialiser. What typing makes
besides is of three kinds.

Choices typing resolves, which lowering reads and does not remake:

- the `fenvAccess` flag of the floating operations and conversions in
  the scope of `#pragma STDC FENV_ACCESS ON` (`TFenv.mark`, with
  `TFenv.offSentinel` at the start of a compound statement where it is
  off again). The flag adds no node: it is the meaning of a node the
  source wrote, or of a conversion typing resolved, fixed by the state
  of the pragma where the operation is written (C11 7.6.1p2), which
  depends on the pragmas before it in the translation unit, at file
  scope and in the enclosing compound statements, and which typing
  tracks as it reads the tokens (`withFenvScope`), as it resolves a
  name;
- `AtomicLowering.native`: an atomic operation on an object that the
  target accesses by instructions (`lockFreeType`, from the layout of
  its type and the target's lock-free sizes), with constant orders, or
  outside a function. Its expression is the tree's own atomic nodes
  (`atomicLoad` and the others, with the AST's meaning) on the operands
  as written and converted, which lowering keeps; the choice between it
  and the `libatomic` forms, which lowering expands, is the target's,
  as the kind of a conversion is;
- `vmStatic` and the `*(T*)&g` view of a block-scope static object of
  variably modified type (*Shape*), which are name resolution and
  layout;
- `LocalDecl.vmScope`, which declarations begin the scope of a variably
  modified object, from typing's classification of their types (shared
  and memoised, so that lowering does not walk each type again), the
  one its jump checks read;
- `FunctionBody.ret`, the return type the definition of `main` declares,
  which decides its `return 0`.

The generated names (issue #405). Each is numbered within its owner and
its role, so that it depends only on what was made before it with the
same owner and role, never on the rest of the unit:

- the automatic objects and temporaries of a function definition (from
  its declarator on) are numbered within the definition and the role, the
  name's base, from 0: a renamed block-scope object `x.N`,
  a compound literal `__compound_literal.N` and the temporaries below,
  `__vla_bound.N` and the others (`Elab.freshName`, `freshLocalSlot`); an
  object the source names and a temporary of the same base (a local named
  `__vla_bound`, renamed) share the numbering, so they never coincide;
- the symbols of string literals (`.str`), of lifted block-scope static
  objects (their names) and of file-scope compound literals
  (`__compound_literal`) are qualified by the source declaration or
  definition that owns them, the function definition they are in or else
  the file-scope declarator (`char *p = "c";`), and numbered within it and
  the role: `.str.g.0`, `y.g.0`, `__compound_literal.p.0`
  (`Elab.freshOwned`; `base.N` for one in a declaration without a
  declarator). Each definition and each other declaration of a name is
  an owner of its own (`Elab.State.owner`): the first definition of `g`
  (a function definition, or a declarator with an initializer) is `g`,
  a later one (a `gnu_inline` definition's out-of-line definition)
  `g.def1`, `g.def2`, ..., and the declarations that are not
  definitions `g.decl0`, `g.decl1`, ... (a string in a prototype's array
  size is `.str.g.decl0.0`), so that a string added to one leaves the
  others' names as they were. Neither the base nor the owner's name has a
  `.`, and the owner's kind and the number are told apart, so two of
  these differ; one that a symbol of the program has all the same (an `asm`
  label) gets a suffix of its own at the end of the unit, the first `.K`
  no symbol has (`Elab/Symbols.lean`);
- in code checked but not evaluated, the numbers are `sN`, of their own
  (`typedOnly`, `discarded`, below).

In

```c
int g(int n) {
  char *s = "ab";
  int a[n];
  int x = 3;
  int b[n + x];
  { int x = 1; int c[x]; return sizeof c + s[0]; }
}
```

the names are `.str.g.0`, `__vla_bound.0`, `__vla_bound.1`, `x.0` and
`__vla_bound.2`, whatever the functions before `g` make. The generated
keys are opaque within their namespace (the symbols of the unit, and the
automatic objects of each function): a consumer may rely on each being
unique there and on its having a `.` (so no C identifier is one), and on
nothing else; their spelling is not part of the interface, and may change
(it did with issue #405, a renaming that keeps every reference bound to
its definition, which `tests/staged/bijection.py` checks). Typing names the objects the source has (literals, renamed and
static objects). The temporaries that only lowering's expansions need,
lowering makes and names:

- the hidden bounds `__vla_bound.N` of variably modified types (typing
  makes the `vlaBound` statements that set them, which the source
  writes);
- the temporary `__stmt_expr_value.N` that holds the value of a
  statement expression computed in the scope of variable length arrays
  (`stmtExprValue`: lowering makes its declaration and initialisation);
- the temporary `__va_list.N` that holds a `va_list` operand that is not
  an lvalue, whose address the builtin passes (`vaListCopy`: lowering
  makes the compound literal);
- the temporary `__range.N` of the value of a range designator that has
  side effects or reads an object (`rangeValue`), which is evaluated
  once;
- the temporaries `__atomic_tmp.N` and `__atomic_val.N` of an atomic
  operation, which lowering's expansion uses.

Typing draws each one's number in its function and role
(`Elab.freshTemp`), and the tree has, wherever the AST has the
temporary's name (its `LocalDecl`, each reference to it, and for a
hidden bound every type that holds it, `array q (variable b)`, and the
`vlaBound` statement that sets it), an opaque id of the temporary
(`TypedSource.TempId`): `%`, a letter for the kind (`b`, `e`, `l`, `r`,
`t`, `v`, in the order above, the two of an atomic operation last), the
number, `N` (`sN` in an expression checked but not evaluated,
`Elab.typedOnly`; `fN` in a prototype scope outside every function
definition, numbered for the unit, which the AST does not keep), `@`, and
the place of the function definition among the unit's (from 1; 0 outside
one), as `%b1@3`, so that an id is one temporary of the unit. No C identifier and no other generated name
has a `%`. Typing compares, lays out and checks the types with the ids,
as it did with the names: an id is one object wherever it is, as the name
was. Lowering lowers a function with the ids, and then names each
temporary in its AST, `__vla_bound.N` and the others (the kind's name and
the number; `TypedSource.nameTemps`, `TypedSource/Temps.lean`): in the
declarations, the lists of objects, the references, the statements and the
types (two functions' temporaries can have one name, each in its own
function). A function whose tree declares no temporary is left as it is. The types are
renamed by a walk that keeps the sharing of the tree's types
(`Ast.RenameBoundsMemo`, as `Ast.EraseEnumsMemo` erases enumerations): a
type holding no id is the same node, and a node met again, the same node
shared, is renamed once, in one cache for the program; the function's AST,
just made, is renamed in place, and an initialiser's value with nothing
to rename (one that the stores of a range share) is kept as it is. In a
program with a hidden bound, the types of the static initialisers are
renamed too (`TypedSource.nameStaticTemps`): the folded initialiser of a
`static` object declared in such a function can keep one (`static _Bool q
= 1 ? 0 : p;`, with `p` a pointer to a variable length array). The `index` of each
temporary's `LocalDecl` is typing's order, as the AST's lists have it.

What is typing's own and not in the tree: the scope markers
`__vm_typedef.N` of variably modified typedefs that set no bound, where
their scope begins, which typing's check of
jumps into the scope of a variably modified declaration
(`stmt.jump-into-vm-scope`) reads, numbered in the function as the
automatic objects are.

Two traversals read the tree (`TypedSource/Traverse.lean`): the
*evaluation traversal*, `foldE`, `foldI` and `foldS`, visits what
lowering keeps (through parentheses, a `sizeof`'s value and not its
operand, a variable length array's `sizeof` operand only when it is
evaluated), for analyses of what the program evaluates or refers to; the
*source traversal*, `foldSrcE`, `foldSrcI` and `foldSrcS`, visits what is
written (each `paren` node and the expression in it, each `sizeof`
operand, not the value typing computed), for readers of the source.

### JSON

`--emit=typed-json` writes the tree in the encoding of *JSON encoding*,
with these differences, which `docs/typed-source.schema.json` describes
(derived from `docs/ast.schema.json` by `tests/json/typed_schema.py`,
which `tests/json/run.sh` checks is up to date):

- `format` is `"cfrontend/typed-source"` (version 1, not frozen, as the
  AST's), and an AST decoder refuses the document, as the typed decoder
  refuses an AST document (`json.format`); `capabilities` follows
  `version`, with the AST's capabilities, which hold of the tree's
  `sizeofType` and `alignofType` nodes (those of a `sizeofExpr`'s `value`
  included) as of the AST's;
- every expression has `span`, `[first, last]`, after `loc`
  (indices below 2^32);
- the kinds `paren` (member `e`; a run of directly nested pairs is
  written as one `paren` per pair, and read back as one node), `sizeofExpr` (members `operand` and
  `value`), `vlaSizeofExpr` (members `operand`, `size` and `evaluate`)
  and `enumConst` (members `name` and `value`);
- the initialisers as written: `compoundLit`'s `init` is an initialiser
  object (`kind` `none`; `empty` with `key`; `expr` with `e` and `key`;
  `scalar` with `e`, `value` (an AST expression), `pointer` (omitted when
  absent: `kind` `int` with `value`, `addr` with `symbol` and `offset`,
  or `labelAddr` with `function` and `label`, as the data items) and
  `key`; `rangeValue` with `temp`, `e` and `key`; `string` with `e`,
  `units` and `key`; `list` with `loc`, `span` and `items`, not empty, each with `designators`
  (each `kind` `member` with `name` and `loc`, `index` with `e` and
  `value`, or `range` with `lo`, `hi`, `loValue` and `hiValue`, not
  below `loValue`), `path` (each step with `lo` and `hi`, not below
  `lo`), `init` and, only when true, `overridden` or `noop`, never both;
  `empty` also has `loc` and `span`, after `key`; `compound` has `type`,
  `loc`, `span` and `init`, a `list`, or `empty` for the empty braces of
  `(T){}`, C23 6.7.10, #533), and the statement
  `initObject` has `name`, `type` and `init` (and `steps`, with `steps`, for steps already made: `Init.steps`, a
  compound literal of an AST expression that typing reads back,
  `Expr.ofAst`, which lowering keeps in order);
- the kind `builtinCall`, with members `name`, `args`, `unevaluated` and
  `lowering`, an object of `kind` `arg`, `conv` (with `convKind`,
  `fromCast` and `fenvAccess`), `sequencedArg`, `sequencedConv` (with
  `convKind`, `fromCast` and `fenvAccess`), `valueFirstArg` and
  `valueFirstConv` (the same, with `temp`, the temporary's declaration,
  #538), `intConst` (with `value`), `floatConst`
  (with `bits`), `libCall` (with `fn`, a variable reference, `declared` and `called`)
  or `atomic` (with `value`, an atomic
  operation);
- an atomic operation (`AtomicLowering`) is an object of `kind`
  `native` (`e`), `libCall` (`fn`, `args`), `load` (`fn`, `ptr`, `size`,
  `order`, `tmp`), `store` (`fn`, `ptr`, `val`, `size`, `order`, `temp`,
  `value`), `exchange` (`fn`, `ptr`, `val`, `size`, `order`, `temp`,
  `tmp`), `compareExchange` (`fn`, `ptr`, `expected`, `desired`, `size`,
  `success`, `failure`, `temp`), `rmwLoop` (`load`, `cas`, `op`, `obj`,
  `val`, `fetchOld`, `order`, `size`, `byElements`, `orderTmp`, present
  exactly when the order is `runtime`, the optional `ptrTmp` and
  `valTmp`, `old`, `new`), `syncCas` (`obj`,
  `old`, `new`, `writeBack`, `temp`, and optionally `lib`, with `size`,
  `fn` and `temp`), `syncValLoop` (`load`, `cas`, `ptr`, `desired`,
  `size`, the optional `desiredTmp`, `tmp`, `eq`), `unseq` (`ops`, each
  with `e` and an optional `tmp`, and `inner`) or `withPre` (`pre`,
  `inner`); a function (`fn`, `load`, `cas`) is an object with `fn` (a
  variable reference), `declared` and `called` (the type its declaration
  has, and its prototype in the libatomic ABI, which the call has), and
  `generated` (a boolean: whether the calls of it that lowering makes
  have the AST's `generated` flag, as those of `Ast.generatedHelpers` do,
  *Calls the lowering generates*), and an order is an
  object of `kind` `const` (with `order`) or `runtime` (with `e`);
- the kind `offsetof`, with members `operand` (the type), `designators`
  (each `kind` `member` with `name` and `path`, of `composite` and
  `index`, or `kind` `index` with `value`), `indices` and `value`, and
  the kind `typesCompatible`, with members `a`, `b`, `aBounds` and
  `bBounds` (each an array of `bound` and `size`) and `value`, the kind
  `alignofExpr`, with members `operand` and `value`, and the kind
  `unevaluatedBounds`, with members `bounds` (an array of `bound` and
  `size`, as `typesCompatible`'s) and `e`;
- the kind `folded`, with members `written` and `value`, the kind
  `foldedArgs`, with members `args` (not empty) and `e`, the kinds
  `extension`, `plus` and `staticCompoundLit`, with the member `e`, the
  kind `calleeWrappers`, with members `wrappers` (not empty, each with
  `kind`, `paren`, `addrOf` or `deref`, and `span`) and `e`, and the kind
  `realImag`, with members `imag` and `e`;
- the kind `atomicCompound`, with members `op`, `lhs`, `rhs` (`null` for
  `++` and `--`) and `value`, an atomic operation, and the kind
  `atomicOp`, with the member `value`, an atomic operation. The
  operation in `value` holds the operands as written again (typing
  shares them, the same values in memory), and names them instead of
  writing them out again (#660): an expression in it that is `lhs` or
  `rhs` (by address first and then exactly, as the typed passes' `Reuse`
  finds them) is the object `{"kind":"compoundOperand","operand":"lhs"}`
  (or `"rhs"`), which has no other member (no `type`, `cat`, `loc` or
  `span`: those are the operand's), and the decoder gives it the operand
  it names, the same value in memory, as typing shares it. Only the
  expressions of `value` reached through expressions and the atomic
  operations around them are named so (not those in a statement or an
  initialiser, such as a statement expression's body or a compound
  literal's initialiser, which are written in full); in a nested
  `atomicCompound` of `value`, its own `lhs` and `rhs` may name the outer
  operands, and its `value` names its own only. The decoder refuses a
  `compoundOperand` anywhere else, and `rhs` in the `value` of `++` and
  `--`, and so does the schema, whose expressions, atomic operations and
  statement expression values of a lowering are the definitions `exprL`,
  `atomicL` and `stmtExprValueL` (without `rhs`: they may name `lhs`) and
  `exprLR`, `atomicLR` and `stmtExprValueLR` (with it), copies of `expr`,
  `atomic` and `stmtExprValue` with the `compoundOperand`. Written in full, the operands doubled the document at each
  nested assignment (`a += (a += (... 1))`: 227 MB at 18 levels);
- the kind `generic`, with members `control`, `associations` (each with
  `type`, a type reference or `null` for `default`, and `e`, in order) and
  `selected` (the index of the selected association);
- the variably modified declarators as written: the kind `vmTypeName`
  (members `bounds`, an array of statements, and `e`), and the statement
  `vlaObject` (members `name`, `type`, `elemSize`, `align` and `loc`);
- the kinds `stmtExprValue` and `vaListCopy`, each with members `e` and
  `temp`, a declaration, and `stmtExprValue` with `after`, an array of
  statements; a `stmtExprValue` is only the `value` of a `stmtExpr` (the
  schema's `stmtExprValue`; the decoder rejects it elsewhere);
- a declaration (`LocalDecl`) is an object with `var` (the object, in the
  AST's encoding of a local), `index` and, only when false, `inBlock`,
  and only when true, `vmScope`:
  the optional `decl` of `compoundLit` (after `init`) and of the
  statement `vlaBound` (after `size`), the `temp` of `rangeValue`, of
  `stmtExprValue` and of `vaListCopy`, and
  the temporaries of an atomic operation (`tmp`, `temp`, `orderTmp`,
  `ptrTmp`, `valTmp`, `old`, `new`,
  `desiredTmp`, and an unsequenced operand's `tmp`); the statement
  `declare` has the member `decl`, and the statement `seq` the member
  `body`. The statement `block` and the kind `stmtExpr` have `scope`
  (before `body`) instead of `locals`, and a function body no `locals`; it has `start`, a
  position, and `ret`, a type, after `body`, then `addressTaken`, an array of names, when not empty;
- the statement `typeofOperand` (members `operand` and `value`);
- the statement `typedef` (members `name` and `type`);
- `globalInits` and `sharedGlobalInits`, before `earlyAtomics`, when some
  object has a typed static initialiser: an array aligned with `globals`
  (`sharedGlobals`) of `null` or the object's initialiser
  (`StaticObjInit`: `init`, and `freeFloat` and `flexCount`, as in the
  AST's `init`, each omitted when absent), whose `init` is the
  initialiser as written, an initialiser object as `compoundLit`'s; a
  `scalar` whose `value` is not an `intConst`, `floatConst` or
  `complexConst` has a `pointer`, or the decoder refuses it; the tree's
  objects have no initialiser of their
  own: each object's `init` is `null` (written, not omitted), and the
  decoder refuses any other;
- `target` is the target's name (`Target.byName?`), as in the AST's; so
  `encodeChecked` refuses a tree whose target is not a built-in one, or
  differs from the built-in target of its name in some fact
  (`Target.sameFacts`, as `Env.toJson` refuses such an environment);
- `earlyAtomics: true` when it is set, absent otherwise;
- `typeofOperands`, an array of expressions, in a function body after
  `body` and in the program after the typed static initialisers, when
  not empty;
- `constExprs`, after `typeofOperands`, when not empty: an array of
  objects, each with `kind`, its site's (`enumerator`, with `enum` and
  `name`; `bitWidth`, with `member`, `null` for an unnamed bit-field;
  `arrayBound`, `alignas`, `alignasType`, `aligned`, `staticAssert`, `caseLabel`,
  `caseLow` or `caseHigh`), then `e`, the expression, and `value`, an
  integer; the decoder refuses an `enum` that names no enumeration;
- `writtenParts`, after `constExprs`, when not empty: an array of
  objects, each with `kind` `prototypeBound` (with `bound`, `size`,
  `scope`, a span, and `count`), `prototypeParams` (with `span`, `params`,
  each with `name` and `type`, and `outer`, `null` or with `scope`, a
  span, and `count`), `attrExpr` (with `attribute`,
  `index`, `e` and `value`, an integer or `null`) or `attrName` (with
  `attribute`, `index`, `name`, `wrappers`, each with `kind`, `paren`,
  `addrOf` or `deref`, and `span`, `loc` and `span`), `star` (with `loc`
  and `span`), `vlaDeclarator` (with `bound`, a string or `null`, `loc`
  and `span`), `typeofType` (with `unqual`, `type`, `loc` and `span`),
  `text` (with `owner`, `index`, `value`, `loc` and `span`), `boundSize`
  (with `bound` and `size`), `boundAssign` (with `bound`, `written`,
  each with `kind`, `paren`, `assign` or `var`, and `span`, `loc` and
  `span`), `typeName` (with `type`, `loc` and `span`), `parens`
  (with `spans`, not empty), `atomicBase`, `modeBase`, `voidParam` or
  `declaredType` (each with `type`, `loc` and `span`), or `param` (with
  `name`, a string or `null`, `type`, `adjusted`, `static`, `loc` and
  `span`);
- `sourceOnly`, after them, when the source-only storage is not
  empty: an object of `composites`, `enums`, `strings`, `globals`,
  `globalInits` (aligned with `globals`), `functions` and `locals`, in the
  AST's encodings; a type entry may name a composite or enumeration from
  2^32 on, the source-only one of that index less 2^32;
- `replacedFunctions`, when not empty: the definitions with
  `gnu_inline` that a later definition of the same function replaced
  (GCC uses one only for inlining), as they were then, with their
  bodies as written, in source order, in the encoding of `functions`;
  they are not part of the program, and lowering never reads them
  (#514);
- `sections`, last, when not empty: the order of the positions, as the
  AST's (*Source positions*; lowering copies it).

`TypedSource.JsonCodec.encodeString`, `encodeChecked`, `decodeString`
and `roundTrip` (`TypedSource/Json.lean`) are the codec;
`--emit=typed-json-roundtrip` checks that decoding the encoding and
encoding again gives the same text (`internal.typed-json-roundtrip`
otherwise; a `Target` has no `BEq`, so the comparison is of the
encodings). Typing with `--emit=typed-json` runs neither lowering nor
the checker. For a built-in target (`Target.byName?`, those
`--target=` names), every tree typing makes round-trips, and its
encoding validates against the schema (#533); the encoder refuses a
target of the caller's that is not one in every fact (`encodeChecked`:
`cannot encode the target`), though typing types the program. `scripts/typed-roundtrip.sh`
checks both on every configuration of the staged oracle's corpus, on both
targets, and with `--realcode` on the real code, and
`tests/json/typed_kinds.py` (in `tests/json/run.sh`) on small generated
inputs that make every kind the encoder writes: those of
`TypedSource/Json.lean`, and those of the AST's encoding functions it
shares (`Ast/Json.lean`: a builtin's, a type's, an arithmetic kind's, an
`asm` place's, ...), each found from the calls of the typed encoder, but
for the AST's own expressions, in the AST value of a scalar initialiser,
whose kinds the AST's tests check. The kinds typing does not make (those
only what it reads back from the AST has: `Init.steps`, with its steps
and their paths' steps, and `vlaAlloc`; and a call of an embedder's
builtin, which the command line cannot declare) are in a document crafted
with them, which validates, and unit tests round-trip them.

### The coverage check

`lean-cfront --emit=typed-coverage` (`TypedSource.Coverage.check`, a
testing aid, #514) checks that the tree keeps every construct of the
syntax tree as written, with its span: each expression of the syntax tree
(in declarations, initialisers, statements, type names, attribute
arguments the tree keeps) must have a node of the tree with exactly its
span and of a kind it may be typed to (an identifier a `var`, an
`enumConst`, a `folded` constexpr read; a parenthesis a `paren`; a cast
a `conv` from a cast, not an implicit conversion; and so on), so that a
node's span does not cover the constructs inside it. Each braced
initialiser must have an `Init` list with its span, each `[*]` a `star`,
each `typeof (type-name)` a `typeofType`, each `_Static_assert` message,
string argument a `text`, and the assembler name of a declarator (#524)
a `text` of owner `asm` and index 0, a `_Static_assert` message one of
owner `_Static_assert` and index 1. Each construct PLAN.md's *Staged
elaboration* names must have a node or part of its own with exactly its
span, not only what is inside it (#530): a designated initialiser's item
its `span` and its designator list its `designatorList` (in the list
compared); a compound assignment one of its own nodes (`compoundAssign`,
`ptrCompoundAssign`, `intPtrAddAssign`, `vmPtrCompoundAssign`,
`atomicCompound`) with its operator (`+=` is not `-=`, nor `=`); the
operand of `sizeof` and `__alignof__` the node's operand, and that of
`typeof` an operand the tree keeps as one (`typeofOperands`, a
`typeofOperand` statement, or a bound without a name); the type name of
`sizeof`, `_Alignof` and `typeof` (`typeof_unqual`, `__typeof__`) its
`typeName` at its span, `sizeof (type-name)` a `sizeofType` or
`vlaSizeof` node and `_Alignof` an `alignofType` (not only a wrapper
holding one); each array declarator a `vlaDeclarator` at its span, but
one whose size is an array bound's `ConstExpr` (an array of fixed length,
which has none), and `[*]` one too; a call of an atomic builtin
(`__atomic_*`, `__c11_atomic_*`, `__sync_*`, and so `<stdatomic.h>`'s
generic functions, which are macros of them) the `builtinCall` of that
name, unless a declaration of the name hides the builtin and the call is
one of the variable it declares (a `var` at the callee's span); a
statement expression a `stmtExpr`; and parentheses a `paren` (expressions)
or a `parens` (declarators, in type names too). The operand of `sizeof`
and `__alignof__` must be that of the node with the whole expression's
span (two swapped are not kept); the type name of `sizeof`, `_Alignof`
and `typeof` is checked against the type of its own `typeName` part; an
identifier with an `enumConst` node must be that constant's name; and an
array declarator's length in the tree must be of the kind written (a
variable or unspecified one for a variable length array declarator, or an
incomplete one as a pointer's target, as in a cast in a static
initialiser, whose bounds are not evaluated; an unspecified one for
`[*]`; a fixed one otherwise). Each typedef name must be the written name
of the tree's type at its place (#521): the type a declaration's
specifiers give is found by following its declarator through the type it
declares (a pointer's pointee, an array's element, a function's result
and each of its parameters, the base of an atomic type, `T * _Atomic`;
for a parameter, after the adjustment of an array or a function to a
pointer), so that `_Atomic (T (*)(T))` needs both `T`s, and a tree of
`void f (U, T)` does not pass for `void f (T, U)`. The type is, for a type
name inside an expression, one the node with the expression's span holds
(for `__builtin_types_compatible_p` and the associations of `_Generic`,
the node's type of that operand); for a declaration, the type of the
entity the tree has at the position of that declarator's identifier, or
the name its declaration was written with there
(`DeclLoc.spelling`: its declared type's, its result's, each of its
parameters'); for a member declaration, the type of the member of the
declarator's name among those it declares (found by `Member.declRange`);
for a typedef declaration, its `typeName`; for a K&R parameter's
declaration, the parameter's type (at its identifier in the list); for
an enumeration's underlying type, `typeof (type-name)` and
`_Alignas (type-name)`, their `typeName`, `typeofType` and the type of
their `alignofType` node; for a parameter of a prototype, the type of that
parameter in the enclosing declarator's type, or the parameter's own type
if it is an entity (a definition's parameter). One under `_Atomic` (in
`_Atomic (T)`, or in declaration specifiers with the `_Atomic` qualifier,
wherever they are written) must be the written name of the `atomicBase`
with the span of the specifier or of the (last) qualifier, which each of
those must have (#518); one of a declarator whose `mode` attributes
replace its type (in the specifiers, the declarator, before or after it)
may instead be a written name of the `modeBase` at the last of those
attributes, and one of a sole `void` parameter must be one of its
`voidParam` (#518). The walk stops at a place where the tree's type has a
typedef name (its `written` name, or the name the declaration was written
with there): a declarator there cannot be the one that gave the type, so
`sizeof (T *)` does not pass for a tree's `sizeof (P const)` with
`typedef T *P;`, whose `T` was written in `P`'s declaration (for an
entity declared more than once, whose type is composed from its
declarations, only the name its declaration was written with there, as
its `spelling` records it, stops it and is matched, at the top, the
result and each parameter: `void f (T); void f (T);` does not pass for a
tree of `void f (T); void f (int);`); below the top of such a type,
the spelling records no name, and a typedef name must be one of the
declaration's own type, its `declaredType` at its identifier's span, or a
parameter's `param` (#524). A declarator with no
entity at its position is
checked against all the tree's typedef names, and counted as left out.
The declarators themselves are checked too (#524): the identifier a
declarator declares must be that of an entity the tree has declared at
its position (an object, a function, a parameter, a typedef's `typeName`,
by its name; a member of the declaration, by its name; a K&R parameter,
by its name in the list and at its position there; in an argument of
`assume`, whose declarations the entities do not get, its `declaredType`
at the identifier's span); each pointer, array and function declarator
must be one in the tree's type at its place, the type of the entity, or
one the node of a type name holds (the index has those of every node a
type name types to, with typedef names or not, and a type name without
them is not kept): a pointer, inside a type (not the whole type, whose
qualifiers a cast's result and a parameter in the function type drop),
with exactly the qualifiers after its `*`; a function, with a prototype,
with as many parameters as its list (none for a sole `void` one) and
variadic if the list is; and the qualifiers of the specifiers must be
those of the type they give, inside the type the declarator declares
(`const int *p` is not `int *const p`; a typedef name may add more). The
parentheses of a declarator must be a `parens` with their span; and every
parameter declaration but a sole `void` one must have a `param` with its
span, of its identifier, of a type of the derivation its declarator ends
in (a pointer, an array, with `static` as written, or a function), whose
type is also a type at the parameter's place, with an `adjusted` type of
the adjustment's kind (a pointer for an array, an atomic one with
`_Atomic` in the brackets, a pointer to a function for a function, of the
same kind otherwise), and with the qualifiers the function type drops
(the specifiers', or those of the pointer or in the brackets of the array
declarator nearest the identifier) after the adjustment.
The initialisers and statements are checked too (#527): each braced list
(empty braces too) must have one list of the tree with its span with as
many items (of several, the one that keeps the most is compared), each
item with its designators, no more, each with its span, its kind
(`.name` with the member's name, `[e]`, `[lo ... hi]`) and the spans of
its expressions, and with its initialiser at its span (an expression's,
or, for a compound literal or a string the tree keeps as a list or a
string, that inside the parentheses around it; a list's braces; the
split read of a literal, `{ .s = ((struct W){ ... }).i, .s.a = 3 }`, has
the read's); so must the designators of `__builtin_offsetof`, in its
node. Statements have no spans in the tree, so each is found by the span
of its expression: an `if` by its condition's, with an `else` if one is
written (`else ;` too: the tree's `ite` has `none` for an omitted `else`,
and a null statement for `else ;`), a `while`, `do` and `switch` by their
controlling expression's, a `for` by its condition's or else its step's
(with the kind of its first clause, whether it has a condition, and its
step's span), a `return` with an expression, an expression statement (a
`for` statement's first clause too, the last of a statement expression,
its value, and an assignment to a `__vla_bound` object of the `--emit=c`
output, which must be the `vlaBound` statement of that bound) and a
computed `goto` by their expression's, each of which must be a statement
of that kind (`Stmt.ite`, `while`, `doWhile`, `switch`, `for`, `ret`,
`expr` or `vlaBound`, `computedGoto`) with that expression, whose
branches and body are null statements if and only if those written are;
`return e;` of a `void` expression in a function returning `void` is kept
as a `ret`, which lowering makes `e; return;`. An `asm` statement must be
one of the tree at its position, with as many outputs and inputs, and
basic if it is; a `#pragma` statement one with its position and text. A
sole `void` parameter, `(void)` or `(V)`, must have its `voidParam` of
type `void`, and C23's `()` none, which tells them apart. The statements
without an expression (a label, `case` and `default`, a compound or null
statement, `goto`, `break`, `continue`, `return;`, a `for` with neither a
condition nor a step) are counted as left out: their kinds are implied by
the tree's statements, which have no spans to find them by.
The callee of a builtin call must be the builtin's node (its parentheses
`calleeWrappers`); an attribute's arguments are checked where typing
keeps them (a standard `deprecated` or `nodiscard` message, a GNU
attribute among those the tree keeps), with their parentheses
(`parens`). It prints each construct not kept
(`FILE:LINE:COL: not kept: KIND (CONTEXT): SOURCE [tokens A-B; the tree
has KINDS]`), then what it leaves out, by kind (the callee name of a
builtin call, which the call's node implies; the arguments of `format`,
`nonnull` and other attributes that are not expressions of the program,
and of attributes where typing ignores them;
the arguments of statement attributes other than `assume` and GNU
`fallthrough`, which typing does not type (theirs are checked, #520,
#544); the arguments of a
standard attribute kept as tokens; the typedef names of declarators with
no entity at their position; a declaration that declares nothing, `T;`,
is checked against its `typeName`, #530),
then a count, and exits 1 when some construct is not kept. Its time is
linear in the size of the program (#521: its tables were keyed by
`Span.packed`, whose hash put every one-token span in one bucket).
`tests/json/run.sh` runs it on each corpus file it types;
`scripts/typed-coverage.sh` runs it with each file's own flags over the
whole corpus (`tests/staged/run.sh`) or the real code (`--realcode`),
and fails when the check fails to run on a program the frontend accepts.
