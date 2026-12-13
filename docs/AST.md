# The elaborated AST

This document describes the elaborated AST that `lean-cfront` produces, for
backend authors. It grows with each milestone. The Lean definitions are in
`CFrontend/Ast/`. This version covers types, the composite and enum
tables, and declarations (milestone 3). Expressions, statements,
initialisers, sequencing and the JSON encoding are added in milestones 4, 5
and 7.

## Programs

A `Program` (`Ast/Program.lean`) has:

- `target`: the name of the `Target` it was elaborated for, for example
  `x86_64-linux`;
- `composites`: the composite table (structures and unions);
- `enums`: the enum table;
- `globals`: every object with static storage duration and linkage;
- `functions`: every function declared or defined;
- `strings`: the anonymous read-only arrays that hold string literals;
- `typedefs`: the file-scope typedef names with their types, sorted by
  name.

Entry 0 of the composite table is the structure behind
`__builtin_va_list`. On x86-64 this is `struct __va_list_tag { unsigned
gp_offset; unsigned fp_offset; void *overflow_arg_area; void
*reg_save_area; }` (24 bytes, alignment 8). The type `__builtin_va_list` is
`struct __va_list_tag [1]`. User code cannot name this tag.

## Types

`QualType` is an unqualified type (`CType`), plus qualifiers (`const`,
`volatile`, `restrict`), plus the typedef name the type was written with.
The typedef name is used only in diagnostics: two types are the same type
(`QualType.same`) exactly when they agree apart from it. Typedefs are always
fully expanded.

`CType` is one of:

| constructor | meaning |
|---|---|
| `void` | `void` |
| `int k` | a standard integer type of kind `k` |
| `enum id` | the enumerated type at entry `id` of the enum table |
| `float k` | `float`, `double` or `long double` |
| `pointer q` | pointer to `q` |
| `array q len` | array of `q`: `fixed n`, or `incomplete` (`T[]`) |
| `function f` | a function type |
| `composite id` | the structure or union at entry `id` of the composite table |
| `nullptr` | C23 `nullptr_t` |

The integer kinds are `bool`, `char`, `schar`, `uchar`, `short`, `ushort`,
`int`, `uint`, `long`, `ulong`, `llong` and `ullong`, plus GCC's `int128`
(`__int128`, `signed __int128`, `__int128_t`) and `uint128`
(`unsigned __int128`, `__uint128_t`), whose integer conversion rank is
above `long long`. A kind's size,
alignment and signedness come from the target, never from the kind itself.
Kinds with the same representation are still different types: on x86-64,
`long` and `long long` are both 64-bit signed but distinct. `char` is
distinct from both `signed char` and `unsigned char`.

Qualifiers on an array type are kept on its element type (C11 6.7.3p9).

A function type (`FunType`) records:

- the return type, unqualified;
- the parameter types after adjustment (arrays and functions become
  pointers, and top-level qualifiers are removed; C11 6.7.6.3p7, p8, p15);
- whether the function is variadic;
- whether it is prototyped. An unprototyped type (`int f()` before C23)
  has no parameter list. In C23, `()` means `(void)`.

Sizes and alignments (x86-64): `_Bool` and the character types are 1 byte;
`short` is 2; `int` is 4; `long`, `long long` and pointers are 8; the
128-bit kinds are 16, aligned to 16; `float` is
4; `double` is 8; `long double` is 16 (x87 extended precision, aligned to
16). Values of type `long double` are rejected, but declarations and
`sizeof` of `long double` are accepted.

## The composite table

Each entry (`Composite`) has:

- `tag`: the tag, or none for an anonymous structure or union;
- `isUnion`;
- `members`, in declaration order;
- `size` and `align` in bytes;
- `complete`: false for a declared but not yet defined tag;
- `hasFlexibleArray`;
- `packed`: whether `__attribute__((packed))` applies to the type.

Each `Member` has a name (none for unnamed bit-fields and anonymous
members), a type, a byte offset and an alignment (`align`): the alignment
it was placed at, which is what GNU `__alignof__` gives for it. A bit-field
also has a `BitFieldLayout`:

- `unitOffset` and `unitSize`: the storage unit, in bytes. This is the
  naturally aligned unit of the declared type that contains the field, when
  that unit lies inside the composite and shares no byte with another
  memory location of a structure (C11 3.14: an ordinary member, or a
  bit-field outside the field's run of adjacent nonzero-width bit-fields;
  a member of size 0 has no bytes, except the last one, such as a flexible
  array member, which counts as reaching the end of the structure).
  Otherwise it is the smallest run of bytes that covers the field. All the
  units of a composite are computed in one linear pass
  (`Layout.bitFieldUnits`), and `Layout/Theorems.lean` proves these
  properties for exactly the units it computes. A volatile access reads and writes exactly this unit,
  so it never touches another member, as GCC does. In a union every member
  shares the storage, so only the first two conditions apply.
- `bitPos`: the position of the field's least significant bit within the
  unit, counting from the least significant bit of the unit read as a
  little-endian integer;
- `width` and `signed` (the signedness of the declared type).

The member offset of a bit-field is the offset of the byte that holds its
first bit. Members of anonymous structures and unions are reached through
the anonymous member (whose name is none); the elaborator resolves such
accesses to a chain of member accesses.

### Layout rules

The backend takes every layout from the table and never recomputes one.
The table is produced by `CFrontend.Layout.layout`, which implements the
System V AMD64 ABI §3.1.2 rules as GCC applies them (the target's
`compositeLayout` rule, `sysv`). The properties PLAN.md lists are proved in
`CFrontend/Layout/Proofs.lean` and restated in
`CFrontend/Layout/Theorems.lean`.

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
  - any `aligned` attribute on the type.

  Unnamed and zero-width bit-fields don't contribute.
- The size is the smallest multiple of the alignment that covers every
  member. In a union every member starts at offset 0.

GNU extensions accepted in GNU dialects, in system headers, and inside
`__extension__` (the declaration, or the expression, that follows it) in
every dialect:

- zero-length arrays;
- empty structures and unions, of size 0;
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
- `complete`.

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
  warning, and in C23 it is accepted.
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
before the definition of `enum E`, as in GCC).

## Declarations

### Objects

Each `GlobalVar` records:

- the C name and the symbol name. The symbol is the `__asm__` label if one
  was given, on this declaration or an earlier one. A label on a later
  declaration renames an earlier unlabelled one, as in GCC;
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
- whether it is thread-local, and its TLS model (thread-local objects are
  supported from milestone 9);
- its alignment in bytes: the largest of the type's alignment (of the
  final type, so a tentative definition of a structure completed later has
  that structure's alignment), any `_Alignas` and any `aligned` attribute,
  and, for an object of array type of at least 16 bytes, 16 (System V
  AMD64 ABI §3.1.2, `Target.arrayObjectAlign`; the array type's own
  alignment, which `_Alignof` gives and array members use, is unchanged);
- its `section`, `alias`, `weak`, `visibility` and `used` attributes. A
  `section` or assembler name that conflicts with one an earlier
  declaration gave is ignored with a warning (`attr.section-conflict`,
  `decl.asm-label-conflict`): the first is kept, as GCC keeps it. An alias
  chain must end at a symbol defined here other than as an alias
  (`decl.alias-undefined`, `decl.alias-cycle`).

### Functions

Each `FunctionDecl` records the name, the symbol, the composite type, the
linkage, `inline`, `_Noreturn`, `always_inline` and `noinline` (passed on as
hints), the symbol attributes, and the alignment from an `aligned`
attribute (`align`, none without one; `_Alignas` cannot apply to a
function). It also records what this translation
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

## Attributes

These attributes are honoured:

- `aligned`, `packed` (on structures, unions, their members and enums),
  `noreturn`, `section`,
  `weak`, `alias`, `visibility`, `used`, `unused`, `always_inline`,
  `noinline`, `gnu_inline` and `tls_model`;
- `mode`, for the integer modes only. `QI`/`byte`, `HI`, `SI`, `DI`, `TI`,
  `word` and `pointer` select the integer type of that size with the
  declared type's signedness: `signed char`, `short`, `int`, `long` or
  `__int128`, or their unsigned versions. glibc uses `mode(__word__)` in `<sys/types.h>`.
  Every other mode is rejected (with `unsupported.attribute`), including
  the floating, complex and vector modes: this is the policy, and those
  modes would need types PLAN.md does not support.

Attributes that change the ABI, the type system or the program's behaviour
are rejected with `unsupported.attribute`. This includes `vector_size`,
`transparent_union`, `ms_abi`, `regparm`, `cleanup`, `constructor`,
`hardbool` and `strub` (`rejectedAttrs` in `Elab/Types.lean` has the full
list). So is `aligned` on a typedef (see STATUS.md). Any other
attribute is ignored with a warning (`attr.ignored`). C23 standard
attributes are accepted without one. Warnings from system headers are not
reported.

## `--emit=layout`

A line-oriented dump of the tables, which the cross-checks read
(`tests/layout/crosscheck.py`). It has one line per fact:

```
composite DESIG size N align N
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
  `__typeof__((0,(*(T*)0)))`.
- Only complete enums declared at file scope get `enum` and `enumerator`
  lines.
- The `scoped` lines list the complete composites, enums and enumerators
  declared outside file scope (in a parameter list), which a file-scope
  program cannot name; the inventory check uses them.
- `size` is the size of the member's type, or `flexible` for a flexible
  array member.
- `unit` is the storage unit of a bit-field, in bytes from the start of the
  object. `inunion` is 1 when some composite on the path is a union.
- A `PATH` reaches members through anonymous members and through named
  members of untagged structure or union type (`a.b`). It is a valid
  `offsetof` designator.
- For a bit-field, `bit` is the position of its first bit from the start of
  the object, counting bit `k` as bit `k mod 8` of byte `k / 8`.
