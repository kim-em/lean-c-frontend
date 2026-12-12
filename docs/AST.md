# The elaborated AST

This document describes the elaborated AST that `lean-cfront` produces, for
backend authors. It grows with each milestone. The Lean definitions are in
`LeanCFrontend/Ast/`. This version covers types, the composite and enum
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
- `strings`: the anonymous read-only arrays that hold string literals.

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
`int`, `uint`, `long`, `ulong`, `llong` and `ullong`. A kind's size,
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
`short` is 2; `int` is 4; `long`, `long long` and pointers are 8; `float` is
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
- `packed`: whether `__attribute__((packed))` applies.

Each `Member` has a name (none for unnamed bit-fields and anonymous
members), a type and a byte offset. A bit-field also has a
`BitFieldLayout`:

- `unitOffset` and `unitSize`: the storage unit, in bytes. This is the
  naturally aligned unit of the declared type that contains the field, when
  that unit lies inside the composite. Otherwise, in packed structures, it
  is the smallest run of bytes that covers the field. A volatile access
  reads and writes exactly this unit.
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
The table is produced by `LeanCFrontend.Layout.layout`, which implements the
System V AMD64 ABI §3.1.2 rules as GCC applies them. The properties PLAN.md
lists are proved in `LeanCFrontend/Layout/Proofs.lean`.

- An ordinary member starts at the next multiple of its alignment. That
  alignment is the larger of its type's alignment and any explicit
  alignment (`aligned`, `_Alignas`). In a packed structure it is the
  explicit alignment alone, so 1 when there is none.
- A bit-field of nonzero width starts at the next free bit, unless it would
  cross a boundary of a unit of its declared type (units are aligned to the
  type's alignment). In that case it starts at that boundary. In a packed
  structure it always starts at the next free bit. An explicit alignment
  greater than 1 on a bit-field first rounds its start up to that
  alignment.
- A zero-width bit-field moves the position to the next boundary of its
  declared type's alignment, and occupies nothing.
- A flexible array member is placed like an ordinary member of size 0, and
  must be last.
- The alignment of a composite is the largest of:
  - the alignments of its ordinary members;
  - the type alignments of its named nonzero-width bit-fields (only their
    explicit alignments, in a packed structure);
  - any `aligned` attribute on the type.

  Unnamed and zero-width bit-fields don't contribute.
- The size is the smallest multiple of the alignment that covers every
  member. In a union every member starts at offset 0.

GNU extensions accepted in GNU dialects:

- zero-length arrays;
- empty structures and unions, of size 0;
- a structure with a flexible array member as a member of another
  structure.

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
  previous constant's type, widened if needed.
- In C11 and C17, a value outside `int` is a constraint violation
  (`enum.value-out-of-range`). In GNU dialects it is accepted with a
  warning, and in C23 it is accepted.
- After the definition, if every value fits `int`, the constants have type
  `int`. The compatible type is then `unsigned int` if no value is
  negative, and `int` otherwise.
- If some value does not fit `int`, every constant has the enumerated type.
  The compatible type is then the smallest unsigned type of
  `unsigned int`, `unsigned long` and `unsigned long long` that holds every
  value, when no value is negative. Otherwise it is the smallest signed type
  of `int`, `long` and `long long`. (So `enum { A = 1, B = 0x100000000 }`
  is compatible with `unsigned long`.)

**C23 with a fixed underlying type** (`enum E : T`).

- The compatible type is `T` without its qualifiers.
- The type is complete from the `:` on.
- The constants have the enumerated type, both during and after the
  definition.
- Every value must be representable in `T`.

In GNU dialects, a reference to an `enum` tag that has not been defined
declares an incomplete enumerated type, as GCC does. In ISO dialects it is
an error.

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
- its alignment in bytes: the largest of the type's alignment, any
  `_Alignas` and any `aligned` attribute;
- its `section`, `alias`, `weak`, `visibility` and `used` attributes.

### Functions

Each `FunctionDecl` records the name, the symbol, the composite type, the
linkage, `inline`, `_Noreturn`, `always_inline` and `noinline` (passed on as
hints), and the symbol attributes. It also records what this translation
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
this.

## Attributes

These attributes are honoured:

- `aligned`, `packed` (on structures and unions), `noreturn`, `section`,
  `weak`, `alias`, `visibility`, `used`, `unused`, `always_inline`,
  `noinline`, `gnu_inline` and `tls_model`;
- `mode`, for the integer modes only. `QI`/`byte`, `HI`, `SI`, `DI`, `word`
  and `pointer` select the integer type of that size with the declared
  type's signedness: `signed char`, `short`, `int` or `long`, or their
  unsigned versions. glibc uses `mode(__word__)` in `<sys/types.h>`.
  Every other mode is rejected.

Attributes that change the ABI, the type system or the program's behaviour
are rejected with `unsupported.attribute`. This includes `vector_size`,
`transparent_union`, `ms_abi`, `regparm`, `cleanup` and `constructor`
(`rejectedAttrs` in `Elab/Types.lean` has the full list). So are `packed` on
a single member, `packed` on an enum, and `aligned` on a typedef. Any other
attribute is ignored with a warning (`attr.ignored`). C23 standard
attributes are accepted without one. Warnings from system headers are not
reported.

## `--emit=layout`

A line-oriented dump of the tables, which the cross-checks read
(`tests/layout/crosscheck.py`). It has one line per fact:

```
composite <struct|union> TAG size N align N
member <struct|union> TAG PATH offset N
bitfield <struct|union> TAG PATH bit N width N signed 0|1
enum TAG size N compatible TYPE
enumerator NAME value N type TYPE
```

- Only tagged, complete composites and enums are listed.
- A `PATH` reaches members through anonymous members and through named
  members of untagged structure or union type (`a.b`). It is a valid
  `offsetof` designator.
- For a bit-field, `bit` is the position of its first bit from the start of
  the object, counting bit `k` as bit `k mod 8` of byte `k / 8`.
