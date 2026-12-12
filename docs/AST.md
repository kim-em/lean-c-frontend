# The elaborated AST

This document describes the elaborated AST that `lean-cfront` produces, for
backend authors. It grows with each milestone. The Lean definitions are in
`LeanCFrontend/Ast/`. This version covers types, the composite and enum
tables, declarations (milestone 3), expressions and their sequencing
(milestone 4), and statements, function bodies and initialisers
(milestone 5). The JSON encoding is added in milestone 7.

## Programs

A `Program` (`Ast/Program.lean`) has:

- `target`: the name of the `Target` it was elaborated for, for example
  `x86_64-linux`;
- `composites`: the composite table (structures and unions);
- `enums`: the enum table;
- `globals`: every object with static storage duration: those with
  linkage, block-scope `static` objects (lifted, with a fresh symbol
  `name.N`, and linkage `none`), and file-scope compound literals (symbol
  `__clit.N`, linkage `none`). Fresh symbols contain a `.`, so they never
  collide with a C identifier;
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
| `atomic base size align` | the atomic version of `base` (C11 6.2.5p27), with its own size and alignment |

The integer kinds are `bool`, `char`, `schar`, `uchar`, `short`, `ushort`,
`int`, `uint`, `long`, `ulong`, `llong` and `ullong`. A kind's size,
alignment and signedness come from the target, never from the kind itself.
Kinds with the same representation are still different types: on x86-64,
`long` and `long long` are both 64-bit signed but distinct. `char` is
distinct from both `signed char` and `unsigned char`.

Qualifiers on an array type are kept on its element type (C11 6.7.3p9).

**Atomic types.** `_Atomic` is not a qualifier in this AST: both
`_Atomic(T)` and the `_Atomic` qualifier give `atomic base size align`,
where `base` is the unqualified non-atomic type, and the other qualifiers
stay outside (`const _Atomic int` is `atomic (int int) 4 4` with `const`).
`base` is a complete object type, not an array, function, `void` or atomic
type (6.7.2.4p3, 6.7.3p3); `_Atomic` of an incomplete structure is
rejected (`unsupported.atomic-incomplete`). The size is that of `base`;
the alignment is the target's (`Target.atomicAlign`): on x86-64, as in GCC,
an atomic type of size 1, 2, 4, 8 or 16 is aligned to its size (so
`_Atomic struct { char c[8]; }` has alignment 8), and any other keeps the
alignment of `base`. An object of atomic type is *lock-free* when its size
is one of the target's lock-free sizes (1, 2, 4 and 8 on x86-64) and its
alignment is at least its size (`Target.isLockFreeObj`). `CType.nonAtomic`
gives `base`, and `QualType.valueType` the type of an atomic object's value:
`base`, unqualified. Atomic types are compatible only with atomic types of
compatible bases (6.2.7). A function type keeps an atomic parameter or
return type (as GCC does: `void f(_Atomic int)` and `void f(int)`
conflict), but the value of a call has the non-atomic type. GCC lays out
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
- whether it is thread-local (`_Thread_local`, `thread_local`, `__thread`;
  only at file scope, or at block scope with `static` or `extern`, C11
  6.7.1p3), and its TLS model when `tls_model` gave one (`none` means the
  default for the object; `tls_model` on an object that is not thread-local
  is ignored with a warning). All declarations of an object agree on
  whether it is thread-local (6.7.1p3, `decl.thread-local-mismatch`);
- its alignment in bytes: the largest of the type's alignment, any
  `_Alignas` and any `aligned` attribute;
- its `section`, `alias`, `weak`, `visibility` and `used` attributes.

GCC's `__auto_type x = e;` declares `x` with the type of `e` after lvalue
conversion and decay (so without qualifiers or atomicity), plus the
declaration's qualifiers; it needs a single plain declarator and an
initialiser (`decl.auto-type`). It leaves no trace in the AST beyond the
object's type. C23's `auto` type inference is not supported.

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

## Function bodies

A defined function's `FunctionBody` has:

- `params`: each parameter as an object of the body (`var`, with a unique
  name and its declared type after adjustment, C11 6.7.6.3p7–8) and the
  type the caller passes (`incoming`). They differ only for a K&R
  definition (`knr`), where `incoming` is the promoted type
  (6.5.2.2p6: `float` becomes `double`, small integers `int`); on entry the
  incoming value is converted to the declared type as if by assignment;
- `locals`: every other automatic object of the function, each with a name
  unique within the function (shadowing is resolved: a second `x` is
  `x.N`), its type and alignment;
- `body`: a `block` statement. Reaching the closing brace of `main`
  returns 0 (5.1.2.2.3); this is an explicit `return 0` at the end.

### Statements

`Stmt` keeps every C statement form:

- `expr e`, `null`;
- `block locals body`: `locals` are the automatic objects whose lifetime
  the block bounds (6.2.4p6). They begin on entry to the block and end on
  every exit: falling off its end, `break`, `continue`, `return` and
  `goto` out of it. Selection and iteration statements and their bodies
  are blocks too (6.8.4p3, 6.8.5p5); they appear as `block` nodes only
  when they bound some object, such as a compound literal or a `for`
  declaration;
- `init name steps`: the initialisation of the automatic object `name`, at
  the point of its declaration (6.8p3). A declaration with an initialiser
  becomes the object in its block's `locals` plus this statement. A `goto`
  or `switch` that jumps past it into the object's scope skips it, and the
  object's value is then indeterminate; the frontend warns
  (`stmt.jump-past-init`);
- `ite c t e` (a missing `else` is `null`), `while c body`,
  `doWhile body c`, `for cond step body` (a `for` with an initialisation
  clause is a `block` holding the initialisation and then the loop);
- `switch e body`, where `e` is the promoted controlling expression, with
  `case lo hi s` (`lo = hi` except for GNU ranges; the values are
  converted to the promoted type) and `default s` anywhere inside `body`
  outside nested `switch`es;
- `label name s`, `goto name`, `break`, `continue`, `ret e`, with `e`
  converted to the return type.

Conditions are scalar rvalues, compared with 0.

## Expressions

Every `Expr` carries its node, its type (`QualType`), its value category
(`lvalue` or `rvalue`) and its source position. Function designators are
`lvalue`s of function type.

### Conversions

Every implicit conversion is a `conv kind e` node whose type is the target
type. The kinds are `intPromotion`, `usualArith`, `lvalue` (lvalue
conversion: the value of the object, of the unqualified type), `arrayDecay`,
`functionDecay`, `toBool`, `nullToPointer` (a null pointer constant,
including `nullptr`), `pointerToInt`, `intToPointer`, `pointerToPointer`,
`defaultArgPromotion`, `assign` (as if by assignment: initialisation,
argument passing, `return`), `cast` (an explicit arithmetic cast) and
`toVoid`. The lvalue conversion of an object of atomic type is not a
`conv lvalue` but a sequentially consistent `atomicLoad` (6.3.2.1p2), or
for an object that is not lock-free a call of `__atomic_load` (below); its
value has the non-atomic type. Operands of operators are rvalues; the only lvalue operands are
those of `&`, `.`, assignment, `++`/`--`, `sizeof`/`_Alignof` (resolved
to constants) and the left of compound assignment.

### Operators

- `arith op kind a b`: `kind` is `signed w` (overflow undefined),
  `unsigned w` (modulo 2^w), `float` or `double`; both operands already
  have the common type. For shifts, the left operand has its promoted type
  and the right operand its own.
- `unary neg|bitNot kind e`, `logNot e` (type `int`).
- `cmp op kind a b`, with `kind` `signed w`, `unsigned w`, `float`,
  `double` or `pointer`; type `int`.
- `ptrAdd p i elemSize subtract` (pointer plus or minus an integer,
  scaled), `ptrDiff a b elemSize` (type `ptrdiff_t`).
- `logAnd`, `logOr`, `cond`, `comma` keep their structure.
- `deref`, `addrOf`, `member e composite index` (not a bit-field),
  `bitField e composite index` (reads and writes go through the composite
  table's `BitFieldLayout`; a volatile access reads and writes exactly
  `unitSize` bytes at `unitOffset`).
- `assign lhs rhs` (`rhs` converted to the unqualified type of `lhs`; the
  value is the stored value), `compoundAssign op kind lhs rhs computeType
  toCompute fromCompute`, `ptrCompoundAssign`, `incDec pre inc lhs kind
  computeType`, `ptrIncDec`.
- `call fn args fnType`: arguments are converted to the parameter types;
  arguments from position `params.length` on are variadic and already
  default-promoted.
- `builtin b args`, `vaArg ap`, `compoundLit name init` (a block-scope
  compound literal: the automatic object `name` of the enclosing block,
  initialised each time the literal is evaluated; an lvalue),
  `stmtExpr locals body value` (GNU; the value of the last expression
  statement, or `void`).

### Atomic operations

Atomic operations are explicit nodes, each with its memory order(s)
(`MemOrder`: `relaxed`, `consume`, `acquire`, `release`, `acqRel`,
`seqCst`). The object `obj` is an lvalue (not a bit-field) of a lock-free
object type, atomic or not; its access size is the size of its type. The
other operands are rvalues of the object's non-atomic type unless stated.

- `atomicLoad obj order`: the value, of the non-atomic type. `order` is not
  `release` or `acqRel`.
- `atomicStore obj val order`: `order` is not `consume`, `acquire` or
  `acqRel`. The type is `void` (the builtins) or the non-atomic type, the
  stored value (assignment).
- `atomicExchange obj val order`: stores `val`; the value is the old value.
- `atomicRMW op obj val fetchOld order`: replaces the value `x` by
  `x op val` and gives the old value (`fetchOld`) or the new one. `op` is
  `arith o kind computeType toCompute fromCompute` (as `compoundAssign`:
  `x` is converted to `computeType` by `toCompute`, combined with `val`,
  which already has `computeType` or, for shifts, its promoted type, and
  converted back by `fromCompute`), `nand kind computeType toCompute
  fromCompute` (`~(x & val)`), or `ptrAdd elemSize subtract` (pointer
  arithmetic by `val` times `elemSize`, `val` a promoted integer).
- `atomicCompareExchange obj expected desired weak success failure`:
  `expected` is an lvalue of the non-atomic type. If the object holds the
  value of `expected` (compared as bytes), `desired` is stored, with order
  `success`; otherwise the object's value is stored into `expected`, with
  order `failure`. A `weak` one may fail spuriously. The value is `_Bool`,
  whether the exchange happened. `failure` is not `release` or `acqRel` and
  no stronger than `success` (ranked `relaxed` < `consume` = `acquire` <
  `release` < `acqRel` < `seqCst`, as GCC ranks them; C11 7.17.7.4p2).
- `atomicFence order`, `atomicSignalFence order`: `void`.

**Plain operators on atomic objects** are sequentially consistent atomic
operations (6.5.2.4p2, 6.5.16.1p2, 6.5.16.2p3): reading is `atomicLoad`,
`x = v` is a valued `atomicStore`, `x op= v` an `atomicRMW` with the
operation's `arith` (or `ptrAdd` for `+=`/`-=` on a pointer) giving the new
value, and `++`/`--` an `atomicRMW` adding or subtracting 1 (old value for
the postfix forms). Member access in an atomic structure or union is
undefined (6.5.2.3p5) and rejected (`unsupported.atomic-member`).

**Objects that are not lock-free** are accessed by calls of the generic
`libatomic` functions, which the frontend declares (as external functions
with no definition, listed in `functions`) on first use:

```c
void  __atomic_load(size_t size, void *obj, void *ret, int order);
void  __atomic_store(size_t size, void *obj, void *val, int order);
void  __atomic_exchange(size_t size, void *obj, void *val, void *ret, int order);
_Bool __atomic_compare_exchange(size_t size, void *obj, void *expected, void *desired,
                                int success, int failure);
_Bool __atomic_is_lock_free(size_t size, void *obj);
```

The orders are the `__ATOMIC_*` values 0 to 5. Reading such an object `x`
is `(__atomic_load(n, &x, &tmp, 5), tmp)` and `x = v` is
`(tmp = v, __atomic_store(n, &x, &tmp, 5), tmp)`, where `tmp` is a fresh
automatic object of the non-atomic type (named `__atomic_tmp.N`, in the
enclosing block's `locals`, with no `init`). Compound assignment and
`++`/`--` on such objects are not supported (`unsupported.atomic-rmw`);
every arithmetic and pointer type is lock-free on x86-64 except
`long double`, whose values are not supported anyway.

**Builtins.** GCC's `__atomic_*` and `__sync_*` builtins and the
`<stdatomic.h>` generic functions (which GCC's header defines with them)
become these nodes:

| builtin | node |
|---|---|
| `__atomic_load_n(p, mo)` | `atomicLoad (*p) mo` |
| `__atomic_store_n(p, v, mo)` | `atomicStore (*p) v mo`, `void` |
| `__atomic_exchange_n(p, v, mo)` | `atomicExchange (*p) v mo` |
| `__atomic_compare_exchange_n(p, e, d, w, s, f)` | `atomicCompareExchange (*p) (*e) d w s f` |
| `__atomic_load(p, r, mo)` | `(void)(*r = atomicLoad (*p) mo)` |
| `__atomic_store(p, v, mo)` | `atomicStore (*p) (*v) mo` |
| `__atomic_exchange(p, v, r, mo)` | `(void)(*r = atomicExchange (*p) (*v) mo)` |
| `__atomic_compare_exchange(p, e, d, w, s, f)` | `atomicCompareExchange (*p) (*e) (*d) w s f` |
| `__atomic_fetch_OP(p, v, mo)`, `__atomic_OP_fetch(p, v, mo)` | `atomicRMW` with `fetchOld` true or false |
| `__atomic_test_and_set(p, mo)` | `(_Bool) atomicExchange (*(unsigned char *)p) 1 mo` |
| `__atomic_clear(p, mo)` | `atomicStore (*(unsigned char *)p) 0 mo` |
| `__atomic_thread_fence(mo)`, `__atomic_signal_fence(mo)` | `atomicFence mo`, `atomicSignalFence mo` |
| `__atomic_always_lock_free(n, p)` | a `_Bool` constant |
| `__atomic_is_lock_free(n, p)` | the constant 1 when always lock-free, else a call of `__atomic_is_lock_free` |
| `__sync_fetch_and_OP(p, v)`, `__sync_OP_and_fetch(p, v)` | `atomicRMW`, `seqCst` |
| `__sync_bool_compare_and_swap(p, o, n)` | `(tmp = o, atomicCompareExchange (*p) tmp n false seqCst seqCst)` |
| `__sync_val_compare_and_swap(p, o, n)` | the same, then `tmp` |
| `__sync_lock_test_and_set(p, v)` | `atomicExchange (*p) v acquire` |
| `__sync_lock_release(p)` | `atomicStore (*p) 0 release` |
| `__sync_synchronize()` | `atomicFence seqCst` |

`OP` is `add`, `sub`, `and`, `or`, `xor` or `nand`. The `_n` and `__sync`
builtins take objects of integer or pointer type (not `_Bool` for the
arithmetic ones), and convert their value operands to the object's type as
a cast does. An integer read-modify-write computes in the unsigned version
of the object's promoted type (`fetch_add` on `int` uses `unsigned int`,
converting back by `assign`), so it wraps as GCC's does; on a pointer,
`add` and `sub` add *bytes* (`ptrAdd 1`), as in GCC, and the other
operations are not supported. The generic builtins (without `_n`) take any
complete object type and pointers to buffers of the same size; where a
buffer has another type, it is accessed through a pointer converted to the
object's non-atomic type, and for an object that is not lock-free they are
calls of the `libatomic` function of the same name. A memory order must be
a constant from 0 to 5; one that is invalid for the operation is an error
(`atomic.invalid-order`; GCC warns with `-Winvalid-memory-model`), the x86
HLE bits are not supported, and a non-constant order is taken as `seqCst`
(as GCC does at run time) when it has no side effects, and otherwise not
supported. A non-constant `weak` argument without side effects is taken
as strong.

`sizeof`, `_Alignof`, `offsetof`, enumeration constants,
`__builtin_types_compatible_p`, `__builtin_constant_p` and `_Generic` are
resolved to constants or to the selected expression. String literals are
`stringLit symbol`, lvalues of array type referring to an entry of
`strings`, except where they initialise a character array.
`__func__` is a string literal holding the function's name.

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
| `fabs`, `sqrt` | `__builtin_fabs`, `__builtin_sqrt` | `double` | `double` |
| `memcpy` | `__builtin_memcpy` | `void *`, `const void *`, `size_t` | `void *` |
| `overflow op` | `__builtin_{add,sub,mul}_overflow(a, b, r)` | promoted integers, pointer to integer | `_Bool` |

A `va_list` operand (`ap`, `d`, `s`, and the operand of `vaArg`) is a
pointer to the `va_list` structure: the decayed `__builtin_va_list` array,
or a parameter of the adjusted pointer type. `__builtin_expect(e, c)` is
`e` converted to `long`. `__builtin_huge_val`, `__builtin_inf` (and their
`f` variants) are the constant positive infinity, and `__builtin_nan("")`
and `__builtin_nanf("")` the default quiet NaN, as glibc's `<math.h>` uses
them for `HUGE_VAL`, `INFINITY` and `NAN`. Any other `__builtin_` name is rejected
(`unsupported.builtin`).

### Sequencing

The sequencing of operand evaluations is fixed per node kind:

- **Sequenced**: the left operand of `logAnd`, `logOr`, `cond` and `comma`
  before the rest (and only one of the second and third operands of `cond`
  is evaluated); the function designator and all arguments of a `call`
  before the call itself; the statements of a `stmtExpr` in order, then
  its value.
- **Unsequenced**: the two operands of `arith`, `cmp`, `ptrAdd`, `ptrDiff`,
  `assign`, `compoundAssign` and `ptrCompoundAssign`, and the arguments of
  a `call` with respect to each other and to the function designator.
- **Indeterminately sequenced**: a function call with respect to every
  evaluation in the calling expression that is not otherwise sequenced
  with it (C11 6.5.2.2p10); the value expressions of an initialiser list
  (6.7.9p23), that is the `store` values of one `init` statement or
  `compoundLit`.
- The store of `assign`, `compoundAssign`, `ptrCompoundAssign`, `incDec`
  and `ptrIncDec` is sequenced after the value computations of both
  operands (6.5.16p3); for postfix `++`/`--` the value is that before the
  store (6.5.2.4p2).
- The operands of the atomic nodes are unsequenced with respect to each
  other; the atomic operation (a single indivisible access, or for
  `atomicCompareExchange` the access to the object and then, on failure,
  the store to `expected`) is sequenced after their value computations.

A backend may choose any order these rules permit.

## Initialisers

### Automatic objects

An `init` statement (and a `compoundLit`) holds designator-free
`InitStep`s in layout order:

- `store path value`: `value`, converted to the subobject's unqualified
  type, is stored into the subobject at `path` (a list of `member
  composite index` and `element index` steps from the object); a path
  ending in a bit-field member is a bit-field write;
- `zero path`: the subobject at `path` is zero-initialised (6.7.9p10). Every
  member not explicitly initialised gets one (6.7.9p21); a wholly
  uninitialised aggregate gets a single step for the whole of it;
- `string path units count`: a character array initialised from a string
  literal: the first `count` code units, then zeros to the array's length.

Unnamed bit-fields and padding are not initialised (6.7.9p9). When a
designator overrides an earlier initialiser for the same subobject, the
overridden expression is not evaluated (6.7.9p19 allows this), with a
warning if it had side effects (`init.override`).

### Static and thread storage

A defined object's `GlobalInit` has two forms, which the checker verifies
agree:

- `typed`, a `StaticInit` following the object's type: `scalar e`, `array
  elems` (every element), `string units`, `struct members` (every member;
  unnamed bit-fields `zero`), `union index init` and `zero`. A scalar is a
  folded constant (`intConst` or `floatConst` of the object's type), a
  null pointer, an integer-valued pointer, or an address constant built
  from `var`, `stringLit`, `arrayDecay`, `functionDecay`, `addrOf`,
  `member`, `deref`, `ptrAdd` by a constant and `pointerToPointer`. An
  integer object as wide as a pointer may hold `pointerToInt` of an
  address constant, as GCC allows;
- `flat`, a list of `DataItem`s laid out consecutively from offset 0,
  covering the object exactly: `zeros n`, `int width value` (1, 2, 4 or 8
  bytes, little-endian), `float32 bits`, `float64 bits` and `addr symbol
  offset` (pointer-sized). Padding is zero, zero values are zero runs,
  adjacent zero runs are merged, and bit-field storage is given byte by
  byte.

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
integers with the target's wrap-around, floating values on rationals and
rounded once to nearest (ties to even), which is the correctly rounded IEEE
result for finite operands.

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
a single member, `packed` on an enum, and `aligned` on a typedef of anything but
an anonymous structure or union. On such a typedef (glibc's
`__pthread_unwind_buf_t`), `aligned` raises the composite's alignment
without changing its size, as in GCC; an array of it is then an error if
the size is not a multiple of the alignment. Any other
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
