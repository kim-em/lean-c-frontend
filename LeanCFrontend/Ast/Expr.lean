/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Types
import LeanCFrontend.Diagnostic
import LeanCFrontend.Util.Str

/-!
# Expressions and statements of the elaborated AST

Every expression node carries its type and value category. Every implicit
conversion is an explicit `conv` node tagged with its kind, and every
operator is resolved to a typed form: the backend never applies C's
conversion rules.

The sequencing of operand evaluations is fixed per node kind and documented
in `docs/AST.md`.

Expressions and statements are mutually recursive, through GNU statement
expressions and through compound literals' initialisers.
-/

namespace LeanCFrontend.Ast

inductive ValueCat where
  | lvalue
  | rvalue
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The kind of a conversion node. The source type is the operand's type
and the target type is the node's type. -/
inductive ConvKind where
  /-- Integer promotion (C11 6.3.1.1p2). -/
  | intPromotion
  /-- An operand conversion of the usual arithmetic conversions (6.3.1.8). -/
  | usualArith
  /-- Lvalue conversion (6.3.2.1p2): an lvalue of type `T` becomes the
  value of the object, of the unqualified version of `T`. -/
  | lvalue
  /-- Array-to-pointer decay (6.3.2.1p3). -/
  | arrayDecay
  /-- Function-to-pointer decay (6.3.2.1p4). -/
  | functionDecay
  /-- Conversion of a scalar to `_Bool` (6.3.1.2). -/
  | toBool
  /-- A null pointer constant (an integer constant expression with value 0,
  such an expression cast to `void *`, or `nullptr`) to a pointer type
  (6.3.2.3p3). -/
  | nullToPointer
  /-- Pointer to integer (6.3.2.3p6). -/
  | pointerToInt
  /-- Integer to pointer (6.3.2.3p5). -/
  | intToPointer
  /-- Pointer to pointer (6.3.2.3p1, p2, p7). -/
  | pointerToPointer
  /-- A default argument promotion (6.5.2.2p6): `float` to `double`, or an
  integer promotion. -/
  | defaultArgPromotion
  /-- An arithmetic conversion as if by assignment (6.5.16.1p2), in an
  assignment, initialisation, argument passing or `return`. -/
  | assign
  /-- An arithmetic conversion with the semantics of a cast (6.5.4), or,
  with `fromCast`, a cast that needs no conversion (an identity cast, to a
  structure, union or pointer type that is the operand's own). Without
  `fromCast`, it is a conversion the frontend inserts, such as that of an
  index to `ptrdiff_t` or of an atomic builtin's argument, and is between
  arithmetic types. -/
  | cast
  /-- A cast to `void`: the value is discarded (6.3.2.2). -/
  | toVoid
  /-- A fixed argument of a prototyped call for a parameter of a
  transparent union type (GCC's `transparent_union`; docs/AST.md,
  *Transparent unions*), and nothing else: the union whose member is the
  operand's value. The operand has the type of the values of a member
  (`Check.transparentMemberTy`: for a bit-field, GCC's type of them; for
  an atomic member, its non-atomic type), and the member is the first one
  whose values have that type (the one GCC chooses); the other bytes of
  the union are indeterminate. -/
  | toTransparentUnion
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The kinds of the conversion of a cast expression (`ExprNode.conv` with
`fromCast`, C11 6.5.4): never `lvalue`, `arrayDecay`, `functionDecay`
(conversions of the operand), the promotions, `usualArith` or `assign`. -/
def ConvKind.castable : ConvKind → Bool
  | .cast | .toVoid | .toBool | .nullToPointer | .pointerToInt | .intToPointer
  | .pointerToPointer => true
  | _ => false

/-- The arithmetic an operator is performed in. -/
inductive ArithKind where
  /-- Two's-complement signed integer arithmetic of the given width, where
  overflow is undefined. -/
  | signed (width : Nat)
  /-- Unsigned integer arithmetic modulo 2^width. -/
  | unsigned (width : Nat)
  | float
  | double
  /-- `long double` arithmetic in the target's `long double` format when it
  is not binary64: x87 80-bit extended (64-bit significand, rounded as under
  Linux's default precision control) on `x86_64-linux`, IEEE binary128 on
  `aarch64-linux`. A binary64 `long double` (`x86_64-linux-ldbl64`)
  computes with the kind `double`. -/
  | longDouble
  /-- Complex arithmetic on `float _Complex` values (C11 6.3.1.8, Annex G as
  GCC applies it); an operand may also be of the corresponding real type,
  `float`, and takes part as a real value (see `docs/AST.md`). -/
  | complexFloat
  /-- Complex arithmetic on `double _Complex` values. -/
  | complexDouble
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- How a comparison compares. -/
inductive CmpKind where
  | signed (width : Nat)
  | unsigned (width : Nat)
  | float
  | double
  /-- A comparison of `long double` values in the target's `long double`
  format when it is not binary64 (as `ArithKind.longDouble`). -/
  | longDouble
  /-- Equality of `float _Complex` values: both parts equal. -/
  | complexFloat
  /-- Equality of `double _Complex` values. -/
  | complexDouble
  | pointer
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive ArithOp where
  | add | sub | mul | div | rem | shl | shr | bitAnd | bitXor | bitOr
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive CmpOp where
  | lt | gt | le | ge | eq | ne
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive UnaryArith where
  | neg | bitNot
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A reference to an object or function. -/
inductive VarRef where
  /-- A local variable or parameter, by its unique name in the function. -/
  | local (name : String)
  /-- An object or function with static or thread storage, by symbol, and
  the C identifier the reference names when that is another name of the
  symbol (`Program.sharedGlobals`, `Program.sharedFunctions`); `none` for
  a reference through the entry's own name (`Program.globals`,
  `Program.functions`). -/
  | global (symbol : String) (name : Option String := none)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- An automatic object or parameter of a function. -/
structure LocalVar where
  /-- Unique within the function: shadowing is resolved. -/
  name : String
  /-- The C identifier as written, for diagnostics (empty for compound
  literals and other unnamed objects). -/
  source : String := ""
  type : QualType
  /-- Alignment in bytes. -/
  align : Nat
  /-- The alignment the declaration gives the object explicitly, with
  `_Alignas` (C11 6.7.5; `_Alignas(0)` gives none) or GCC's `aligned`
  attribute on the object (the largest, if several), even when it is the
  alignment the object would have anyway; none without one. An aligned
  typedef in the type is not one (`Quals.align`). -/
  explicitAlign : Option Nat := none
  loc : SrcPos
  /-- The register of a GCC local explicit register variable
  (`register long r10 __asm__("r10");`, GCC manual, *Local Register
  Variables*), by the target's canonical name (`AsmTarget.regClasses`:
  `r10`, `rax` for `"eax"`, `x0` for `"w0"`, `v0` for `"d0"`). The object
  is otherwise an ordinary automatic object, declared `register`; when it
  is itself an operand of an extended `asm` whose constraint allows that
  register, the operand is in that register (docs/AST.md, *Inline
  assembly*). `none` for every other local and every parameter. -/
  asmRegister : Option String := none
  /-- The object could not have been declared `register` (C17 6.3.2.1p2,
  6.5.3.2p1, 6.7.5p2): the source takes its address somewhere in its
  scope, or its declaration has an alignment specifier (`_Alignas(0)`
  included, which `explicitAlign` does not record). Its address is taken
  by `&`, or by an array's decay, whose operand designates the object or
  a part of it (through member selections, the real and imaginary parts
  of a complex object and the result of a statement expression; a
  compound literal designates its own object), in any
  operand, evaluated or not: those of `sizeof`, `_Alignof` and `typeof`,
  a generic selection's controlling expression and each of its
  associations, an integer constant expression that is folded away. An
  object declared `register` never has it (the elaborator rejects `&` and
  alignment specifiers on one, and the decay of a `register` array, which
  is undefined, 6.3.2.1p3, does not set it). -/
  notRegisterable : Bool := false
  deriving Repr, Inhabited, BEq

/-- One step from an object to one of its subobjects. -/
inductive SubobjectStep where
  /-- Member `index` (a bit-field or not) of a structure or union of
  composite `composite`. -/
  | member (composite : CompositeId) (index : Nat)
  /-- Element `index` of an array. -/
  | element (index : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The overflow-checking builtins. -/
inductive OverflowOp where
  | add | sub | mul
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The IEEE 754-2019 minimum and maximum operations (§9.6) of Clang's
elementwise builtins (`Builtin.elementwise`). -/
inductive MinMaxOp where
  /-- `minimum` (`__builtin_elementwise_minimum`): a NaN operand gives a
  quiet NaN, and `−0 < +0`. -/
  | minimum
  /-- `maximum` (`__builtin_elementwise_maximum`). -/
  | maximum
  /-- `minimumNumber` (`__builtin_elementwise_minimumnum`): a NaN operand
  loses to a number, and `−0 < +0`. -/
  | minimumNumber
  /-- `maximumNumber` (`__builtin_elementwise_maximumnum`). -/
  | maximumNumber
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The ops, in their order. -/
def MinMaxOp.all : List MinMaxOp := [.minimum, .maximum, .minimumNumber, .maximumNumber]

/-- The suffix of the builtin's name (`__builtin_elementwise_` and this). -/
def MinMaxOp.suffix : MinMaxOp → String
  | .minimum => "minimum" | .maximum => "maximum"
  | .minimumNumber => "minimumnum" | .maximumNumber => "maximumnum"

/-- The builtin's name, `__builtin_elementwise_minimum` and the others. -/
def MinMaxOp.builtinName (op : MinMaxOp) : String := "__builtin_elementwise_" ++ op.suffix

/-- The operation a builtin's name names. -/
def MinMaxOp.ofBuiltinName? (n : String) : Option MinMaxOp :=
  MinMaxOp.all.find? (·.builtinName == n)

/-- The rounding of a value to an integral value of its own floating type
(C11 7.12.9; IEEE 754's `roundToIntegral`), by the builtin named
`__builtin_` and the suffix. -/
inductive IntegralOp where
  /-- `floor`: toward negative infinity. -/
  | floor
  /-- `ceil`: toward positive infinity. -/
  | ceil
  /-- `trunc`: toward zero. -/
  | trunc
  /-- `round`: to nearest, halfway cases away from zero. -/
  | round
  /-- `rint`: in the current rounding direction, raising inexact when the
  result differs from the operand (C11 F.10.6.4). -/
  | rint
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The ops, in their order. -/
def IntegralOp.all : List IntegralOp := [.floor, .ceil, .trunc, .round, .rint]

/-- The libm name of the `double` function, and the builtin's suffix. -/
def IntegralOp.suffix : IntegralOp → String
  | .floor => "floor" | .ceil => "ceil" | .trunc => "trunc" | .round => "round" | .rint => "rint"

/-- Builtin functions that are not ordinary calls. The argument types are
fixed per builtin and documented in `docs/AST.md`. -/
inductive Builtin where
  /-- `__builtin_va_start(ap, last)`. The one argument is a pointer to the
  `va_list` structure: the decayed `__builtin_va_list` array, or a
  parameter of the adjusted (pointer) type. -/
  | vaStart
  /-- `__builtin_va_end(ap)`, with `ap` as for `vaStart`. -/
  | vaEnd
  /-- `__builtin_va_copy(dst, src)`, both pointers as for `vaStart`. -/
  | vaCopy
  /-- `__builtin_unreachable()`: reaching it is undefined. -/
  | unreachable
  /-- `__builtin_trap()`: abnormal termination. -/
  | trap
  /-- `__builtin_bswap16/32/64` on an unsigned operand of that width. -/
  | bswap (width : Nat)
  /-- `__builtin_clz`/`clzl`/`clzll` on an unsigned operand of the given
  width; undefined for 0. The result has type `int`. -/
  | clz (width : Nat)
  /-- `__builtin_ctz` and its variants; undefined for 0. -/
  | ctz (width : Nat)
  /-- `__builtin_popcount` and its variants. -/
  | popcount (width : Nat)
  /-- `__builtin_fabs`, `__builtin_fabsf` and `__builtin_fabsl`: the
  operand and the result have one real floating type (`double`, `float`,
  `long double`). -/
  | fabs
  /-- `__builtin_sqrt` on `double`. -/
  | sqrt
  /-- `__builtin_memcpy(dst, src, n)`, with `void *`, `const void *` and
  `size_t` operands; the value is `dst`. -/
  | memcpy
  /-- `__builtin_floor`, `__builtin_ceil`, `__builtin_trunc`,
  `__builtin_round` and `__builtin_rint` (`op`), with their `f` (`float`)
  and `l` (`long double`) variants: the operand and the result have one
  real floating type, and the result is the operand rounded to an
  integral value as `op` says (C11 7.12.9). -/
  | toIntegral (op : IntegralOp)
  /-- `__builtin_copysign(x, y)` and its `f` and `l` variants: both
  operands and the result have one real floating type; the value is `x`
  with the sign bit of `y` (C11 7.12.11.1), a NaN included. -/
  | copysign
  /-- `__builtin_{add,sub,mul}_overflow(a, b, res)`: `a` and `b` are integer
  values of their own (promoted) types, and `res` points to a non-`_Bool`,
  non-enum integer type. The infinitely precise result is wrapped into
  `*res`; the value (of type `_Bool`) says whether it did not fit. The
  typed forms (`__builtin_sadd_overflow`, `__builtin_umulll_overflow`, ...)
  are this node too, with `a` and `b` converted to GCC's fixed parameter
  type and `res` a pointer to it. -/
  | overflow (op : OverflowOp)
  /-- `__builtin_{add,sub,mul}_overflow_p(a, b, c)`: `a` and `b` as for
  `overflow`, and `c` an integer rvalue, not promoted, whose type gives
  the range checked: `signed` and `width` are those of its type (not
  `_Bool` or an enumerated type), or, when `c` is the value of a bit-field
  (as GCC takes it), those of the bit-field. All three operands are
  evaluated, as GCC does, but the value of `c` is not used. The value
  (`_Bool`) says whether the infinitely precise result does not fit the
  `width`-bit signed or unsigned range; nothing is stored. -/
  | overflowP (op : OverflowOp) (signed : Bool) (width : Nat)
  /-- `__builtin_object_size(p, type)` (`dynamic = false`) or
  `__builtin_dynamic_object_size(p, type)` (`dynamic = true`), with `type`
  the integer constant 0, 1, 2 or 3 of the second argument. The one
  operand `p` is converted to `const void *` as for an argument, and is
  **not evaluated** (GCC manual, *Object Size Checking*): this is the one
  builtin whose operands are not all evaluated. The value, of type
  `size_t`, is an upper bound (`type` 0 or 1) or a lower bound (2 or 3) on
  the number of bytes from `p` to the end of the object it points to (its
  enclosing object for 0 and 2, its closest enclosing subobject for 1 and
  3), or the "unknown" answer: `(size_t)-1` for `type` 0 or 1, 0 for 2 or
  3, which an implementation may always give. -/
  | objectSize (type : Nat) (dynamic : Bool)
  /-- `__builtin_va_arg_pack()`: only the last argument of a `call` of a
  variadic function type, in its variadic part, in the body of a variadic
  inline definition with `gnu_inline` (`DefStatus.inlineOnly`), and never
  a node elsewhere. The call passes the variadic arguments of the
  enclosing function's own call (already promoted) in its place, as GCC
  does when it inlines the function. The node has no operands and type
  `void`. -/
  | vaArgPack
  /-- `__builtin_va_arg_pack_len()`: in the same functions as `vaArgPack`,
  the number of variadic arguments of the enclosing function's call, of
  type `int`. -/
  | vaArgPackLen
  /-- `__builtin_complex(re, im)` (GCC manual, *Other Builtins*): two
  rvalues of one real floating type `R` (`float` or `double`); the value,
  of type `R _Complex`, has them as its real and imaginary parts. -/
  | complex
  /-- Clang's `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}(a, b)`
  on scalars, accepted with `Env.elementwiseBuiltins`: two rvalues of one
  real floating type `R`, `float` or `double` (not converted), and the
  result, of type `R`, is IEEE 754-2019's `minimum`, `maximum`,
  `minimumNumber` or `maximumNumber` of them (`op`), with its exception
  (invalid, for a signalling NaN operand). -/
  | elementwise (op : MinMaxOp)
  /-- `__builtin_alloca(n)` (`align = none`), `__builtin_alloca_with_align(n,
  a)` (`align = some a`, `max = none`) and
  `__builtin_alloca_with_align_and_max(n, a, m)` (`max = some m`), and in
  the GNU dialects a call of the program's `void *alloca(size_t)` (GCC
  manual, *Other Builtins*). The one operand `n` is a `size_t` rvalue; the
  value, of type `void *`, points to a fresh object of `n` bytes with
  indeterminate contents, aligned to the target's biggest alignment
  (`Target.biggestAlignment`, 16 bytes on both targets) without `align`,
  and to `a` bits with it (`a` a power of two from 8 to 2^31,
  `Builtin.allocaAlignOK`). Its lifetime ends when the enclosing function
  returns, not at the end of the enclosing block. `m` (a byte count) is a
  hint that GCC does not check: it bounds nothing. -/
  | alloca (align : Option Nat) (max : Option Nat)
  /-- A builtin the embedder declared (`Env.builtins`, `Program.builtins`):
  the declaration of the node's name gives its operands and result
  (`BuiltinDecl`). The frontend does not know what it computes. -/
  | embedder
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The spelling the JSON decoder gives a builtin node that has none: the
GCC name of its operation (`__builtin_clz` for every width; a node keeps
the callee's own spelling, such as `__builtin_clzll`). An `embedder`
builtin has no spelling of its own. -/
def Builtin.defaultName : Builtin → String
  | .vaStart => "__builtin_va_start" | .vaEnd => "__builtin_va_end"
  | .vaCopy => "__builtin_va_copy" | .unreachable => "__builtin_unreachable"
  | .trap => "__builtin_trap" | .bswap w => s!"__builtin_bswap{w}"
  | .clz _ => "__builtin_clz" | .ctz _ => "__builtin_ctz" | .popcount _ => "__builtin_popcount"
  | .fabs => "__builtin_fabs" | .sqrt => "__builtin_sqrt" | .memcpy => "__builtin_memcpy"
  | .overflow .add => "__builtin_add_overflow" | .overflow .sub => "__builtin_sub_overflow"
  | .overflow .mul => "__builtin_mul_overflow" | .complex => "__builtin_complex"
  | .overflowP .add .. => "__builtin_add_overflow_p" | .overflowP .sub .. => "__builtin_sub_overflow_p"
  | .overflowP .mul .. => "__builtin_mul_overflow_p"
  | .objectSize _ false => "__builtin_object_size"
  | .objectSize _ true => "__builtin_dynamic_object_size"
  | .vaArgPack => "__builtin_va_arg_pack" | .vaArgPackLen => "__builtin_va_arg_pack_len"
  | .elementwise op => op.builtinName
  | .toIntegral op => "__builtin_" ++ op.suffix
  | .copysign => "__builtin_copysign"
  | .alloca none _ => "__builtin_alloca"
  | .alloca (some _) none => "__builtin_alloca_with_align"
  | .alloca (some _) (some _) => "__builtin_alloca_with_align_and_max"
  | .embedder => ""

/-- The alignment arguments (in bits) that `__builtin_alloca_with_align`
accepts, as GCC 14 does: a power of two from 8 to 2^31. -/
def Builtin.allocaAlignOK (a : Nat) : Bool :=
  8 ≤ a && a ≤ 2 ^ 31 && a &&& (a - 1) == 0

/-- The suffix of a `<math.h>` function of type `k`: none for `double`,
`f` for `float`, `l` for `long double`. -/
def _root_.LeanCFrontend.FloatKind.mathSuffix : FloatKind → String
  | .float => "f" | .double => "" | .longDouble => "l"

/-- The `<math.h>` builtins with a node of their own and one real floating
type, given by the suffix of their name (`FloatKind.mathSuffix`): `fabs`,
the roundings to an integral value (`toIntegral`) and `copysign`, in the
order of `mathBuiltinNames`. -/
def mathBuiltins : List Builtin :=
  .fabs :: IntegralOp.all.map .toIntegral ++ [.copysign]

/-- The builtin and the type that a name `__builtin_F` with a suffix
(`__builtin_floorf`) names among `mathBuiltins`. -/
def mathBuiltin? (name : String) : Option (Builtin × FloatKind) :=
  if !name.startsWith "__builtin_" then none else
  mathBuiltins.findSome? fun b => [FloatKind.double, .float, .longDouble].findSome? fun k =>
    if name == b.defaultName ++ k.mathSuffix then some (b, k) else none

/-- GCC's typed overflow builtins, `__builtin_{s,u}{add,sub,mul}{,l,ll}_overflow`
(GCC manual, *Integer Overflow Builtins*): the operation, and the type of
both operands and of the object `res` points to (`int`, `long`, `long long`
or their unsigned types). Every call of a function by name asks, so a
name without the spellings' prefix and suffix is answered without building
them. -/
def typedOverflowBuiltin? (name : String) : Option (OverflowOp × IntKind) :=
  if !(name.startsWith "__builtin_" && name.endsWith "_overflow") then none else
  let ops : List (String × OverflowOp) := [("add", .add), ("sub", .sub), ("mul", .mul)]
  let kinds : List (String × IntKind) := [("s", .int), ("sl", .long), ("sll", .llong),
    ("u", .uint), ("ul", .ulong), ("ull", .ullong)]
  ops.findSome? fun (o, op) => kinds.findSome? fun (k, ik) =>
    let sign := k.take 1 |>.toString
    let len := k.drop 1 |>.toString
    if name == s!"__builtin_{sign}{o}{len}_overflow" then some (op, ik) else none

/-- The spellings of `overflow op`: the generic form and the typed ones. -/
def overflowSpellings (op : OverflowOp) : List String :=
  let o := match op with | .add => "add" | .sub => "sub" | .mul => "mul"
  s!"__builtin_{o}_overflow" ::
    (["s", "u"].flatMap fun s => ["", "l", "ll"].map fun l => s!"__builtin_{s}{o}{l}_overflow")

namespace Builtin

/-- The number of one bits among the low `w` bits of `x`. -/
def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => x % 2 + popcountBits w (x / 2)

/-- The number of zero bits below the lowest one bit of `x`, among its low
`w` bits (`w` when they are all zero). -/
def ctzBits : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, x => if x % 2 = 1 then 0 else ctzBits w (x / 2) + 1

/-- The low `w` bits of `x` (a multiple of 8) with their bytes reversed. -/
def bswapBits (w x : Nat) : Nat :=
  ((List.range (w / 8)).map fun i => x / 2 ^ (8 * i) % 256).foldl (fun acc byte => acc * 256 + byte) 0

/-- Whether the builtin is a floating-point operation, which raises
exceptions (`fenvAccess`): `sqrt`, the elementwise minimum and maximum,
and the roundings to an integral value. -/
def floatingOp : Builtin → Bool
  | .sqrt | .elementwise _ | .toIntegral _ => true
  | _ => false

/-- The width of the operand of a bit builtin (`bswap`, `clz`, `ctz`,
`popcount`); none for the other builtins. -/
def bitWidth? : Builtin → Option Nat
  | .bswap w | .clz w | .ctz w | .popcount w => some w
  | _ => none

/-- The value of a bit builtin of width `w` on an operand whose `w`-bit
representation is `x < 2 ^ w`: none for `clz` and `ctz` of zero, which are
undefined, and for the other builtins. The interpreter computes these
values, and an integer constant expression folds to them. -/
def bitValue : Builtin → Nat → Option Nat
  | .bswap w, x => some (bswapBits w x)
  | .clz w, x => if x = 0 then none else some (w - 1 - x.log2)
  | .ctz w, x => if x = 0 then none else some (ctzBits w x)
  | .popcount w, x => some (popcountBits w x)
  | _, _ => none

/-- The value of `overflowP op signed width` with operands `x` and `y`: 1
when the exact `x op y` is outside the range of a `signed` or unsigned
integer of `width` bits, else 0. -/
def overflowPValue (op : OverflowOp) (signed : Bool) (width : Nat) (x y : Int) : Int :=
  let r := match op with | .add => x + y | .sub => x - y | .mul => x * y
  if (if signed then -(2 ^ (width - 1) : Int) ≤ r ∧ r < 2 ^ (width - 1) else 0 ≤ r ∧ r < 2 ^ width)
  then 0 else 1

end Builtin

/-- The qualifiers of a type pointed to in a builtin's signature: the C
qualifiers only (no alignment, which a C spelling cannot give). -/
structure BuiltinQuals where
  const : Bool := false
  volatile : Bool := false
  restrict : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- As AST qualifiers. -/
def BuiltinQuals.toQuals (q : BuiltinQuals) : Quals :=
  { const := q.const, volatile := q.volatile, restrict := q.restrict }

/-- A type in the signature of an embedder builtin (`BuiltinDecl`): `void`,
an arithmetic type, or a pointer to one of these types with the qualifiers
`quals` (of the type pointed to). It names no structure, union, enumeration
or typedef, so that it means the same in every program, and every one has
a C spelling (`spelling`). -/
inductive BuiltinType where
  | void
  | int (k : IntKind)
  | float (k : FloatKind)
  | complex (k : FloatKind)
  | pointer (pointee : BuiltinType) (quals : BuiltinQuals := {})
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- How an argument of an embedder builtin is passed (`BuiltinDecl`). -/
inductive BuiltinParam where
  /-- Converted to the type, as if by assignment (C11 6.5.16.1), as an
  argument to a parameter of a prototype is (6.5.2.2p7). -/
  | typed (t : BuiltinType)
  /-- A value of scalar type, not converted (after lvalue conversion and
  decay), such as a condition compared with 0. -/
  | scalar
  /-- A value of the common type of all the `common` arguments, which are
  converted to it: the usual arithmetic conversions (6.3.1.8) when they all
  have arithmetic type, else, when they are pointers or null pointer
  constants with at least one pointer, the type of a conditional
  expression with them as its operands (6.5.15p6: the composite type of
  compatible pointed-to types with the qualifiers of both, or a qualified
  `void *`; a null pointer constant takes the other operand's type). -/
  | common
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The type of the value of an embedder builtin (`BuiltinDecl`). -/
inductive BuiltinResult where
  /-- The type (`void` for none). -/
  | typed (t : BuiltinType)
  /-- The common type of the `common` arguments (`BuiltinParam.common`),
  of which there must be at least one. -/
  | common
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- An embedder builtin (`Env.builtins`): a call `name(args)` is an
`ExprNode.builtin .embedder args name _`, with one argument per parameter,
each passed as the parameter says, and a result of the type `result`
gives. For `__builtin_sel(c, a, b)`, the common type of `a` and `b`,
`#[.scalar, .common, .common]` and `.common`; for `size_t __builtin_len(const
char *)` on x86-64, `#[.typed (.pointer (.int .char) { const := true })]` and
`.typed (.int .ulong)`. -/
structure BuiltinDecl where
  /-- The identifier a call names. -/
  name : String
  params : Array BuiltinParam
  result : BuiltinResult
  /-- Whether a call may pass any number of further arguments after those
  of `params`, as to the `...` of a prototype (C11 6.5.2.2p7): each is
  given the default argument promotions (6.5.2.2p6). For an annotation
  `void __builtin_note(const char *fmt, ...)`, `params` is the format's
  parameter. -/
  variadic : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace BuiltinType

/-- The type as an AST type. -/
def toQualType : BuiltinType → QualType
  | .void => .ofType .void
  | .int k => .ofType (.int k)
  | .float k => .ofType (.float k)
  | .complex k => .ofType (.complex k)
  | .pointer p q => .ofType (.pointer (.mk p.toQualType.ty q.toQuals none))

/-- The base types, by their C spelling. -/
def baseNames : List (String × BuiltinType) :=
  [("void", .void), ("_Bool", .int .bool), ("char", .int .char), ("signed char", .int .schar),
   ("unsigned char", .int .uchar), ("short", .int .short), ("unsigned short", .int .ushort),
   ("int", .int .int), ("unsigned int", .int .uint), ("long", .int .long),
   ("unsigned long", .int .ulong), ("long long", .int .llong),
   ("unsigned long long", .int .ullong), ("__int128", .int .int128),
   ("unsigned __int128", .int .uint128), ("float", .float .float), ("double", .float .double),
   ("long double", .float .longDouble), ("float _Complex", .complex .float),
   ("double _Complex", .complex .double), ("long double _Complex", .complex .longDouble)]

private def qualWords (q : BuiltinQuals) : List String :=
  (if q.const then ["const"] else []) ++ (if q.volatile then ["volatile"] else []) ++
    (if q.restrict then ["restrict"] else [])

/-- The spelling of GCC's integer type of a width (`IntKind.bits`), which C
does not name: GCC's own name for it in diagnostics, `<unnamed-signed:40>`
or `<unnamed-unsigned:5>`. -/
def bitsName (signed : Bool) (w : Nat) : String :=
  s!"<unnamed-{if signed then "signed" else "unsigned"}:{w}>"

/-- The base type a word of a spelling names: one of `baseNames`, or GCC's
type of a width (`bitsName`) that `IntKind.bitsWidthOK` allows. -/
def ofBaseName? (w : String) : Option BuiltinType :=
  match baseNames.find? (·.1 == w) with
  | some (_, b) => some b
  | none =>
    let bits (pre : String) (signed : Bool) : Option BuiltinType := do
      guard (w.startsWith pre && w.endsWith ">")
      let n ← ((w.drop pre.length).dropEnd 1).toString.toNat?
      guard (IntKind.bitsWidthOK n && bitsName signed n == w)
      return .int (.bits signed n)
    bits "<unnamed-signed:" true <|> bits "<unnamed-unsigned:" false

/-- The C spelling, with qualifiers before the base type and after each
`*`: `const char *`, `int * const *`; GCC's type of a width has GCC's name
for it (`bitsName`). -/
def spelling (t : BuiltinType) : String :=
  go t {}
where
  go : BuiltinType → BuiltinQuals → String
    | .pointer p qp, q => " ".intercalate ([go p qp, "*"] ++ qualWords q)
    | .int (.bits sg w), q => " ".intercalate (qualWords q ++ [bitsName sg w])
    | b, q => " ".intercalate (qualWords q ++ [(baseNames.find? (·.2 == b)).map (·.1) |>.getD "?"])

/-- Read a spelling (`spelling`): qualifiers and one of the base type
names (`baseNames`, exactly so spelled), then `*`s, each followed by the
qualifiers of the pointer it forms (the outermost pointer, the type
itself, has none). -/
def parse? (s : String) : Option BuiltinType := do
  let words := (s.replace "*" " * ").splitOn " " |>.filter (· ≠ "")
  let isQual (w : String) := w == "const" || w == "volatile" || w == "restrict"
  let addQual (q : BuiltinQuals) (w : String) : BuiltinQuals :=
    if w == "const" then { q with const := true } else if w == "volatile" then { q with volatile := true }
    else { q with restrict := true }
  let (head, rest) := words.span (· ≠ "*")
  let q0 := (head.filter isQual).foldl addQual {}
  let base ← ofBaseName? (" ".intercalate (head.filter (!isQual ·)))
  let mut t := base
  let mut q := q0
  let mut rest := rest
  while !rest.isEmpty do
    -- `rest` starts with `*`.
    let (qs, more) := (rest.drop 1).span (· ≠ "*")
    unless qs.all isQual do none
    t := .pointer t q
    q := qs.foldl addQual {}
    rest := more
  if q != {} then none
  return t

end BuiltinType

/-- A memory order (C11 7.17.3), as the `<stdatomic.h>` generic functions
and the GCC `__atomic_*` builtins name it (`__ATOMIC_RELAXED` = 0 …
`__ATOMIC_SEQ_CST` = 5). -/
inductive MemOrder where
  | relaxed | consume | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace MemOrder
/-- The order with GCC's numbering, `__ATOMIC_RELAXED` = 0 to
`__ATOMIC_SEQ_CST` = 5. -/
def ofNat? : Nat → Option MemOrder
  | 0 => some .relaxed | 1 => some .consume | 2 => some .acquire | 3 => some .release
  | 4 => some .acqRel | 5 => some .seqCst | _ => none
def name : MemOrder → String
  | .relaxed => "relaxed" | .consume => "consume" | .acquire => "acquire"
  | .release => "release" | .acqRel => "acq_rel" | .seqCst => "seq_cst"
end MemOrder

/-- The orders a load may have (7.17.7.2p2: not `release` or `acq_rel`). -/
def MemOrder.isLoadOrder : MemOrder → Bool
  | .release | .acqRel => false
  | _ => true

/-- The orders a store may have (7.17.7.1p2: not `consume`, `acquire` or
`acq_rel`). -/
def MemOrder.isStoreOrder : MemOrder → Bool
  | .consume | .acquire | .acqRel => false
  | _ => true

/-- The strength of an order, for "the failure argument shall be no
stronger than the success argument" (7.17.7.4p2): `consume` is weaker than
`acquire` (7.17.3p1), so a `consume` success order does not allow an
`acquire` failure order (GCC also rejects it, with
`-Werror=invalid-memory-model`). -/
def MemOrder.rank : MemOrder → Nat
  | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

/-- The operation of an atomic read-modify-write (`ExprNode.atomicRMW`). The
old value of the object (of its non-atomic type `A`) is combined with the
operand into the new value. -/
inductive AtomicRMWOp where
  /-- As compound assignment computes (C11 6.5.16.2p3): the old value is
  converted to `computeType` with `toCompute`, combined with the operand
  (of `computeType`, or of its own promoted type for shifts) by `op` in
  `kind`, and the result converted back to `A` with `fromCompute`. The GCC
  fetch builtins on signed types, which wrap (GCC manual, *__atomic
  Builtins*), compute in the corresponding unsigned type. `fenvAccess`:
  a floating-point operation in the scope of `#pragma STDC FENV_ACCESS ON`
  (the conversions and the operation round in the dynamic mode and raise
  their exceptions, as those of a `compoundAssign` with the flag;
  `docs/AST.md`, *The floating-point environment*). -/
  | arith (op : ArithOp) (kind : ArithKind) (computeType : QualType) (toCompute fromCompute : ConvKind)
      (fenvAccess : Bool := false)
  /-- GCC's nand, `~(old & operand)`: computed as `arith .bitAnd`, then `~`
  in `kind`, then converted back. -/
  | nand (kind : ArithKind) (computeType : QualType) (toCompute fromCompute : ConvKind)
  /-- On a pointer object, `old ± operand * elemSize`. Without `address`
  (`p += n`, `p++` and the like on an atomic pointer, C11 6.5.16.2p3), it
  is pointer arithmetic, as `ptrCompoundAssign`: undefined out of the
  object (or subarray). With `address` (the fetch builtins: GCC's
  `__atomic` and `__sync` ones, which do not scale, `elemSize` 1, GCC
  manual, *__atomic Builtins*; Clang's `__c11_atomic` ones, which do; C11
  7.17.7.5p3 gives them no undefined behaviour), it is computed on the
  address, `(T)((uintptr_t)old ± (uintptr_t)operand * elemSize)`, never
  undefined (docs/AST.md, *Atomic operations*). -/
  | ptrAdd (elemSize : Nat) (subtract : Bool) (address : Bool := false)
  /-- `x += p` on an atomic integer object and a pointer operand (as
  `intPtrAddAssign`): `operand + old * elemSize`, converted back to `A`
  with `fromCompute` (`pointerToInt`, or `toBool`). -/
  | intPtrAdd (elemSize : Nat) (fromCompute : ConvKind)
  deriving Repr, BEq

/-- An output operand of an `asm` statement, apart from its lvalue: its
name (for `%[name]` in the template), how it is accessed, and its
constraint. -/
structure AsmOutput where
  name : Option String := none
  mode : AsmOutputMode
  constraint : AsmConstraint
  /-- The constraint as written, when it is not `constraint`'s rendering
  (`AsmConstraint.renderOutput mode constraint`): when the elaborator
  resolved x86-64's `N` or dropped an immediate (`"=ri"` is `"=r"`);
  none otherwise (#114). -/
  written : Option String := none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An input operand of an `asm` statement, apart from its expression. -/
structure AsmInput where
  name : Option String := none
  constraint : AsmConstraint
  /-- The constraint as written, when it is not `constraint`'s rendering
  (`AsmConstraint.renderInput constraint`): when the elaborator resolved
  x86-64's `N` (`"Nd"` is `"nd"` or `"d"`); none otherwise (#114). -/
  written : Option String := none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An `asm` statement, apart from its operand expressions
(`Stmt.asm`). -/
structure AsmInfo where
  /-- The template, as the assembler text with GCC's operand references
  (`%0`, `%[name]`, with modifiers) in an extended `asm`; a basic `asm`'s
  template is passed through as written, `%` included. When the
  template's bytes are not UTF-8, this is their decoding with each invalid
  sequence replaced by U+FFFD (`String.fromUTF8Lossy`, which keeps every
  ASCII byte), and `bytes` holds them. -/
  template : String
  /-- The template's bytes, exactly as GCC passes them to the assembler,
  when they are not UTF-8 (a string literal's byte escapes, `"\377"`);
  `none` when the template is UTF-8 text (its bytes are then
  `template.toUTF8`). -/
  bytes : Option (Array UInt8) := none
  /-- A basic `asm` (no operands, written without a colon). -/
  basic : Bool := false
  /-- Whether the statement is volatile: written `volatile`, or implicitly
  so as a basic `asm` or an `asm` without outputs (GCC manual, *Volatile*).
  A volatile `asm` is neither deleted nor moved across other volatile
  operations; a non-volatile one may be deleted when its outputs are
  unused. -/
  volatile : Bool
  outputs : Array AsmOutput := #[]
  inputs : Array AsmInput := #[]
  /-- The clobbers, as written but without a leading `%`: `memory`, `cc` and
  register names of the target. -/
  clobbers : Array String := #[]
  /-- The position of the `asm` keyword. -/
  loc : SrcPos := default
  /-- The indices into `clobbers`, increasing, of the clobbers written with
  a leading `%` (`"%rax"`, which GCC accepts as `"rax"`): clobber `i` was
  written `"%" ++ clobbers[i]` when `i` is listed, and `clobbers[i]`
  otherwise. -/
  percentClobbers : Array Nat := #[]
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AsmInfo
/-- The operand names, outputs then inputs. -/
def operandNames (a : AsmInfo) : List String :=
  a.outputs.toList.filterMap (·.name) ++ a.inputs.toList.filterMap (·.name)

/-- The operands counted towards GCC's limit of 30: a read-write output
counts twice (GCC manual, *Extended Asm*). -/
def weight (a : AsmInfo) : Nat :=
  (a.outputs.toList.map fun o => if o.mode = .readWrite then 2 else 1).sum + a.inputs.size

/-- The number of read-write (`+`) outputs: each has an implicit input,
numbered after the explicit operands (GCC manual, *Extended Asm*). -/
def readWriteCount (a : AsmInfo) : Nat :=
  (a.outputs.toList.filter (·.mode == .readWrite)).length

/-- An operand reference of the template names an operand: operands are
numbered outputs first, then inputs, then the implicit inputs of read-write
outputs. A `punct` or `bad` entry is not a reference this accepts. -/
def refOK (a : AsmInfo) : AsmRef → Bool
  | .num n => decide (n < a.outputs.size + a.inputs.size + a.readWriteCount)
  | .name s => a.operandNames.contains s
  | .punct _ | .bad _ => false

/-- The constraints of the operands, outputs then inputs. -/
def constraints (a : AsmInfo) : List AsmConstraint :=
  a.outputs.toList.map (·.constraint) ++ a.inputs.toList.map (·.constraint)

/-- The output operands the matching constraints of the inputs name. -/
def matchedOutputs (a : AsmInfo) : List Nat :=
  a.inputs.toList.filterMap (·.constraint.matching?)
end AsmInfo

/-- A `#pragma` directive, or a `_Pragma` operator (C11 6.10.6, 6.10.9),
which the preprocessor turns into one. -/
structure Pragma where
  /-- The pragma's tokens after `pragma`, as the preprocessor spells them
  (`GCC diagnostic ignored "-Wformat"`): its pp-tokens separated by single
  spaces where they were separated by white space, without leading or
  trailing white space. -/
  text : String
  /-- The position of the directive (for `_Pragma`, where the preprocessor
  writes the directive it makes). -/
  loc : SrcPos
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Pragma

/-- The words of a pragma's text, as the elaborator reads them: split at
white space and `(`. -/
def words (text : String) : List String :=
  ((LeanCFrontend.Str.trim text).map fun c => if c == '(' || c.isWhitespace then ' ' else c).splitOn " "
    |>.filter (· != "")

/-- How `--emit=c` prints a pragma (docs/AST.md, Pragmas). -/
inductive EmitKind where
  /-- As written: the `STDC` pragmas, whose effect the frontend models and
  GCC ignores, and the frontend's own `lean_cfront` pragmas. -/
  | asWritten
  /-- A loop pragma (`GCC unroll`, `GCC ivdep`, `GCC novector`): as written
  when a loop follows it in the output, inert otherwise. -/
  | loop
  /-- Every other pragma, whose effect the frontend does not model (or
  whose scope the output cannot keep, as `GCC diagnostic`'s): inert. -/
  | inert
  /-- `STDC FENV_ACCESS`: not printed where it was written, since the flags
  of the operations in its scope (`fenvAccess`) carry its effect, and
  `--emit=c` prints the `FENV_ACCESS` pragmas those flags call for (docs/AST.md,
  *The floating-point environment*). -/
  | fromFlags
  deriving DecidableEq, Repr

def emitKind (text : String) : EmitKind :=
  match words text with
  | "STDC" :: "FENV_ACCESS" :: _ => .fromFlags
  | "STDC" :: _ | "lean_cfront" :: _ => .asWritten
  | "GCC" :: w :: _ => if ["unroll", "ivdep", "novector"].contains w then .loop else .inert
  | _ => .inert

/-- The prefix that makes a pragma inert: `#pragma lean_cfront inert T`,
which GCC ignores and the frontend accepts silently, keeps the text `T` of
a pragma that `--emit=c` must not activate. -/
def inertPrefix : String := "lean_cfront inert "

end Pragma

/-- The first clause of a `for` statement (C11 6.8.5.3), which the loop's
block holds. -/
inductive ForInit where
  /-- No first clause: `for (; cond; step)`. -/
  | none
  /-- An expression: the statement before the loop in its block, `expr e`,
  evaluates it. -/
  | expr
  /-- A declaration of the automatic objects `objects`, in order (C11
  6.8.5p3): the statements before the loop in its block are the
  declaration's (initialisations, variably modified declarations). -/
  | decl (objects : Array String)
  deriving DecidableEq, Repr, Inhabited, BEq

mutual

inductive Expr where
  | mk (node : ExprNode) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
  deriving Repr, BEq

inductive ExprNode where
  /-- An object or function designator (an lvalue, or a function
  designator). -/
  | var (v : VarRef)
  /-- An integer constant of the node's (integer or enumerated) type; the
  value is representable in that type. -/
  | intConst (value : Int)
  /-- A floating constant: a bit pattern in the format of the node's
  floating type (`binary32` for `float`, `binary64` for `double`). -/
  | floatConst (v : FloatBits)
  /-- A complex constant of the node's complex type (`float _Complex` or
  `double _Complex`): the bit patterns of its real and imaginary parts, in
  the corresponding real type's format. GNU imaginary constants (`2.0i`)
  and folded constant expressions give them. -/
  | complexConst (re im : FloatBits)
  /-- A string literal: the anonymous read-only array object `symbol`. -/
  | stringLit (symbol : String)
  /-- `sizeof` whose value is an integer constant (C11 6.5.3.4p2): `value`,
  of the node's type `size_t`, is the size in bytes of `operand` (1 for
  `void` and function types, as GCC gives them). `operand` is the type
  name, or the type of the operand expression, which is not evaluated and is
  not kept: an array operand keeps its array type and an lvalue its
  qualifiers, since no conversion applies to the operand. A variably
  modified operand type that is not a variable length array (a pointer to
  one) is recorded with its bounds `[*]`. `erasedVM`: the operand as
  written had a size expression of a variable length array declarator, or
  a `typeof` operand of variably modified type, that the AST does not keep
  (`sizeof (int (*)[++n])`, `sizeof ((int (*)[++n])0 == 0)`; whether it is
  evaluated is unspecified, C17 6.7.6.2p5, and it is not: `docs/AST.md`,
  *Variably modified types*). -/
  | sizeofType (operand : QualType) (value : Nat) (erasedVM : Bool)
  /-- `_Alignof(T)` or `__alignof__` (C11 6.5.3.4p3): `value`, of the node's
  type `size_t`, is the alignment in bytes of `operand`, with that of an
  aligned type (`Quals.align`; 1 for `void`, `Target.functionAlign` for
  function types). For `__alignof__ e`, `operand` is the type of `e`; when
  GCC gives `e` another alignment (that of the object or member it
  designates, also through an indirection GCC folds, `*&x`, or of the
  pointer an indirection's operand converts, `docs/AST.md`), that alignment
  is the value and the node is an `intConst` instead, but with `erasedVM`
  an `alignofType` whose `operand` is `e`'s type with that alignment
  (`Quals.align`), so that the node keeps the marker. Variably modified
  operand types are recorded with their bounds `[*]`. `erasedVM`: as for `sizeofType` (the
  operand of `_Alignof` is never evaluated, 6.5.3.4p3). -/
  | alignofType (operand : QualType) (value : Nat) (erasedVM : Bool)
  /-- `sizeof` of a variable length array type (6.5.3.4p2), computed at run
  time: `size` is the canonical expression of `operand`'s size, a `size_t`
  rvalue that reads the saved bounds (`docs/AST.md`, *Variably modified
  types*). An operand expression that is evaluated is a `comma` before
  this node. -/
  | vlaSizeof (operand : QualType) (size : Expr)
  /-- The evaluation of the size expression of a variable length array in
  a type name inside an expression (a `sizeof`, cast, compound literal or
  `va_arg` type, C11 6.7.6.2p5), then `rest`, the expression that uses the
  type: `size`, an rvalue of promoted integer type whose value must be
  positive (otherwise the behaviour is undefined), is stored, converted to
  `size_t`, in the hidden object `bound` (a `size_t` local of an enclosing
  block), and the value of `rest` (whose type and category the node has)
  is the result. The evaluation of `size` and the store are sequenced
  before `rest`, as the left operand of a `comma` is; unlike a statement
  expression, the node is an ordinary subexpression of the enclosing
  expression (6.5p2, p3): nothing else in it is sequenced with respect to
  `size` (`docs/AST.md`, *Variably modified types*). -/
  | vlaBoundExpr (bound : String) (size rest : Expr)
  /-- A conversion of `e` to the node's type. `fromCast` says whether it is
  the conversion of a cast expression (C11 6.5.4) as written, `(T)e`: each
  cast expression is exactly one conversion node with `fromCast` (an
  identity `conv cast` when it needs no conversion, see `ConvKind.cast`), of
  a kind a cast performs (`ConvKind.castable`); the conversions of the
  operand (lvalue conversion, decay) and every implicit conversion have it
  false. `fenvAccess`: the conversion is a floating-point operation in the
  scope of `#pragma STDC FENV_ACCESS ON` (`docs/AST.md`, *The floating-point
  environment*), as for `arith`. `replaced`: empty, except on a
  `pointerToPointer` conversion of a static initialiser that the frontend
  folded from an address converted to an integer and back
  (`(F)(unsigned long)impl`, `(int *)((long)a + 4)`), where it lists the
  kinds of the source's conversions this one stands for, in source order:
  `pointerToInt`, the conversions between integers on the way, then
  `intToPointer` (`docs/AST.md`, *Static and thread storage*). -/
  | conv (kind : ConvKind) (e : Expr) (fromCast : Bool) (fenvAccess : Bool) (replaced : List ConvKind)
  /-- `-e` or `~e` in `kind`. A negation is exact and raises no floating-point
  exception, so it is never in FENV_ACCESS scope. -/
  | unary (op : UnaryArith) (kind : ArithKind) (e : Expr)
  /-- `!e`: the operand is compared with 0; the result has type `int`. -/
  | logNot (e : Expr)
  /-- Arithmetic on operands already converted to a common type. For shifts,
  the left operand has the promoted type and the right operand its own
  promoted type. `fenvAccess`: a floating `kind` in the scope of `#pragma
  STDC FENV_ACCESS ON` (C11 7.6.1): the operation rounds in the dynamic
  rounding mode and raises the exception flags it raises, and is neither
  constant-folded nor moved across other such operations or calls. Only
  floating-point operations have it. -/
  | arith (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr) (fenvAccess : Bool)
  /-- Comparison; the result has type `int`. `fenvAccess` as for `arith`. -/
  | cmp (op : CmpOp) (kind : CmpKind) (lhs rhs : Expr) (fenvAccess : Bool)
  /-- Pointer plus or minus an integer, scaling by `elemSize` bytes. -/
  | ptrAdd (ptr idx : Expr) (elemSize : Nat) (subtract : Bool)
  /-- Pointer minus pointer, divided by `elemSize`; type `ptrdiff_t`. -/
  | ptrDiff (lhs rhs : Expr) (elemSize : Nat)
  /-- `ptrAdd` on a pointer to a variable length array type: the element
  size is the value of `elemSize`, a `size_t` rvalue computed from the
  saved bounds (`docs/AST.md`, *Variably modified types*). -/
  | vmPtrAdd (ptr idx : Expr) (elemSize : Expr) (subtract : Bool)
  /-- `ptrDiff` of pointers to a variable length array type, with the
  element size as for `vmPtrAdd`. -/
  | vmPtrDiff (lhs rhs : Expr) (elemSize : Expr)
  | logAnd (lhs rhs : Expr)
  | logOr (lhs rhs : Expr)
  | cond (c t e : Expr)
  | comma (lhs rhs : Expr)
  /-- `*e`: an lvalue (or function designator) of the pointee type.
  `subscript`: the node is a subscript `E1[E2]` (C11 6.5.2.1), whose
  operand is the `ptrAdd` or `vmPtrAdd` of the pointer and the index,
  rather than an explicit unary `*`. -/
  | deref (e : Expr) (subscript : Bool)
  /-- `&e`. -/
  | addrOf (e : Expr)
  /-- GNU `&&label` (GCC manual, *Labels as Values*): the address of the
  label `label` of the function whose symbol is `function`, an rvalue of
  type `void *` (unqualified). In a function body, the function is the
  enclosing one and the label one of its body's, outside any statement
  expression; in the initialiser of an object with static storage
  duration (a block-scope `static` object, lifted), a function the program
  defines, with that label. The only use of the value the AST gives a
  meaning to is a `computedGoto` in that function. -/
  | labelAddr (function : String) (label : String)
  /-- A non-bit-field member of a structure or union lvalue (or rvalue). -/
  | member (e : Expr) (composite : CompositeId) (index : Nat)
  /-- A bit-field member: an lvalue whose layout is that of member `index`
  of the composite. Reading it (lvalue conversion) is a bit-field read;
  assigning to it is a bit-field write. -/
  | bitField (e : Expr) (composite : CompositeId) (index : Nat)
  /-- GNU `__real__ e` (`imag = false`) or `__imag__ e` (`imag = true`) of
  an operand of complex, non-atomic type: the real or imaginary part, of the
  corresponding real type with the operand's qualifiers. An lvalue (the
  part's object: the real part at offset 0, the imaginary part after it,
  C11 6.2.5p13) when the operand is an lvalue, else an rvalue. -/
  | complexPart (imag : Bool) (e : Expr)
  /-- Simple assignment; the right operand is already converted to the
  unqualified type of the left. The value is the stored value. -/
  | assign (lhs rhs : Expr)
  /-- `lhs op= rhs`. The value of `lhs` is converted to `computeType` with
  `toCompute`, combined with `rhs` (already converted), and the result
  converted back to the type of `lhs` with `fromCompute`. `fenvAccess`, for
  a floating `kind`, as for `arith`: it covers the operation and both
  conversions. -/
  | compoundAssign (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr)
    (computeType : QualType) (toCompute fromCompute : ConvKind) (fenvAccess : Bool)
  /-- `lhs op= n` on a pointer, scaling by `elemSize`. -/
  | ptrCompoundAssign (lhs idx : Expr) (elemSize : Nat) (subtract : Bool)
  /-- `lhs += ptr` on an integer lvalue and a pointer, which C11
  6.5.16.2p1 does not allow and GCC accepts (with `-fpermissive` here):
  `ptr` plus the value of `lhs` as the index, scaled by `elemSize` (pointer
  arithmetic, 6.5.6p8), converted back to the type of `lhs` with
  `fromCompute` (`pointerToInt`, or `toBool` for `_Bool`). The value is the
  stored value; `lhs` is evaluated once, and the operands are unsequenced,
  as in `compoundAssign`. -/
  | intPtrAddAssign (lhs ptr : Expr) (elemSize : Nat) (fromCompute : ConvKind)
  /-- `++`/`--`, prefix or postfix, on an arithmetic lvalue: computed in
  `kind` on the promoted value, and converted back. `fenvAccess`, for a
  floating `kind`, as for `compoundAssign`. -/
  | incDec (pre inc : Bool) (lhs : Expr) (kind : ArithKind) (computeType : QualType)
    (fenvAccess : Bool)
  /-- `++`/`--` on a pointer lvalue. -/
  | ptrIncDec (pre inc : Bool) (lhs : Expr) (elemSize : Nat)
  /-- `lhs += idx` or `lhs -= idx` (`subtract`) on a pointer to a variable
  length array type: as `ptrCompoundAssign`, scaled by the value of
  `elemSize`, as for `vmPtrAdd`. One read-modify-write of `lhs`, which is
  evaluated once (C11 6.5.16.2p3); `elemSize`, which reads the saved bounds,
  is unsequenced with the operands, as they are with each other. -/
  | vmPtrCompoundAssign (lhs idx : Expr) (elemSize : Expr) (subtract : Bool)
  /-- `++`/`--`, prefix or postfix, on a pointer to a variable length array
  type: as `ptrIncDec`, scaled by the value of `elemSize`, as for
  `vmPtrAdd`. One read-modify-write of `lhs` (6.5.2.4p2, 6.5.3.1p2). -/
  | vmPtrIncDec (pre inc : Bool) (lhs : Expr) (elemSize : Expr)
  /-- A call. `fnType` is the callee's function type; arguments are
  converted to the parameter types, and arguments from position
  `fnType.params.length` on are variadic, already default-promoted.
  `generated` marks a call the builtin lowering made, on the program's
  behalf, of one of the generic `libatomic` helpers (`generatedHelpers`:
  `__atomic_load`, `__atomic_store`, `__atomic_exchange`,
  `__atomic_compare_exchange`), as opposed to one the program writes, even
  of the same symbol (docs/AST.md, *Calls the lowering generates*; #228).
  It has no effect on the meaning of the call. -/
  | call (fn : Expr) (args : Array Expr) (fnType : FunType) (generated : Bool)
  /-- A builtin, applied to its arguments. `name` is the callee as
  written (`__builtin_clzl` and `__builtin_clzll` are both `clz 64` on
  LP64 targets); for an `embedder` builtin, the name of its declaration.
  `fenvAccess`, for `sqrt` and `elementwise`, as for `arith`. -/
  | builtin (b : Builtin) (args : Array Expr) (name : String) (fenvAccess : Bool)
  /-- `__builtin_va_arg(ap, T)`: `ap` is a pointer to the `va_list`
  structure, as for `Builtin.vaStart`; the node's type is `T`. -/
  | vaArg (ap : Expr)
  /-- A compound literal at block scope: the automatic object `name` of
  the enclosing function (whose lifetime is the enclosing block), initialised
  by `init` each time the literal is evaluated; an lvalue. A file-scope
  compound literal is a `var` naming a static object instead. -/
  | compoundLit (name : String) (init : Array InitStep)
  /-- A GNU statement expression `({ ... })`: the block's statements, then
  `value`, the last expression statement, whose value is the result (absent
  when the result has type `void`). `locals` are the objects whose
  lifetime the block bounds. -/
  | stmtExpr (locals : Array String) (body : Array Stmt) (value : Option Expr)
  /-- An atomic load (C11 7.17.7.2) with `order`, of the object `obj`
  designates: an lvalue of an atomic or non-atomic complete object type that
  is lock-free on the target. An rvalue of the object's non-atomic,
  unqualified type. The lvalue conversion of an `_Atomic` object is this node
  with `seqCst` (6.3.2.1p2). With `buffer` (GCC's generic `__atomic_load`,
  which copies bytes), the node is the right operand of an assignment
  `*r = atomicLoad obj order true` whose left operand is the result buffer:
  the object's bytes are copied into it, not its value. -/
  | atomicLoad (obj : Expr) (order : MemOrder) (buffer : Bool)
  /-- An atomic store (7.17.7.1) of `val`, an rvalue of the object's
  non-atomic type. Of type `void` (`atomic_store`, `__atomic_store_n`), or,
  for assignment to an `_Atomic` object (`seqCst`, 6.5.16.1), of the
  object's non-atomic type, with the stored value as its value. With
  `buffer` (GCC's generic `__atomic_store`), `val` is the lvalue conversion
  of a buffer of the object's non-atomic type, whose bytes are stored, not
  read as a value; without it (`__atomic_store_n`, `__c11_atomic_store`,
  assignment), `val` is a value passed as a function argument is. -/
  | atomicStore (obj val : Expr) (order : MemOrder) (buffer : Bool)
  /-- An atomic exchange (7.17.7.3): stores `val` and yields the old value.
  With `buffer` (GCC's generic `__atomic_exchange`), `val` is as for
  `atomicStore`, and the node is the right operand of an assignment to the
  result buffer, which receives the old bytes (as for `atomicLoad`). -/
  | atomicExchange (obj val : Expr) (order : MemOrder) (buffer : Bool)
  /-- An atomic read-modify-write (7.17.7.5, 6.5.16.2p3, 6.5.2.4p2): the
  new value is `op` applied to the old value and `val`; the result is the
  old value when `fetchOld` (`atomic_fetch_add`, postfix `++`), else the new
  value (compound assignment, prefix `++`, `__atomic_add_fetch`). -/
  | atomicRMW (op : AtomicRMWOp) (obj val : Expr) (fetchOld : Bool) (order : MemOrder)
  /-- An atomic compare-exchange (7.17.7.4): compares the object with the
  value of `expected`, an lvalue of the object's non-atomic type; if equal,
  stores `desired` (an rvalue of that type) with order `success`; if not,
  the observed value is written back to `expected`, and the object is
  accessed with order `failure`. `weak` may fail spuriously. The result
  (`_Bool`) says whether the exchange happened. With `buffer` (GCC's
  generic `__atomic_compare_exchange`), `desired` is the lvalue conversion
  of a buffer, whose bytes are stored, as for `atomicStore`. With
  `writeBack` (`__sync_val_compare_and_swap`), the observed value is also
  written to `expected` when the exchange happens, so that `expected`
  holds the object's old value, with its own provenance, either way; only
  without `buffer`, on an object of integer or pointer type. -/
  | atomicCompareExchange (obj expected desired : Expr) (weak : Bool) (success failure : MemOrder)
      (buffer writeBack : Bool)
  /-- `atomic_thread_fence` (7.17.4.1); of type `void`. -/
  | atomicFence (order : MemOrder)
  /-- `atomic_signal_fence` (7.17.4.2): a fence between a thread and a
  signal handler in it; of type `void`. -/
  | atomicSignalFence (order : MemOrder)
  deriving Repr, BEq

/-- One initialisation of an automatic object. The steps of an
initialiser are in initialiser-list order (C11 6.7.9p19), and are
performed in that order (`docs/AST.md`, *Initialisers*). -/
inductive InitStep where
  /-- Store `value`, already converted to the subobject's unqualified type,
  into the subobject at `path`. A path ending in a bit-field member is a
  bit-field write. -/
  | store (path : Array SubobjectStep) (value : Expr)
  /-- Zero-initialise the subobject at `path` (C11 6.7.9p10): every scalar
  in it becomes zero; the first named member of a union is the one
  initialised. -/
  | zero (path : Array SubobjectStep)
  /-- Copy a string literal's code units into the array at `path` (C11
  6.7.9p14), `count` of them, followed by zeros up to the array's length. -/
  | string (path : Array SubobjectStep) (units : Array Nat) (count : Nat)
  deriving Repr, BEq

inductive Stmt where
  | expr (e : Expr)
  /-- The declaration point of the automatic object `name` (C11 6.8p3):
  each time it is reached, the steps initialise the object, or, with no
  steps (a declaration without an initialiser; an initialiser always has a
  step), the object's value becomes indeterminate (6.7.9p10). A jump past
  this statement into the object's scope leaves the object's value as it
  was (indeterminate on entry to its block). A variable length array has
  none (its `vlaAlloc` is its declaration point), nor does a block-scope
  `static` object. -/
  | init (name : String) (steps : Array InitStep)
  /-- A compound statement. `locals` are the automatic objects whose
  lifetime it bounds (C11 6.2.4p6): they come into existence on entry, and
  end on every exit. -/
  | block (locals : Array String) (body : Array Stmt)
  /-- `if (c) t else e`; the condition is a scalar rvalue compared with 0. -/
  | ite (c : Expr) (t e : Stmt)
  | while (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  /-- `for (; cond; step) body`. A `for` with a first clause (`init` other
  than `none`) is the last statement of a block, or the last before the
  block's final `vlaFree`, and the block's statements before it are the
  first clause's: the block is the loop's own (C11 6.8.5p5), holding the
  clause, then the loop. `init` does not change what the statement does. -/
  | «for» (cond : Option Expr) (step : Option Expr) (body : Stmt) (init : ForInit)
  /-- `switch (e) body`: `e` is the promoted controlling expression; the
  `case` labels inside `body` (outside nested `switch`es) are its cases. -/
  | switch (e : Expr) (body : Stmt)
  /-- `case lo: s`, or the GNU range `case lo ... hi: s`; the values are
  already converted to the promoted type of the controlling expression. -/
  | case (lo hi : Int) (s : Stmt)
  | default (s : Stmt)
  | label (name : String) (s : Stmt)
  | goto (name : String)
  /-- GNU `goto *target;` (GCC manual, *Labels as Values*): `target` is an
  rvalue of type `void *` (unqualified); control goes to the label of the
  current function whose address (`labelAddr`) it is, taken in any
  activation of the function, continuing in the current one. Any other
  value is undefined: a label of another function, or an address that is
  not a label's. A function with a computed
  goto has no variably modified declarations (`docs/AST.md`, *Labels as
  values*). -/
  | computedGoto (target : Expr)
  | «break»
  | «continue»
  /-- `return`, with the value converted to the return type. -/
  | ret (e : Option Expr)
  | null
  /-- The evaluation of the size expression of a variable length array
  declarator, when the declaration is reached (C11 6.7.6.2p5): `size` is an
  rvalue of promoted integer type whose value must be positive (otherwise
  the behaviour is undefined); it is stored, converted to `size_t`, in the
  hidden object `bound`, a `size_t` local of an enclosing block. The scope
  of the variably modified declaration begins here, for the jump rules. -/
  | vlaBound (bound : String) (size : Expr)
  /-- The allocation of the variable length array object `name` (a local of
  the function that no block lists): `size` bytes, a `size_t` rvalue
  computed from the saved bounds, aligned to `align`. Its lifetime begins
  here and ends when its scope is left (6.2.4p7): at the `vlaFree` ending
  its block, or at a `vlaExit` that jumps out. -/
  | vlaAlloc (name : String) (size : Expr) (align : Nat)
  /-- The end of a block (or statement expression) that allocated the
  variable length arrays `names` (innermost first): it frees them. It is the
  last statement of the block. -/
  | vlaFree (names : Array String)
  /-- A jump (`goto`, `break`, `continue` or `return`) out of the scope of
  the variable length arrays `names` (innermost first), which it frees after
  evaluating a returned value and before transferring control. -/
  | vlaExit (names : Array String) (jump : Stmt)
  /-- The declaration of the automatic object `name` (a local of an
  enclosing block) of a variably modified type that is not a variable
  length array, such as a pointer to one: the scope of the declaration
  begins here, for the jump rules (6.8.6.1p1). It does nothing when
  executed. -/
  | vmDecl (name : String)
  /-- The declaration of the block-scope `static` object `symbol` (a global
  of no linkage, lifted from the block) of the variably modified type
  `type`, which is not a variable length array: `type` is the object's type
  as declared, with the bounds set in scope (before this statement), and is
  compatible with the global's type, which has none. The scope of the
  declaration begins here, for the jump rules (6.8.6.1p1). It does nothing
  when executed. -/
  | vmStatic (symbol : String) (type : QualType)
  /-- An `asm` statement (GNU extension). `outputs[i]` is the lvalue of
  output operand `info.outputs[i]`, and `inputs[i]` the expression of input
  operand `info.inputs[i]`: an lvalue for a memory-only constraint (the
  object itself is the operand), otherwise an rvalue. Operands are numbered
  outputs first, then inputs. -/
  | asm (info : AsmInfo) (outputs inputs : Array Expr)
  /-- A `#pragma` (or `_Pragma`) among the statements of a body, where it
  was written. It does nothing when executed; a pragma the frontend gives
  a meaning to has its effect in the program already. -/
  | pragma (directive : Pragma)
  deriving Repr, BEq

end

instance : Inhabited ExprNode := ⟨.intConst 0⟩
instance : Inhabited Expr := ⟨.mk default default .rvalue default⟩
instance : Inhabited Stmt := ⟨.null⟩
instance : Inhabited InitStep := ⟨.zero #[]⟩

namespace Expr
def node : Expr → ExprNode | .mk n _ _ _ => n
def ty : Expr → QualType | .mk _ t _ _ => t
def cat : Expr → ValueCat | .mk _ _ c _ => c
def loc : Expr → SrcPos | .mk _ _ _ l => l

/-- A node is smaller than its expression: functions that recurse through
`e.node` into subexpressions terminate. -/
theorem sizeOf_node_lt (e : Expr) : sizeOf e.node < sizeOf e := by
  cases e; simp only [node, Expr.mk.sizeOf_spec]; omega

/-- Whether a call argument is converted into a transparent union
(`ConvKind.toTransparentUnion`). -/
def isTransparentArg : Expr → Bool
  | .mk (.conv .toTransparentUnion _ _ _ _) _ _ _ => true
  | _ => false

/-- What a call argument passes: for one converted into a transparent union
(`ConvKind.toTransparentUnion`), the operand of the conversion, which is
part of the call; otherwise the argument. -/
def argOperand : Expr → Expr
  | .mk (.conv .toTransparentUnion x _ _ _) _ _ _ => x
  | a => a

/-- Whether a call argument is `__builtin_va_arg_pack()` (`Builtin.vaArgPack`),
which passes the variadic arguments of the enclosing function's call. -/
def isVaArgPack : Expr → Bool
  | .mk (.builtin .vaArgPack _ _ _) _ _ _ => true
  | _ => false

/-- The arguments of a call that are values: all of them but a last
`__builtin_va_arg_pack()` (`isVaArgPack`). -/
def passedArgs (args : Array Expr) : Array Expr :=
  if (args.back?.map isVaArgPack).getD false then args.pop else args

/-- Whether evaluating `e` certainly has no side effect (C11 5.1.2.3p2): no
assignment, increment, call, `va_arg`, volatile access, compound literal or
statement expression, and only builtins that have none (the bit builtins,
`complex`, `overflowP`, `vaArgPackLen`, and `objectSize`, whose operand is
not evaluated). Such an expression can be left unevaluated where only its
side effects would be: the third operand of `overflowP`. Undefined
behaviour (a read of an indeterminate value, a null dereference) does not
count. -/
def effectFree (e : Expr) : Bool :=
  !e.ty.quals.volatile &&
  match _h : e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => true
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x => effectFree x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => effectFree a && effectFree b
  | .cond c a b => effectFree c && effectFree a && effectFree b
  | .builtin b args _ _ =>
    match b with
    | .objectSize .. => true
    | .bswap _ | .clz _ | .ctz _ | .popcount _ | .complex | .overflowP .. | .vaArgPackLen =>
      args.attach.all fun ⟨x, _⟩ => effectFree x
    | _ => false
  | _ => false
termination_by SizeOf.sizeOf e
decreasing_by
  all_goals
    have := sizeOf_node_lt e
    rw [_h] at this
    simp at this
    first | omega | (have := Array.sizeOf_lt_of_mem (by assumption); omega)

/-- Whether a pointer constant is an address without pointer arithmetic:
reached through conversions, `&`, `*`, members and conditionals only. GCC
treats such an operand as an immediate even at `-O0` when its constraint
also allows registers, which the clobbers take (`"ai"(&g)` with `eax`
clobbered), but computes `&a[1]` printed as `&*(a + 1)` into a register. -/
def plainAddress : Expr → Bool
  | .mk (.ptrAdd ..) _ _ _ => false
  | .mk (.conv _ x _ _ _) _ _ _ | .mk (.addrOf x) _ _ _ | .mk (.deref x _) _ _ _
  | .mk (.member x _ _) _ _ _ | .mk (.complexPart _ x) _ _ _ => plainAddress x
  | .mk (.cond c a b) _ _ _ => plainAddress c && plainAddress a && plainAddress b
  | _ => true
end Expr

mutual
/-- Whether an expression names a local `n` with `P n` anywhere in it
(statement expressions and compound literals included). -/
def Expr.namesLocal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ => ExprNode.namesLocal P n
def ExprNode.namesLocal (P : String → Bool) : ExprNode → Bool
  | .var (.local n) => P n
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.namesLocal P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.namesLocal P a || Expr.namesLocal P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.namesLocal P a || Expr.namesLocal P b || Expr.namesLocal P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.namesLocal P a || Expr.namesLocal P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.namesLocal P a || Expr.namesLocal P b || Expr.namesLocal P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ _ => Expr.namesLocal P f || Expr.namesLocalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesLocalL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.namesLocalL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesLocalL P body || Expr.namesLocalO P v
def Expr.namesLocalO (P : String → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.namesLocal P e
def Expr.namesLocalL (P : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.namesLocal P e || Expr.namesLocalL P es
def InitStep.namesLocalL (P : String → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.namesLocal P v || InitStep.namesLocalL P ss
  | _ :: ss => InitStep.namesLocalL P ss
def Stmt.namesLocal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesLocal P e
  | .init _ ⟨steps⟩ => InitStep.namesLocalL P steps
  | .block _ ⟨body⟩ => Stmt.namesLocalL P body
  | .ite c a b => Expr.namesLocal P c || Stmt.namesLocal P a || Stmt.namesLocal P b
  | .while c s | .switch c s => Expr.namesLocal P c || Stmt.namesLocal P s
  | .doWhile s c => Stmt.namesLocal P s || Expr.namesLocal P c
  | .for c st s _ => Expr.namesLocalO P c || Expr.namesLocalO P st || Stmt.namesLocal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesLocal P s
  | .ret e => Expr.namesLocalO P e
  | .computedGoto e => Expr.namesLocal P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.namesLocal P e
  | .vlaExit _ j => Stmt.namesLocal P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesLocalL P outs || Expr.namesLocalL P ins
def Stmt.namesLocalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesLocal P s || Stmt.namesLocalL P ss
end

mutual
/-- Whether an expression names an object or function of static storage
(`var (global n)`) with `P n` anywhere in it (statement expressions and
compound literals included). -/
def Expr.namesGlobal (P : String → Bool) : Expr → Bool
  | .mk n _ _ _ => ExprNode.namesGlobal P n
def ExprNode.namesGlobal (P : String → Bool) : ExprNode → Bool
  | .var (.global n _) => P n
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.namesGlobal P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.namesGlobal P a || Expr.namesGlobal P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.namesGlobal P a || Expr.namesGlobal P b || Expr.namesGlobal P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.namesGlobal P a || Expr.namesGlobal P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.namesGlobal P a || Expr.namesGlobal P b || Expr.namesGlobal P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ _ => Expr.namesGlobal P f || Expr.namesGlobalL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.namesGlobalL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.namesGlobalL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.namesGlobalL P body || Expr.namesGlobalO P v
def Expr.namesGlobalO (P : String → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.namesGlobal P e
def Expr.namesGlobalL (P : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.namesGlobal P e || Expr.namesGlobalL P es
def InitStep.namesGlobalL (P : String → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.namesGlobal P v || InitStep.namesGlobalL P ss
  | _ :: ss => InitStep.namesGlobalL P ss
def Stmt.namesGlobal (P : String → Bool) : Stmt → Bool
  | .expr e => Expr.namesGlobal P e
  | .init _ ⟨steps⟩ => InitStep.namesGlobalL P steps
  | .block _ ⟨body⟩ => Stmt.namesGlobalL P body
  | .ite c a b => Expr.namesGlobal P c || Stmt.namesGlobal P a || Stmt.namesGlobal P b
  | .while c s | .switch c s => Expr.namesGlobal P c || Stmt.namesGlobal P s
  | .doWhile s c => Stmt.namesGlobal P s || Expr.namesGlobal P c
  | .for c st s _ => Expr.namesGlobalO P c || Expr.namesGlobalO P st || Stmt.namesGlobal P s
  | .case _ _ s | .default s | .label _ s => Stmt.namesGlobal P s
  | .ret e => Expr.namesGlobalO P e
  | .computedGoto e => Expr.namesGlobal P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.namesGlobal P e
  | .vlaExit _ j => Stmt.namesGlobal P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.namesGlobalL P outs || Expr.namesGlobalL P ins
def Stmt.namesGlobalL (P : String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.namesGlobal P s || Stmt.namesGlobalL P ss
end

mutual
/-- Whether `e` takes the address of a label `l` of a function `f`
(`ExprNode.labelAddr`) with `P f l`, anywhere in it. -/
def Expr.takesLabel (P : String → String → Bool) : Expr → Bool
  | .mk n _ _ _ => ExprNode.takesLabel P n
def ExprNode.takesLabel (P : String → String → Bool) : ExprNode → Bool
  | .labelAddr f l => P f l
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    Expr.takesLabel P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    Expr.takesLabel P a || Expr.takesLabel P b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c =>
    Expr.takesLabel P a || Expr.takesLabel P b || Expr.takesLabel P c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.takesLabel P a || Expr.takesLabel P b
  | .vmPtrCompoundAssign a b c _ =>
    Expr.takesLabel P a || Expr.takesLabel P b || Expr.takesLabel P c
  | .atomicFence _ | .atomicSignalFence _ => false
  | .call f ⟨args⟩ _ _ => Expr.takesLabel P f || Expr.takesLabelL P args
  | .builtin _ ⟨args⟩ _ _ => Expr.takesLabelL P args
  | .compoundLit _ ⟨steps⟩ => InitStep.takesLabelL P steps
  | .stmtExpr _ ⟨body⟩ v => Stmt.takesLabelL P body || Expr.takesLabelO P v
def Expr.takesLabelO (P : String → String → Bool) : Option Expr → Bool
  | none => false
  | some e => Expr.takesLabel P e
def Expr.takesLabelL (P : String → String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.takesLabel P e || Expr.takesLabelL P es
def InitStep.takesLabelL (P : String → String → Bool) : List InitStep → Bool
  | [] => false
  | .store _ v :: ss => Expr.takesLabel P v || InitStep.takesLabelL P ss
  | _ :: ss => InitStep.takesLabelL P ss
def Stmt.takesLabel (P : String → String → Bool) : Stmt → Bool
  | .expr e => Expr.takesLabel P e
  | .init _ ⟨steps⟩ => InitStep.takesLabelL P steps
  | .block _ ⟨body⟩ => Stmt.takesLabelL P body
  | .ite c a b => Expr.takesLabel P c || Stmt.takesLabel P a || Stmt.takesLabel P b
  | .while c s | .switch c s => Expr.takesLabel P c || Stmt.takesLabel P s
  | .doWhile s c => Stmt.takesLabel P s || Expr.takesLabel P c
  | .for c st s _ => Expr.takesLabelO P c || Expr.takesLabelO P st || Stmt.takesLabel P s
  | .case _ _ s | .default s | .label _ s => Stmt.takesLabel P s
  | .ret e => Expr.takesLabelO P e
  | .computedGoto e => Expr.takesLabel P e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.takesLabel P e
  | .vlaExit _ j => Stmt.takesLabel P j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => Expr.takesLabelL P outs || Expr.takesLabelL P ins
def Stmt.takesLabelL (P : String → String → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.takesLabel P s || Stmt.takesLabelL P ss
end

/-! ## Traversal -/

mutual
/-- Fold `f` over every expression and `g` over every statement in `e`,
outermost first. -/
@[specialize] partial def foldE {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (e : Expr) : σ :=
  let acc := f acc e
  let r := foldE f g
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => r acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    r (r acc a) b
  | .cond x a b | .vmPtrAdd x a b _ | .vmPtrDiff x a b | .vmPtrCompoundAssign x a b _ => r (r (r acc x) a) b
  | .call fn args _ _ => args.foldl r (r acc fn)
  | .builtin _ args _ _ => args.foldl r acc
  | .compoundLit _ steps => steps.foldl (foldI f g) acc
  | .stmtExpr _ body v =>
    let acc := body.foldl (foldS f g) acc
    match v with
    | some v => r acc v
    | none => acc
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .atomicLoad x _ _ => r acc x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => r (r acc a) b
  | .atomicCompareExchange a b d .. => r (r (r acc a) b) d

@[specialize] partial def foldI {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) : InitStep → σ
  | .store _ v => foldE f g acc v
  | _ => acc

@[specialize] partial def foldS {σ : Type} (f : σ → Expr → σ) (g : σ → Stmt → σ) (acc : σ) (s : Stmt) : σ :=
  let acc := g acc s
  let e := foldE f g
  let st := foldS f g
  match s with
  | .expr x => e acc x
  | .init _ steps => steps.foldl (foldI f g) acc
  | .block _ body => body.foldl st acc
  | .ite c t el => st (st (e acc c) t) el
  | .while c b | .doWhile b c => st (e acc c) b
  | .for c step b _ =>
    let acc := match c with
      | some c => e acc c
      | none => acc
    let acc := match step with
      | some x => e acc x
      | none => acc
    st acc b
  | .switch x b => st (e acc x) b
  | .case _ _ b | .default b | .label _ b | .vlaExit _ b => st acc b
  | .ret (some x) | .vlaBound _ x | .vlaAlloc _ x _ | .computedGoto x => e acc x
  | .asm _ outs ins => ins.foldl e (outs.foldl e acc)
  | _ => acc
end

end LeanCFrontend.Ast
