/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Types
import LeanCFrontend.Diagnostic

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
  /-- An explicit arithmetic conversion by a cast (6.5.4). -/
  | cast
  /-- A cast to `void`: the value is discarded (6.3.2.2). -/
  | toVoid
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The arithmetic an operator is performed in. -/
inductive ArithKind where
  /-- Two's-complement signed integer arithmetic of the given width, where
  overflow is undefined. -/
  | signed (width : Nat)
  /-- Unsigned integer arithmetic modulo 2^width. -/
  | unsigned (width : Nat)
  | float
  | double
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- How a comparison compares. -/
inductive CmpKind where
  | signed (width : Nat)
  | unsigned (width : Nat)
  | float
  | double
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
  /-- An object or function with static or thread storage, by symbol. -/
  | global (symbol : String)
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
  loc : SrcPos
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
  /-- `__builtin_fabs` on `double`. -/
  | fabs
  /-- `__builtin_sqrt` on `double`. -/
  | sqrt
  /-- `__builtin_memcpy(dst, src, n)`, with `void *`, `const void *` and
  `size_t` operands; the value is `dst`. -/
  | memcpy
  /-- `__builtin_{add,sub,mul}_overflow(a, b, res)`: `a` and `b` are integer
  values of their own (promoted) types, and `res` points to a non-`_Bool`,
  non-enum integer type. The infinitely precise result is wrapped into
  `*res`; the value (of type `_Bool`) says whether it did not fit. -/
  | overflow (op : OverflowOp)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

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
  /-- A floating constant: the bit pattern of the node's floating type. -/
  | floatConst (bits : Nat)
  /-- A string literal: the anonymous read-only array object `symbol`. -/
  | stringLit (symbol : String)
  | conv (kind : ConvKind) (e : Expr)
  | unary (op : UnaryArith) (kind : ArithKind) (e : Expr)
  /-- `!e`: the operand is compared with 0; the result has type `int`. -/
  | logNot (e : Expr)
  /-- Arithmetic on operands already converted to a common type. For shifts,
  the left operand has the promoted type and the right operand its own
  promoted type. -/
  | arith (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr)
  /-- Comparison; the result has type `int`. -/
  | cmp (op : CmpOp) (kind : CmpKind) (lhs rhs : Expr)
  /-- Pointer plus or minus an integer, scaling by `elemSize` bytes. -/
  | ptrAdd (ptr idx : Expr) (elemSize : Nat) (subtract : Bool)
  /-- Pointer minus pointer, divided by `elemSize`; type `ptrdiff_t`. -/
  | ptrDiff (lhs rhs : Expr) (elemSize : Nat)
  | logAnd (lhs rhs : Expr)
  | logOr (lhs rhs : Expr)
  | cond (c t e : Expr)
  | comma (lhs rhs : Expr)
  /-- `*e`: an lvalue (or function designator) of the pointee type. -/
  | deref (e : Expr)
  /-- `&e`. -/
  | addrOf (e : Expr)
  /-- A non-bit-field member of a structure or union lvalue (or rvalue). -/
  | member (e : Expr) (composite : CompositeId) (index : Nat)
  /-- A bit-field member: an lvalue whose layout is that of member `index`
  of the composite. Reading it (lvalue conversion) is a bit-field read;
  assigning to it is a bit-field write. -/
  | bitField (e : Expr) (composite : CompositeId) (index : Nat)
  /-- Simple assignment; the right operand is already converted to the
  unqualified type of the left. The value is the stored value. -/
  | assign (lhs rhs : Expr)
  /-- `lhs op= rhs`. The value of `lhs` is converted to `computeType` with
  `toCompute`, combined with `rhs` (already converted), and the result
  converted back to the type of `lhs` with `fromCompute`. -/
  | compoundAssign (op : ArithOp) (kind : ArithKind) (lhs rhs : Expr)
    (computeType : QualType) (toCompute fromCompute : ConvKind)
  /-- `lhs op= n` on a pointer, scaling by `elemSize`. -/
  | ptrCompoundAssign (lhs idx : Expr) (elemSize : Nat) (subtract : Bool)
  /-- `++`/`--`, prefix or postfix, on an arithmetic lvalue: computed in
  `kind` on the promoted value, and converted back. -/
  | incDec (pre inc : Bool) (lhs : Expr) (kind : ArithKind) (computeType : QualType)
  /-- `++`/`--` on a pointer lvalue. -/
  | ptrIncDec (pre inc : Bool) (lhs : Expr) (elemSize : Nat)
  /-- A call. `fnType` is the callee's function type; arguments are
  converted to the parameter types, and arguments from position
  `fnType.params.length` on are variadic, already default-promoted. -/
  | call (fn : Expr) (args : Array Expr) (fnType : FunType)
  /-- A builtin, applied to its arguments. -/
  | builtin (b : Builtin) (args : Array Expr)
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
  deriving Repr, BEq

/-- One initialisation of an automatic object, in layout order. -/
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
  /-- The initialisation of the automatic object `name`, at the point of its
  declaration (C11 6.8p3). A jump past this statement into the object's
  scope leaves the object's value indeterminate. -/
  | init (name : String) (steps : Array InitStep)
  /-- A compound statement. `locals` are the automatic objects whose
  lifetime it bounds (C11 6.2.4p6): they come into existence on entry, and
  end on every exit. -/
  | block (locals : Array String) (body : Array Stmt)
  /-- `if (c) t else e`; the condition is a scalar rvalue compared with 0. -/
  | ite (c : Expr) (t e : Stmt)
  | while (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  /-- `for (; cond; step) body`; a `for` with an initialisation is a block
  holding the initialisation and then the loop. -/
  | «for» (cond : Option Expr) (step : Option Expr) (body : Stmt)
  /-- `switch (e) body`: `e` is the promoted controlling expression; the
  `case` labels inside `body` (outside nested `switch`es) are its cases. -/
  | switch (e : Expr) (body : Stmt)
  /-- `case lo: s`, or the GNU range `case lo ... hi: s`; the values are
  already converted to the promoted type of the controlling expression. -/
  | case (lo hi : Int) (s : Stmt)
  | default (s : Stmt)
  | label (name : String) (s : Stmt)
  | goto (name : String)
  | «break»
  | «continue»
  /-- `return`, with the value converted to the return type. -/
  | ret (e : Option Expr)
  | null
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
end Expr

end LeanCFrontend.Ast
