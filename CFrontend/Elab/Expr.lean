/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Types

/-!
# Elaboration of expressions

Every node gets its type and value category, every implicit conversion
becomes a `conv` node, and every operator is resolved to a typed form.
`sizeof`, `_Alignof`, `offsetof`, enumeration constants and `_Generic` are
resolved here.

`elabRaw` gives an expression as written, without lvalue conversion or
decay; `elabRValue` applies them, which is what every operand context
except `sizeof`, `_Alignof`, `typeof`, `&`, the left of `.` and the
operands of `++`, `--` and assignment wants.
-/

namespace CFrontend.Elab

open Syntax
open CFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  ExprNode ConvKind ArithKind CmpKind ArithOp CmpOp UnaryArith VarRef ValueCat StringData
  CompositeId EnumId)

abbrev AExpr := Ast.Expr

def mkE (node : ExprNode) (ty : QualType) (cat : ValueCat) (pos : SrcPos) : AExpr :=
  .mk node ty cat pos

def intConstE (v : Int) (k : IntKind) (pos : SrcPos) : AExpr :=
  mkE (.intConst v) (intType k) .rvalue pos

/-! ## Conversions -/

def isBitField (e : AExpr) : Bool :=
  match e.node with
  | .bitField .. => true
  | _ => false

/-- Lvalue conversion and decay (C11 6.3.2.1). -/
def lvalueConv (e : AExpr) : ElabM AExpr := do
  match e.ty.ty with
  | .array elem _ =>
    return mkE (.conv .arrayDecay e) (.ofType (.pointer elem)) .rvalue e.loc
  | .function _ =>
    return mkE (.conv .functionDecay e) (.ofType (.pointer e.ty.unqual)) .rvalue e.loc
  | ty =>
    if e.cat == .lvalue then
      if ty.isLongDouble then
        fail e.loc "unsupported.long-double" "long double values are not supported"
      if !(← isComplete ty) && !ty.isVoid then
        fail e.loc "expr.incomplete" s!"use of a value of incomplete type '{← showType e.ty}'"
      return mkE (.conv .lvalue e) (e.ty.unqual.withWritten e.ty.written) .rvalue e.loc
    else return e

def conv (k : ConvKind) (e : AExpr) (t : QualType) : AExpr :=
  mkE (.conv k e) t .rvalue e.loc

/-- The arithmetic of an arithmetic type (after promotion). -/
def arithKind (t : CType) (pos : SrcPos) : ElabM ArithKind := do
  let s ← get
  match t with
  | .float .float => return .float
  | .float .double => return .double
  | .float .longDouble => fail pos "unsupported.long-double" "long double arithmetic is not supported"
  | _ =>
    match intKindOf? s t with
    | some k => return if s.target.isSigned k then .signed (s.target.intWidth k) else .unsigned (s.target.intWidth k)
    | none => fail pos "expr.type" "arithmetic on a non-arithmetic type"

def cmpKindOf : ArithKind → CmpKind
  | .signed w => .signed w
  | .unsigned w => .unsigned w
  | .float => .float
  | .double => .double

/-- The width of the bit-field an lvalue designates, if it is one. -/
def bitFieldLvalueWidth? (e : AExpr) : ElabM (Option Nat) := do
  match e.node with
  | .bitField _ cid i => return ((← getComposite cid).members[i]?.bind (·.bitField)).map (·.width)
  | _ => return none

/-- The width of the bit-field an rvalue was read from, if it was. -/
def bitFieldWidth? (e : AExpr) : ElabM (Option Nat) := do
  match e.node with
  | .conv .lvalue x => bitFieldLvalueWidth? x
  | _ => return none

/-- The integer promotion of a value of kind `k`, read from a bit-field of
width `w` if `w` is given (C11 6.3.1.1p2): if `int` can represent every
value of the bit-field, `int`; otherwise, if `unsigned int` can, `unsigned
int`. A bit-field wider than `unsigned int` (of a wider declared type) is
not promoted, as for its declared type. -/
def promoteKindW (t : Target) (k : IntKind) (w : Option Nat) : IntKind :=
  match w with
  | none => promoteKind t k
  | some w =>
    let maxVal : Nat := if t.isSigned k then 2 ^ (w - 1) - 1 else 2 ^ w - 1
    if maxVal ≤ t.intMax .int then .int
    else if !t.isSigned k && maxVal ≤ t.intMax .uint then .uint
    else promoteKind t k

/-- The promoted type of an rvalue (its type if it is not an integer). -/
def promotedType (e : AExpr) : ElabM CType := do
  let s ← get
  match intKindOf? s e.ty.ty with
  | some k => return .int (promoteKindW s.target k (← bitFieldWidth? e))
  | none => return e.ty.ty

/-- Integer promotion of an rvalue (C11 6.3.1.1p2), by the width of a
bit-field it was read from. -/
def promote (e : AExpr) : ElabM AExpr := do
  let s ← get
  match intKindOf? s e.ty.ty with
  | some k =>
    let p := promoteKindW s.target k (← bitFieldWidth? e)
    if e.ty.ty.same (.int p) then return e
    return conv .intPromotion e (intType p)
  | none => return e

/-- The common real type of the usual arithmetic conversions (6.3.1.8). -/
def commonType (a b : CType) (pos : SrcPos) : ElabM CType := do
  let s ← get
  match a, b with
  | .float x, .float y =>
    if x == .longDouble || y == .longDouble then return .float .longDouble
    if x == .double || y == .double then return .float .double
    return .float .float
  | .float x, _ => return .float x
  | _, .float y => return .float y
  | _, _ =>
    match intKindOf? s a, intKindOf? s b with
    | some x, some y =>
      return .int (commonIntKind s.target (promoteKind s.target x) (promoteKind s.target y))
    | _, _ => fail pos "expr.type" "invalid operands to a binary operator"

def convTo (k : ConvKind) (e : AExpr) (t : CType) : AExpr :=
  if e.ty.ty.same t then e else conv k e (.ofType t)

/-- Apply the usual arithmetic conversions to two rvalues. -/
def usualArith (a b : AExpr) (pos : SrcPos) : ElabM (AExpr × AExpr × CType) := do
  -- Promote first, so that promotions (by bit-field width too) appear as
  -- their own nodes and decide the common type.
  let a ← promote a
  let b ← promote b
  let t ← commonType a.ty.ty b.ty.ty pos
  return (convTo .usualArith a t, convTo .usualArith b t, t)

/-- The promoted type of the value an lvalue holds, by the width of the
bit-field it designates (for `++`, `--` and compound assignment). -/
def lvaluePromotedType (e : AExpr) : ElabM CType := do
  let s ← get
  match intKindOf? s e.ty.ty with
  | some k => return .int (promoteKindW s.target k (← bitFieldLvalueWidth? e))
  | none => return e.ty.ty

/-- Whether an rvalue is a null pointer constant (C11 6.3.2.3p3). -/
def isNullPointerConstant (e : AExpr) : ElabM Bool := do
  let s ← get
  let isZero (x : AExpr) : Bool :=
    x.ty.ty.isInteger && (match (evalIntConstExpr s x).run false with
      | .ok (0, _) => true
      | _ => false)
  if isZero e then return true
  if e.ty.ty == .nullptr then return true
  match e.node, e.ty.ty with
  | .conv .nullToPointer x, .pointer p => return p.ty.isVoid && p.quals.isNone && isZero x
  | _, _ => return false

/-- Pointees of which one is `void` and the other an object type. -/
def voidAndObject (p q : QualType) : Bool :=
  (p.ty.isVoid && !q.ty.isFunction) || (q.ty.isVoid && !p.ty.isFunction)

/-- Pointees of which one is `void` and the other a function type. -/
def voidAndFunction (p q : QualType) : Bool :=
  (p.ty.isVoid && q.ty.isFunction) || (q.ty.isVoid && p.ty.isFunction)

def isVoidPointer (t : CType) : Bool :=
  match t with
  | .pointer p => p.ty.isVoid
  | _ => false

/-- Convert an rvalue as if by assignment to `target` (C11 6.5.16.1),
reporting constraint violations. `what` names the context. -/
def convertAssign (e : AExpr) (target : QualType) (what : String) : ElabM AExpr := do
  let s ← get
  let tt := target.ty
  let et := e.ty.ty
  let pos := e.loc
  let t := target.unqual.withWritten target.written
  if tt.isArithmetic && et.isArithmetic then
    if tt.isLongDouble || et.isLongDouble then
      fail pos "unsupported.long-double" "long double values are not supported"
    if et.same tt then return e
    if tt == .int .bool then return conv .toBool e t
    return conv .assign e t
  match tt, et with
  | .composite x, .composite y =>
    if x == y then return e
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | .int .bool, .pointer _ | .int .bool, .nullptr => return conv .toBool e t
  | .nullptr, .nullptr => return e
  | .nullptr, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | .pointer p, .pointer q =>
    let okPointee := compatibleType s p.ty q.ty ||
      (p.ty.isVoid && !q.ty.isFunction) || (q.ty.isVoid && !p.ty.isFunction)
    if !okPointee then
      permissiveError pos "conv.incompatible-pointer"
        s!"incompatible pointer types in {what}: '{← showType e.ty}' to '{← showType target}'"
    else if !p.quals.includes q.quals then
      error pos "conv.discards-qualifiers" s!"{what} discards qualifiers from the pointed-to type"
    if et.same tt then return e
    return conv .pointerToPointer e t
  | .pointer _, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e t
    if et.isInteger then
      permissiveError pos "conv.int-to-pointer" s!"{what} makes a pointer from an integer without a cast"
      return conv .intToPointer e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | _, .pointer _ =>
    if tt.isInteger then
      -- Not one of the conversions `-fpermissive` downgrades (PLAN.md,
      -- Diagnostics): those are integer-to-pointer, not the reverse.
      error pos "conv.pointer-to-int" s!"{what} makes an integer from a pointer without a cast"
      return conv .pointerToInt e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | _, _ =>
    if tt.same et then return e
    fail pos "conv.incompatible"
      s!"incompatible types in {what}: '{← showType e.ty}' to '{← showType target}'"

/-- Default argument promotions (C11 6.5.2.2p6). -/
def defaultArgPromote (e : AExpr) : ElabM AExpr := do
  match e.ty.ty with
  | .float .float => return conv .defaultArgPromotion e (.ofType (.float .double))
  | .float .longDouble => fail e.loc "unsupported.long-double" "long double values are not supported"
  | _ =>
    let s ← get
    match intKindOf? s e.ty.ty with
    | some k =>
      let p := promoteKindW s.target k (← bitFieldWidth? e)
      if e.ty.ty.same (.int p) then return e
      return conv .defaultArgPromotion e (intType p)
    | none => return e

/-- Whether a composite has a const member, recursively (6.3.2.1p1). -/
partial def hasConstMember (id : CompositeId) : ElabM Bool := do
  let c ← getComposite id
  for m in c.members do
    if m.type.quals.const then return true
    if let .composite cid := m.type.ty then
      if ← hasConstMember cid then return true
    if let .array e _ := m.type.ty then
      if e.quals.const then return true
  return false

/-- Check that an expression is a modifiable lvalue. -/
def checkModifiable (e : AExpr) (what : String) : ElabM Unit := do
  if e.cat != .lvalue || e.ty.ty.isFunction then
    fail e.loc "expr.not-lvalue" s!"lvalue required as {what}"
  if e.ty.ty.isArray then fail e.loc "expr.not-modifiable" s!"{what} of an array"
  if e.ty.quals.const then fail e.loc "expr.read-only" s!"{what} of a read-only object"
  if !(← isComplete e.ty.ty) then fail e.loc "expr.incomplete" s!"{what} of an incomplete type"
  if let .composite id := e.ty.ty then
    if ← hasConstMember id then fail e.loc "expr.read-only" s!"{what} of an object with a const member"

/-! ## Members -/

/-- Find a member by name, through anonymous members: the path of member
indices from the outer composite. -/
partial def findMember (id : CompositeId) (name : String) : ElabM (Option (List (CompositeId × Nat))) := do
  let c ← getComposite id
  for h : i in [0:c.members.size] do
    let m := c.members[i]
    if m.name == some name then return some [(id, i)]
    if m.name.isNone then
      if let .composite cid := m.type.ty then
        if let some p ← findMember cid name then return some ((id, i) :: p)
  return none

/-- Apply a member path to an object expression. -/
def memberAccess (obj : AExpr) (path : List (CompositeId × Nat)) (pos : SrcPos) : ElabM AExpr := do
  let mut e := obj
  for (cid, i) in path do
    let c ← getComposite cid
    let m := c.members[i]!
    let q := e.ty.quals.union m.type.quals
    let ty := (qualify (m.type.withQuals {}) q).withWritten m.type.written
    let node := if m.bitField.isSome then ExprNode.bitField e cid i else .member e cid i
    e := mkE node ty e.cat pos
  return e

/-! ## Literals -/

def floatConstant (pos : SrcPos) (lit : FloatLit) : ElabM AExpr := do
  match lit.suffix with
  | .l => fail pos "unsupported.long-double" "long double constants are not supported"
  | sfx =>
    let fk : FloatKind := if sfx == .f then .float else .double
    let some fmt := floatFormatOf (← target) fk
      | fail pos "unsupported.float-format" "unsupported floating format"
    let r := Float.roundLiteral fmt lit.hex lit.mantissa lit.exponent
    if r.overflow then warn pos "const.float-overflow" "floating constant exceeds the range of its type"
    else if r.underflow then warn pos "const.float-underflow" "floating constant truncated to zero"
    return mkE (.floatConst r.bits) (.ofType (.float fk)) .rvalue pos

def stringLiteral (pos : SrcPos) (lit : StrLit) : ElabM AExpr := do
  let (units, ek) ← stringUnits pos lit
  let sym ← freshName ".str"
  modify fun s => { s with strings := s.strings.push { symbol := sym, elem := ek, units } }
  let elemTy := intType ek
  return mkE (.stringLit sym) (.ofType (.array elemTy (.fixed units.size))) .lvalue pos

/-! ## Expressions -/

def sizeOfType (t : QualType) (pos : SrcPos) (what : String) : ElabM Nat := do
  match t.ty with
  | .function _ =>
    if ← gnuOk pos then return 1
    fail pos "expr.sizeof-function" s!"{what} applied to a function type"
  | .void =>
    if ← gnuOk pos then return 1
    fail pos "expr.sizeof-incomplete" s!"{what} applied to void"
  | ty =>
    match ← layoutOf? ty with
    | some l => return l.size
    | none => fail pos "expr.sizeof-incomplete" s!"{what} applied to an incomplete type '{← showType t}'"

def alignOfType (t : QualType) (pos : SrcPos) : ElabM Nat := do
  match t.ty with
  | .function _ | .void =>
    if ← gnuOk pos then return 1
    fail pos "expr.alignof-incomplete" "_Alignof applied to an incomplete type"
  | ty =>
    match ← layoutOf? ty with
    | some l => return l.align
    | none => fail pos "expr.alignof-incomplete" s!"_Alignof applied to an incomplete type '{← showType t}'"

/-- The symbol of a global, as used in `VarRef.global`. -/
def globalRef (idx : Nat) : ElabM (VarRef × QualType) := do
  let g := (← get).globals[idx]!
  return (.global g.symbol, g.type)

def functionRef (idx : Nat) : ElabM (VarRef × QualType) := do
  let f := (← get).functions[idx]!
  return (.global f.symbol, .ofType (.function f.type))

def arithBinop : BinaryOp → Option ArithOp
  | .mul => some .mul | .div => some .div | .mod => some .rem | .add => some .add
  | .sub => some .sub | .shl => some .shl | .shr => some .shr | .bitAnd => some .bitAnd
  | .bitXor => some .bitXor | .bitOr => some .bitOr
  | _ => none

def cmpBinop : BinaryOp → Option CmpOp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- The element size for pointer arithmetic on `p`. -/
def pointeeSize (t : CType) (pos : SrcPos) : ElabM Nat := do
  match t with
  | .pointer p =>
    match p.ty with
    | .void | .function _ =>
      if ← gnuOk pos then return 1
      fail pos "expr.pointer-arith" "arithmetic on a pointer to void or to a function"
    | ty =>
      match ← layoutOf? ty with
      | some l => return l.size
      | none => fail pos "expr.pointer-arith" "arithmetic on a pointer to an incomplete type"
  | _ => fail pos "expr.type" "expected a pointer"

/-- Arithmetic and pointer arithmetic for `+` and `-`, and the other
arithmetic operators, on rvalues. -/
def arithmetic (op : ArithOp) (a b : AExpr) (pos : SrcPos) : ElabM AExpr := do
  let at_ := a.ty.ty
  let bt := b.ty.ty
  if op == .add || op == .sub then
    if at_.isPointer && bt.isInteger then
      let sz ← pointeeSize at_ pos
      return mkE (.ptrAdd a (← promote b) sz (op == .sub)) a.ty.unqual .rvalue pos
    if op == .add && at_.isInteger && bt.isPointer then
      let sz ← pointeeSize bt pos
      return mkE (.ptrAdd b (← promote a) sz false) b.ty.unqual .rvalue pos
    if op == .sub && at_.isPointer && bt.isPointer then
      let (.pointer p, .pointer q) := (at_, bt) | unreachable!
      if !compatibleType (← get) p.ty q.ty then
        fail pos "expr.pointer-diff" "subtraction of pointers to incompatible types"
      let sz ← pointeeSize at_ pos
      if sz == 0 then fail pos "expr.pointer-diff" "subtraction of pointers to a zero-size type"
      return mkE (.ptrDiff a b sz) (intType (← target).ptrdiffT) .rvalue pos
  if op == .shl || op == .shr then
    if !at_.isInteger || !bt.isInteger then
      fail pos "expr.type" "shift operands must have integer type"
    let a ← promote a
    let b ← promote b
    let k ← arithKind a.ty.ty pos
    return mkE (.arith op k a b) a.ty .rvalue pos
  let needInt := op == .rem || op == .bitAnd || op == .bitOr || op == .bitXor
  if needInt && (!at_.isInteger || !bt.isInteger) then
    fail pos "expr.type" "operands must have integer type"
  if !at_.isArithmetic || !bt.isArithmetic then
    fail pos "expr.type" s!"invalid operands to a binary operator ('{← showType a.ty}' and '{← showType b.ty}')"
  let (a, b, t) ← usualArith a b pos
  let k ← arithKind t pos
  return mkE (.arith op k a b) (.ofType t) .rvalue pos

def comparison (op : CmpOp) (a b : AExpr) (pos : SrcPos) : ElabM AExpr := do
  let at_ := a.ty.ty
  let bt := b.ty.ty
  let res := intType .int
  if at_.isArithmetic && bt.isArithmetic then
    let (a, b, t) ← usualArith a b pos
    let k ← arithKind t pos
    return mkE (.cmp op (cmpKindOf k) a b) res .rvalue pos
  let eq := op == .eq || op == .ne
  match at_, bt with
  | .pointer p, .pointer q =>
    let s ← get
    -- C11 6.5.9p2: `void *` against a pointer to an object, or a null
    -- pointer constant against any pointer. `void *` against a function
    -- pointer is a GNU extension.
    let ok := compatibleType s p.ty q.ty ||
      (eq && (voidAndObject p q || (← isNullPointerConstant a) || (← isNullPointerConstant b) ||
        (voidAndFunction p q && (← gnuOk pos))))
    -- `-fpermissive` downgrades incompatible pointer *assignment* only.
    if !ok then
      error pos "conv.incompatible-pointer" "comparison of distinct pointer types"
    if !eq && (p.ty.isFunction || q.ty.isFunction) then
      error pos "expr.type" "ordered comparison of function pointers"
    -- Convert both to a common pointer type when they differ.
    let b := if bt.same at_ then b else conv .pointerToPointer b a.ty.unqual
    return mkE (.cmp op .pointer a b) res .rvalue pos
  | .pointer _, _ =>
    if ← isNullPointerConstant b then
      if !eq then error pos "expr.type" "ordered comparison of a pointer with a null pointer constant"
      return mkE (.cmp op .pointer a (conv .nullToPointer b a.ty.unqual)) res .rvalue pos
    if bt.isInteger then
      permissiveError pos "conv.int-to-pointer" "comparison between a pointer and an integer"
      return mkE (.cmp op .pointer a (conv .intToPointer b a.ty.unqual)) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, .pointer _ =>
    if ← isNullPointerConstant a then
      if !eq then error pos "expr.type" "ordered comparison of a pointer with a null pointer constant"
      return mkE (.cmp op .pointer (conv .nullToPointer a b.ty.unqual) b) res .rvalue pos
    if at_.isInteger then
      permissiveError pos "conv.int-to-pointer" "comparison between a pointer and an integer"
      return mkE (.cmp op .pointer (conv .intToPointer a b.ty.unqual) b) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  -- C23 6.5.9p2: two `nullptr_t` operands, or one and a null pointer
  -- constant, compare equal.
  | .nullptr, .nullptr =>
    if !eq then fail pos "expr.type" "ordered comparison of nullptr_t values"
    return mkE (.cmp op .pointer a b) res .rvalue pos
  | .nullptr, _ =>
    if eq && (← isNullPointerConstant b) then
      return mkE (.cmp op .pointer a (conv .nullToPointer b a.ty.unqual)) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, .nullptr =>
    if eq && (← isNullPointerConstant a) then
      return mkE (.cmp op .pointer (conv .nullToPointer a b.ty.unqual) b) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, _ => fail pos "expr.type" "invalid operands to a comparison"

def requireScalar (e : AExpr) (what : String) : ElabM Unit := do
  if !e.ty.ty.isScalar then fail e.loc "expr.type" s!"{what} must have scalar type"
  if e.ty.ty.isLongDouble then fail e.loc "unsupported.long-double" "long double values are not supported"

mutual

partial def hooks (_ : Unit) : Hooks := { raw := elabRaw, rvalue := elabRValue }

partial def elabRValue (e : Syntax.Expr) : ElabM AExpr := do
  lvalueConv (← elabRaw e)

/-- Elaborate an expression without lvalue conversion or decay. -/
partial def elabRaw (e : Syntax.Expr) : ElabM AExpr := do
  match e with
  | .ident l n => identifier l.pos n
  | .int l lit =>
    match intConstType (← target) lit with
    | .ok k => return intConstE lit.value k l.pos
    | .decimalUnsigned =>
      -- GCC gives it `__int128` (C11 6.4.4.1p6: an extended integer type,
      -- signed as every candidate is), with this warning.
      warn l.pos "const.decimal-unsigned" "integer constant is so large that it is unsigned"
      return intConstE lit.value .int128 l.pos
    | .tooLarge => fail l.pos "const.too-large" "integer constant is too large for its type"
  | .float l lit => floatConstant l.pos lit
  | .char l lit =>
    let (v, k) ← charConstant l.pos lit
    return intConstE v k l.pos
  | .string l lit => stringLiteral l.pos lit
  | .bool l b => return intConstE (if b then 1 else 0) .bool l.pos
  | .nullptr l =>
    if !(← isC23) then fail l.pos "expr.nullptr" "nullptr requires C23"
    return mkE (.intConst 0) (.ofType .nullptr) .rvalue l.pos
  | .generic l ctrl assocs => generic l.pos ctrl assocs
  | .stmtExpr l _ => fail l.pos "unsupported.statement-expression" "statement expressions are elaborated from milestone 5"
  | .index l a i =>
    let a ← elabRValue a
    let i ← elabRValue i
    let (p, n) := if a.ty.ty.isPointer then (a, i) else (i, a)
    if !p.ty.ty.isPointer || !n.ty.ty.isInteger then
      fail l.pos "expr.subscript" "subscripted value is neither array nor pointer"
    let sz ← pointeeSize p.ty.ty l.pos
    let .pointer pt := p.ty.ty | unreachable!
    let sum := mkE (.ptrAdd p (← promote n) sz false) p.ty.unqual .rvalue l.pos
    return mkE (.deref sum) pt .lvalue l.pos
  | .call l fn args => call l.pos fn args
  | .member l obj field =>
    let o ← elabRaw obj
    let .composite id := o.ty.ty
      | fail l.pos "expr.member" s!"request for member '{field}' in something not a structure or union"
    if !(← getComposite id).complete then
      fail l.pos "expr.incomplete" "member access in an incomplete type"
    let some path ← findMember id field
      | fail l.pos "expr.member" s!"no member named '{field}'"
    memberAccess o path l.pos
  | .arrow l ptr field =>
    let p ← elabRValue ptr
    let .pointer pt := p.ty.ty
      | fail l.pos "expr.member" s!"invalid type argument of '->'"
    let .composite id := pt.ty
      | fail l.pos "expr.member" s!"request for member '{field}' in something not a structure or union"
    if !(← getComposite id).complete then
      fail l.pos "expr.incomplete" "member access in an incomplete type"
    let some path ← findMember id field
      | fail l.pos "expr.member" s!"no member named '{field}'"
    memberAccess (mkE (.deref p) pt .lvalue l.pos) path l.pos
  | .postInc l x => incDec l.pos false true x
  | .postDec l x => incDec l.pos false false x
  | .compoundLit l _ _ => fail l.pos "unsupported.compound-literal" "compound literals are elaborated from milestone 5"
  | .unary l op x => unary l.pos op x
  | .sizeofExpr l x =>
    let x ← elabRaw x
    if isBitField x then fail l.pos "expr.sizeof-bitfield" "sizeof applied to a bit-field"
    let n ← sizeOfType x.ty l.pos "sizeof"
    return intConstE n (← target).sizeT l.pos
  | .sizeofType l tn =>
    let t ← elabTypeName (hooks ()) tn
    let n ← sizeOfType t l.pos "sizeof"
    return intConstE n (← target).sizeT l.pos
  | .alignofType l _ tn =>
    let t ← elabTypeName (hooks ()) tn
    return intConstE (← alignOfType t l.pos) (← target).sizeT l.pos
  | .alignofExpr l x =>
    let x ← elabRaw x
    if isBitField x then fail l.pos "expr.alignof-bitfield" "__alignof__ applied to a bit-field"
    -- GNU `__alignof__` of a declared object or a member is the alignment
    -- it was declared with (`aligned`, `_Alignas`, `packed`); of any other
    -- expression, its type's alignment.
    let declared ← match x.node with
      | .var (.global sym) =>
        pure (((← get).globals.find? (·.symbol == sym)).map (·.align))
      | .member _ cid i => pure (((← getComposite cid).members[i]?).map (·.align))
      | _ => pure none
    let a ← match declared with
      | some a => pure a
      | none => alignOfType x.ty l.pos
    return intConstE a (← target).sizeT l.pos
  | .cast l tn x => cast l.pos tn x
  | .binary l op a b => binary l.pos op a b
  | .cond l c a b => conditional l.pos c a b
  | .assign l op a b => assignment l.pos op a b
  | .comma l a b =>
    let a ← elabRValue a
    let b ← elabRValue b
    return mkE (.comma a b) b.ty .rvalue l.pos
  | .vaArg l _ _ => fail l.pos "unsupported.builtin" "__builtin_va_arg is elaborated from milestone 5"
  | .offsetof l tn path => offsetof l.pos tn path
  | .typesCompatible l a b =>
    let a ← elabTypeName (hooks ()) a
    let b ← elabTypeName (hooks ()) b
    let r := compatibleType (← get) a.ty b.ty
    return intConstE (if r then 1 else 0) .int l.pos
  | .extension _ x => elabRaw x
  | .realImag l _ _ => fail l.pos "unsupported.complex" "__real__ and __imag__ are not supported"

partial def identifier (pos : SrcPos) (n : String) : ElabM AExpr := do
  match ← lookupOrdinary n with
  | some (.enumConst v ty) => return mkE (.intConst v) ty .rvalue pos
  | some (.local name ty) => return mkE (.var (.local name)) ty .lvalue pos
  | some (.global idx) =>
    let (r, ty) ← globalRef idx
    return mkE (.var r) ty .lvalue pos
  | some (.function idx) =>
    let (r, ty) ← functionRef idx
    return mkE (.var r) ty .lvalue pos
  | some (.typedef _) => fail pos "expr.typedef" s!"unexpected type name '{n}'"
  | none => fail pos "expr.undeclared" s!"'{n}' undeclared"

partial def generic (pos : SrcPos) (ctrl : Syntax.Expr) (assocs : Array GenericAssoc) :
    ElabM AExpr := do
  -- The controlling expression is not evaluated; its type after lvalue
  -- conversion selects the association (C17 6.5.1.1p2).
  let c ← elabRValue ctrl
  let ct := c.ty.unqual
  let mut chosen : Option Nat := none
  let mut dflt : Option Nat := none
  let mut seen : Array QualType := #[]
  for h : i in [0:assocs.size] do
    let .mk l ty _ := assocs[i]
    match ty with
    | none =>
      if dflt.isSome then error l.pos "expr.generic-default" "duplicate default association"
      dflt := some i
    | some tn =>
      let t ← elabTypeName (hooks ()) tn
      if t.ty.isFunction || (!(← isComplete t.ty)) then
        error l.pos "expr.generic-type" "association type must be a complete object type"
      let s ← get
      if seen.any (fun u => compatibleQual s u t) then
        error l.pos "expr.generic-duplicate" "two associations have compatible types"
      seen := seen.push t
      if compatibleQual s ct t then chosen := some i
  let some sel := chosen <|> dflt
    | fail pos "expr.generic-no-match" s!"no association matches the type '{← showType ct}'"
  -- The other associations are not evaluated, but they are expressions,
  -- so their constraints are checked (C17 6.5.1.1p3).
  for h : i in [0:assocs.size] do
    if i != sel then
      let .mk _ _ x := assocs[i]
      checkOnly (elabRaw x)
  let some (.mk _ _ x) := assocs[sel]? | fail pos "expr.generic-no-match" "no association selected"
  elabRaw x

partial def call (pos : SrcPos) (fn : Syntax.Expr) (args : Array Syntax.Expr) : ElabM AExpr := do
  -- Builtins with special typing.
  if let .ident _ n := fn then
    match n with
    | "__builtin_expect" =>
      -- `long __builtin_expect(long, long)`: the value of the first
      -- argument, converted to `long`; the hint is dropped.
      if h : args.size = 2 then
        let long := intType .long
        let a ← convertAssign (← elabRValue args[0]) long "argument 1 of '__builtin_expect'"
        let _ ← convertAssign (← elabRValue args[1]) long "argument 2 of '__builtin_expect'"
        return if a.ty.ty.same (.int .long) then a else conv .assign a long
      else fail pos "expr.builtin-args" "__builtin_expect takes two arguments"
    | "__builtin_constant_p" =>
      if h : args.size = 1 then
        -- The argument is not evaluated, but it must be a valid
        -- expression; a valid one that is not constant folds to 0. GCC
        -- also counts a string literal (whose decayed address is constant).
        let a ← elabRValue args[0]
        let r := match (evalIntConst (← get) a).run false with
          | .ok _ => true
          | .error _ => match a.node with
            | .floatConst _ => true
            | .conv .arrayDecay (.mk (.stringLit _) _ _ _) => true
            | _ => false
        return intConstE (if r then 1 else 0) .int pos
      else fail pos "expr.builtin-args" "__builtin_constant_p takes one argument"
    | _ => pure ()
  let f ← match fn with
    | .ident l n =>
      match ← lookupOrdinary n with
      | none => implicitDeclaration l.pos n
      | _ => elabRValue fn
    | _ => elabRValue fn
  let ft ← match f.ty.ty with
    | .pointer p => match p.ty with
      | .function ft => pure ft
      | _ => fail pos "expr.call" "called object is not a function or function pointer"
    | _ => fail pos "expr.call" "called object is not a function or function pointer"
  let ret := ft.ret
  if !ret.ty.isVoid && !(← isComplete ret.ty) then
    fail pos "expr.incomplete" "calling a function with an incomplete return type"
  let mut out : Array AExpr := #[]
  let params := ft.params.toArray
  if ft.prototyped then
    if args.size < params.size || (args.size > params.size && !ft.variadic) then
      fail pos "expr.call-args" s!"wrong number of arguments: expected {params.size}, got {args.size}"
  for h : i in [0:args.size] do
    let a ← elabRValue args[i]
    if ft.prototyped && i < params.size then
      out := out.push (← convertAssign a params[i]! s!"argument {i + 1}")
    else
      out := out.push (← defaultArgPromote a)
  if ret.ty.isLongDouble then
    fail pos "unsupported.long-double" "long double values are not supported"
  return mkE (.call f out ft) ret.unqual .rvalue pos

/-- An implicit function declaration (C89): an error, or with
`-fpermissive` a warning and the declaration `extern int f();`. -/
partial def implicitDeclaration (pos : SrcPos) (n : String) : ElabM AExpr := do
  if !(← get).opts.permissive then
    fail pos "decl.implicit-function" s!"implicit declaration of function '{n}'"
  warn pos "decl.implicit-function" s!"implicit declaration of function '{n}'"
  let ft : FunType := .mk (intType .int) [] false false
  let idx := (← get).functions.size
  let fd : Ast.FunctionDecl :=
    { name := n, symbol := n, type := ft, linkage := .external, definition := .none,
      isInline := false, noreturn := false, loc := pos }
  modify fun s => { s with functions := s.functions.push fd }
  bindOrdinaryAtFile n (.function idx)
  modify fun s => { s with linked := s.linked.insert n (.function idx) }
  let (r, ty) ← functionRef idx
  lvalueConv (mkE (.var r) ty .lvalue pos)

partial def incDec (pos : SrcPos) (pre inc : Bool) (x : Syntax.Expr) : ElabM AExpr := do
  let lhs ← elabRaw x
  checkModifiable lhs (if inc then "increment operand" else "decrement operand")
  match lhs.ty.ty with
  | .pointer _ =>
    let sz ← pointeeSize lhs.ty.ty pos
    return mkE (.ptrIncDec pre inc lhs sz) lhs.ty.unqual .rvalue pos
  | t =>
    if !t.isArithmetic then fail pos "expr.type" "wrong type argument to increment or decrement"
    if t.isLongDouble then fail pos "unsupported.long-double" "long double values are not supported"
    let ct ← commonType (← lvaluePromotedType lhs) (.int .int) pos
    let k ← arithKind ct pos
    return mkE (.incDec pre inc lhs k (.ofType ct)) lhs.ty.unqual .rvalue pos

partial def unary (pos : SrcPos) (op : UnaryOp) (x : Syntax.Expr) : ElabM AExpr := do
  match op with
  | .preInc => incDec pos true true x
  | .preDec => incDec pos true false x
  | .addrOf =>
    let e ← elabRaw x
    if isBitField e then fail pos "expr.addr-bitfield" "cannot take the address of a bit-field"
    if e.cat != .lvalue then fail pos "expr.not-lvalue" "lvalue required as unary '&' operand"
    return mkE (.addrOf e) (.ofType (.pointer e.ty)) .rvalue pos
  | .deref =>
    let e ← elabRValue x
    let .pointer pt := e.ty.ty | fail pos "expr.deref" "invalid type argument of unary '*'"
    return mkE (.deref e) pt .lvalue pos
  | .plus =>
    let e ← elabRValue x
    if !e.ty.ty.isArithmetic then fail pos "expr.type" "wrong type argument to unary plus"
    promote e
  | .neg | .bitNot =>
    let e ← elabRValue x
    if op == .bitNot && !e.ty.ty.isInteger then fail pos "expr.type" "wrong type argument to '~'"
    if !e.ty.ty.isArithmetic then fail pos "expr.type" "wrong type argument to unary minus"
    let e ← promote e
    let k ← arithKind e.ty.ty pos
    return mkE (.unary (if op == .neg then .neg else .bitNot) k e) e.ty.unqual .rvalue pos
  | .lognot =>
    let e ← elabRValue x
    requireScalar e "operand of '!'"
    return mkE (.logNot e) (intType .int) .rvalue pos

partial def cast (pos : SrcPos) (tn : TypeName) (x : Syntax.Expr) : ElabM AExpr := do
  let t ← elabTypeName (hooks ()) tn
  let e ← elabRValue x
  let tt := t.ty
  let et := e.ty.ty
  let res := t.unqual.withWritten t.written
  if tt.isVoid then return conv .toVoid e res
  if !tt.isScalar then
    if tt.same et then return e
    fail pos "expr.cast" s!"conversion to non-scalar type '{← showType t}' requested"
  if !et.isScalar then
    fail pos "expr.cast" s!"cannot convert '{← showType e.ty}' to a scalar type"
  if tt.isLongDouble || et.isLongDouble then
    fail pos "unsupported.long-double" "long double values are not supported"
  match tt, et with
  | .nullptr, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e res
    fail pos "expr.cast" "only a null pointer constant converts to nullptr_t"
  | _, .nullptr =>
    if tt.isPointer then return conv .nullToPointer e res
    if tt == .int .bool then return conv .toBool e res
    fail pos "expr.cast" "nullptr_t converts only to pointer types, bool and void"
  | .pointer _, .pointer _ => return if tt.same et then e else conv .pointerToPointer e res
  | .pointer _, .float _ | .float _, .pointer _ =>
    fail pos "expr.cast" "cannot convert between pointer and floating types"
  | .pointer _, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e res
    return conv .intToPointer e res
  | .int .bool, .pointer _ => return conv .toBool e res
  | _, .pointer _ => return conv .pointerToInt e res
  | .int .bool, _ => return conv .toBool e res
  | _, _ => return conv .cast e res

partial def binary (pos : SrcPos) (op : BinaryOp) (a b : Syntax.Expr) : ElabM AExpr := do
  match op with
  | .logAnd | .logOr =>
    let a ← elabRValue a
    let b ← elabRValue b
    requireScalar a "operand of a logical operator"
    requireScalar b "operand of a logical operator"
    let node := if op == .logAnd then ExprNode.logAnd a b else .logOr a b
    return mkE node (intType .int) .rvalue pos
  | _ =>
    let a ← elabRValue a
    let b ← elabRValue b
    if let some c := cmpBinop op then return ← comparison c a b pos
    let some o := arithBinop op | unreachable!
    arithmetic o a b pos

partial def conditional (pos : SrcPos) (c a b : Syntax.Expr) : ElabM AExpr := do
  let c ← elabRValue c
  requireScalar c "the condition"
  let a ← elabRValue a
  let b ← elabRValue b
  let at_ := a.ty.ty
  let bt := b.ty.ty
  let s ← get
  let mk (a b : AExpr) (t : QualType) : AExpr := mkE (.cond c a b) t .rvalue pos
  if at_.isArithmetic && bt.isArithmetic then
    let (a, b, t) ← usualArith a b pos
    return mk a b (.ofType t)
  match at_, bt with
  | .void, .void => return mk a b (.ofType .void)
  | .nullptr, .nullptr => return mk a b (.ofType .nullptr)
  | .composite x, .composite y =>
    if x == y then return mk a b a.ty.unqual
    fail pos "expr.cond" "type mismatch in conditional expression"
  | .pointer p, .pointer q =>
    if compatibleType s p.ty q.ty then
      let pt := qualify (compositeQual s (p.withQuals {}) (q.withQuals {})) (p.quals.union q.quals)
      let t := QualType.ofType (.pointer pt)
      return mk (convTo .pointerToPointer a t.ty) (convTo .pointerToPointer b t.ty) t
    if ← isNullPointerConstant b then return mk a (conv .nullToPointer b a.ty.unqual) a.ty.unqual
    if ← isNullPointerConstant a then return mk (conv .nullToPointer a b.ty.unqual) b b.ty.unqual
    -- C11 6.5.15p3, 6: `void *` and a pointer to an object; `void *` and a
    -- function pointer is a GNU extension.
    if voidAndObject p q || (voidAndFunction p q && (← gnuOk pos)) then
      let t := QualType.ofType (.pointer (qualify (.ofType .void) (p.quals.union q.quals)))
      return mk (convTo .pointerToPointer a t.ty) (convTo .pointerToPointer b t.ty) t
    error pos "conv.incompatible-pointer" "pointer type mismatch in conditional expression"
    let t := QualType.ofType (.pointer (qualify (.ofType .void) (p.quals.union q.quals)))
    return mk (convTo .pointerToPointer a t.ty) (convTo .pointerToPointer b t.ty) t
  | .pointer _, _ =>
    if ← isNullPointerConstant b then return mk a (conv .nullToPointer b a.ty.unqual) a.ty.unqual
    permissiveError pos "conv.int-to-pointer" "pointer/integer type mismatch in conditional expression"
    return mk a (conv .intToPointer b a.ty.unqual) a.ty.unqual
  | _, .pointer _ =>
    if ← isNullPointerConstant a then return mk (conv .nullToPointer a b.ty.unqual) b b.ty.unqual
    permissiveError pos "conv.int-to-pointer" "pointer/integer type mismatch in conditional expression"
    return mk (conv .intToPointer a b.ty.unqual) b b.ty.unqual
  | _, _ => fail pos "expr.cond" "type mismatch in conditional expression"

partial def assignment (pos : SrcPos) (op : AssignOp) (a b : Syntax.Expr) : ElabM AExpr := do
  let lhs ← elabRaw a
  checkModifiable lhs "left operand of assignment"
  let rhs ← elabRValue b
  match op with
  | none =>
    let r ← convertAssign rhs lhs.ty "assignment"
    return mkE (.assign lhs r) lhs.ty.unqual .rvalue pos
  | some bop =>
    let some o := arithBinop bop | fail pos "expr.assign" "invalid compound assignment"
    let lt := lhs.ty.ty
    if (o == .add || o == .sub) && lt.isPointer then
      if !rhs.ty.ty.isInteger then fail pos "expr.type" "invalid operands to compound assignment"
      let sz ← pointeeSize lt pos
      return mkE (.ptrCompoundAssign lhs (← promote rhs) sz (o == .sub)) lhs.ty.unqual .rvalue pos
    if !lt.isArithmetic || !rhs.ty.ty.isArithmetic then
      fail pos "expr.type" "invalid operands to compound assignment"
    let needInt := o == .rem || o == .bitAnd || o == .bitOr || o == .bitXor || o == .shl || o == .shr
    if needInt && (!lt.isInteger || !rhs.ty.ty.isInteger) then
      fail pos "expr.type" "operands must have integer type"
    if lt.isLongDouble || rhs.ty.ty.isLongDouble then
      fail pos "unsupported.long-double" "long double values are not supported"
    let lp ← lvaluePromotedType lhs
    if o == .shl || o == .shr then
      let k ← arithKind lp pos
      return mkE (.compoundAssign o k lhs (← promote rhs) (.ofType lp) .intPromotion .assign)
        lhs.ty.unqual .rvalue pos
    let ct ← commonType lp (← promotedType rhs) pos
    let k ← arithKind ct pos
    let r ← promote rhs
    let r := convTo .usualArith r ct
    return mkE (.compoundAssign o k lhs r (.ofType ct) .usualArith .assign) lhs.ty.unqual .rvalue pos

partial def offsetof (pos : SrcPos) (tn : TypeName) (path : Array Designator) : ElabM AExpr := do
  let t ← elabTypeName (hooks ()) tn
  let mut cur := t
  let mut off : Nat := 0
  for d in path do
    match d with
    | .field l name =>
      let .composite id := cur.ty
        | fail l.pos "expr.offsetof" "offsetof member designator into a non-structure type"
      if !(← getComposite id).complete then fail l.pos "expr.incomplete" "offsetof in an incomplete type"
      let some p ← findMember id name | fail l.pos "expr.member" s!"no member named '{name}'"
      for (cid, i) in p do
        let m := (← getComposite cid).members[i]!
        if m.bitField.isSome then fail l.pos "expr.offsetof-bitfield" "offsetof of a bit-field"
        off := off + m.offset
        cur := m.type
    | .index l e =>
      let .array el _ := cur.ty | fail l.pos "expr.offsetof" "offsetof index into a non-array type"
      let v ← constInt (hooks ()) e "the offsetof index"
      let some lay ← layoutOf? el.ty | fail l.pos "expr.incomplete" "incomplete element type"
      let o : Int := off + v * lay.size
      if o < 0 then fail l.pos "expr.offsetof" "negative offset"
      off := o.toNat
      cur := el
    | .range l _ _ => fail l.pos "expr.offsetof" "range designator in offsetof"
  return intConstE off (← target).sizeT pos

end

end CFrontend.Elab
