/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Basic
import LeanCFrontend.Float.CView

/-!
# Integer constant expressions

`evalIntConst` evaluates an elaborated expression as an integer constant
expression (C11 6.6p6). `offsetof`, enumeration constants and the reads of
named constants (C23 6.6p7) have already been replaced by constants during
elaboration, and a constant `sizeof` or `_Alignof` carries its value
(`sizeofType`, `alignofType`), so what remains is integer constants, floating constants as
immediate operands of casts, and the operators. Operands of `&&`, `||` and
`?:` that are not evaluated need not be constant.

Signed arithmetic that overflows is reduced modulo 2^width, as GCC does,
and reported as an overflow so the caller can warn.
-/

namespace LeanCFrontend.Elab

open Ast

inductive ConstError where
  /-- The expression is not an integer constant expression. -/
  | notConstant (pos : SrcPos) (why : String)
  | divByZero (pos : SrcPos)
  /-- A constant expression the frontend does not fold (diagnostic `id`). -/
  | unsupported (pos : SrcPos) (id msg : String)
  deriving Repr, Inhabited

/-- The evaluation monad: errors, and a flag recording overflow. -/
abbrev CEval := StateT Bool (Except ConstError)

/-- Whether the target's format for `fk` is the one the frontend's floating
values (`FloatBits`) have (`Target.floatSupported`). -/
abbrev floatSupported (t : Target) (fk : FloatKind) : Bool := t.floatSupported fk

/-- Whether member `i` of composite `c` is initialised by an empty
initialiser: every member of a structure, and of a union only the first
named member (C11 6.7.9p10), the first that is not an unnamed bit-field. -/
def zeroInitialised (s : State) (c : CompositeId) (i : Nat) : Bool :=
  match s.composites[c]? with
  | some comp =>
    !comp.isUnion || comp.members.findIdx? (fun m => !(m.name.isNone && m.bitField.isSome)) == some i
  | none => false

/-- The value of a named constant (C23 6.6p7): an lvalue that designates a
`constexpr` object, or a member of one, with the initialiser it was given.
Array elements are not named constants, nor are the members of a union
other than the one initialised (C23 6.6p16). -/
def namedConstant (s : State) (x : Expr) : Option StaticInit :=
  match _h : x.node with
  | .var (.global sym _) => s.constants[sym]?
  | .var (.local n) => s.fn.bind (·.constants[n]?)
  | .member y c i | .bitField y c i =>
    match namedConstant s y with
    | some (.struct ms) => ms[i]?
    | some (.union j v) => if i == j then some v else none
    | some .zero => if zeroInitialised s c i then some .zero else none
    | _ => none
  | _ => none
termination_by x
decreasing_by all_goals (have := Ast.Expr.sizeOf_node_lt x; rw [_h] at this; simp at this; omega)

/-- `namedConstant` of the lowering of a typed expression
(`TypedSource.Expr.toAst`), read from the typed expression itself: the
same designators, through its parentheses (`TypedSource.Expr.node`). -/
partial def namedConstantT (s : State) (x : AExpr) : Option StaticInit :=
  match x.node with
  | .var (.global sym _) => s.constants[sym]?
  | .var (.local n) => s.fn.bind (·.constants[n]?)
  | .member y c i | .bitField y c i =>
    match namedConstantT s y with
    | some (.struct ms) => ms[i]?
    | some (.union j v) => if i == j then some v else none
    | some .zero => if zeroInitialised s c i then some .zero else none
    | _ => none
  | _ => none

/-- Normalise `v` to the arithmetic `k`; record overflow for signed. -/
def normArith (k : ArithKind) (v : Int) : CEval Int := do
  match k with
  | .signed w =>
    let m : Int := (2 ^ w : Nat)
    let half : Int := (2 ^ (w - 1) : Nat)
    if v ≥ half || v < -half then
      set true
      let r := v % m
      let r := if r < 0 then r + m else r
      return if r ≥ half then r - m else r
    else return v
  | .unsigned w =>
    let m : Int := (2 ^ w : Nat)
    let r := v % m
    return if r < 0 then r + m else r
  | _ => throw (.notConstant default "floating arithmetic")

/-- The width of an integer arithmetic kind. -/
def _root_.LeanCFrontend.Ast.ArithKind.width? : ArithKind → Option Nat
  | .signed w | .unsigned w => some w
  | _ => none

/-- A bitwise operation on the two's-complement representations. -/
def bitwise (k : ArithKind) (w : Nat) (f : Nat → Nat → Nat) (a b : Int) : Int :=
  let m : Int := (2 ^ w : Nat)
  let toBits (v : Int) : Nat := (if v < 0 then v + m else v).toNat
  let r : Int := (f (toBits a) (toBits b) : Nat)
  match k with
  | .signed _ => if r ≥ (2 ^ (w - 1) : Nat) then r - m else r
  | _ => r

/-- An integer binary operator on the values of its operands (at `pos`),
shared by integer and arithmetic constant evaluation. -/
def foldIntArith (pos : SrcPos) (op : ArithOp) (kind : ArithKind) (a b : Int) : CEval Int := do
  let some w := kind.width? | throw (.notConstant pos "floating arithmetic")
  match op with
  | .add => normArith kind (a + b)
  | .sub => normArith kind (a - b)
  | .mul => normArith kind (a * b)
  | .div =>
    if b == 0 then throw (ConstError.divByZero pos)
    normArith kind (Int.tdiv a b)
  | .rem =>
    if b == 0 then throw (ConstError.divByZero pos)
    -- The quotient of the minimum by -1 overflows, so the remainder is
    -- undefined too (C11 6.5.5p6); GCC diagnoses it as it does `/`.
    if kind matches .signed _ && b == -1 && a == -((2 ^ (w - 1) : Nat) : Int) then set true
    normArith kind (Int.tmod a b)
  | .shl | .shr =>
    if b < 0 || b ≥ w then throw (.notConstant pos "a shift count that is negative or not less than the width")
    if op == ArithOp.shl then
      -- Shifting a negative value left is undefined (C11 6.5.7p4); like
      -- an overflow, GCC folds it and does not treat the expression as an
      -- integer constant expression.
      if a < 0 && kind matches .signed _ then set true
      normArith kind (a * 2 ^ b.toNat)
    else return Int.fdiv a (2 ^ b.toNat : Nat)
  | .bitAnd => return bitwise kind w (· &&& ·) a b
  | .bitOr => return bitwise kind w (· ||| ·) a b
  | .bitXor => return bitwise kind w (· ^^^ ·) a b

/-- `evalIntConst` with a budget of `fuel` named constants to enter: each
named constant's initialiser is evaluated with one less. -/
def evalIntConstN (fuel : Nat) (s : State) (e : Expr) : CEval Int := do
  let t := s.target
  let notC {α} (why : String) : CEval α := throw (.notConstant e.loc why)
  match _h : e.node with
  | .intConst v => return v
  | .sizeofType _ v _ | .alignofType _ v _ => return v
  | .conv .lvalue x _ _ _ =>
    match namedConstant s x with
    | some (.scalar v) =>
      match fuel with
      | 0 => notC "a named constant whose value depends on itself"
      | fuel + 1 => evalIntConstN fuel s v
    | some .zero => if e.ty.ty.isInteger then return 0 else notC "a value of non-integer type"
    | _ => notC "an object's value"
  | .conv kind x fc _ _ =>
    match intKindOf? s e.ty.ty with
    | some k =>
      match kind with
      | .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion =>
        match x.node, x.ty.ty with
        | .floatConst v, .float fk =>
          if kind != .cast || !fc then notC "a floating constant that is not the operand of a cast"
          if !floatSupported t fk then notC "a long double constant"
          if k == .bool then return (if v.isZero then 0 else 1)
          match v.toInt? (t.intMin k) (t.intMax k) with
          | some i => return i
          | none =>
            if v.isFinite then notC "a floating constant whose value does not fit the integer type"
            else notC "an infinite or NaN floating constant converted to an integer"
        | _, _ =>
          if !(x.ty.ty.isInteger) then notC "a conversion from a non-integer type"
          let v ← evalIntConstN fuel s x
          return wrapTo t k v
      | .toBool =>
        -- `(_Bool)0.5`: a floating constant converts to 1 unless it is
        -- zero (C11 6.3.1.2), not by truncation.
        if let (.floatConst v, .float fk) := (x.node, x.ty.ty) then
          if !fc then notC "a floating constant that is not the operand of a cast"
          if !floatSupported t fk then notC "a long double constant"
          -- Infinities (and NaNs, which no literal gives) are nonzero.
          return if v.isZero then 0 else 1
        if !(x.ty.ty.isInteger) then notC "a conversion from a non-integer type"
        let v ← evalIntConstN fuel s x
        return if v == 0 then 0 else 1
      | _ => notC "a conversion that is not allowed in an integer constant expression"
    | none => notC "a value of non-integer type"
  | .unary op kind x =>
    let v ← evalIntConstN fuel s x
    match op with
    | .neg => normArith kind (-v)
    | .bitNot => normArith kind (-v - 1)
  | .logNot x =>
    let v ← evalIntConstN fuel s x
    return if v == 0 then 1 else 0
  | .arith op kind l r _ =>
    let a ← evalIntConstN fuel s l
    let b ← evalIntConstN fuel s r
    foldIntArith e.loc op kind a b
  | .cmp op _ l r _ =>
    let a ← evalIntConstN fuel s l
    let b ← evalIntConstN fuel s r
    let res : Bool := match op with
      | .lt => a < b | .gt => a > b | .le => a ≤ b | .ge => a ≥ b
      | .eq => a == b | .ne => a != b
    return if res then 1 else 0
  | .logAnd l r =>
    if (← evalIntConstN fuel s l) == 0 then return 0
    return if (← evalIntConstN fuel s r) == 0 then 0 else 1
  | .logOr l r =>
    if (← evalIntConstN fuel s l) != 0 then return 1
    return if (← evalIntConstN fuel s r) == 0 then 0 else 1
  | .cond c a b =>
    if (← evalIntConstN fuel s c) != 0 then evalIntConstN fuel s a else evalIntConstN fuel s b
  | .comma .. => notC "a comma operator"
  | .call .. => notC "a function call"
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign ..
  | .vmPtrCompoundAssign .. => notC "an assignment"
  | .incDec .. | .ptrIncDec .. | .vmPtrIncDec .. => notC "an increment or decrement"
  | .var _ => notC "a variable"
  | .builtin b args _ _ =>
    -- A bit builtin of a constant, where it is defined (GCC folds them).
    match b.bitWidth?, hargs : args.toList with
    | some w, [x] =>
      let v ← evalIntConstN fuel s x
      match b.bitValue (v % (2 ^ w : Int)).toNat with
      | some r => return r
      | none => notC s!"{b.defaultName.drop "__builtin_".length} of zero, which is undefined"
    | _, [x, y, c] =>
      -- An overflow predicate of constant operands, whose third operand is
      -- not evaluated (`Check.iceVal`; GCC folds it).
      match b with
      | .overflowP op sg w =>
        if c.effectFree then
          let vx ← evalIntConstN fuel s x
          let vy ← evalIntConstN fuel s y
          return Builtin.overflowPValue op sg w vx vy
        else notC "an overflow predicate whose third operand has side effects"
      | _ => notC "a builtin call that is not a constant"
    | _, _ => notC "a builtin call that is not a constant"
  | _ => notC "an expression that is not an integer constant"
termination_by (fuel, e)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
    | (apply Prod.Lex.right; have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this; simp at this; omega)
    | (apply Prod.Lex.right; have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this
       have := Array.sizeOf_lt_of_mem (a := x) (as := args) (by simp [← Array.mem_toList_iff, hargs])
       simp only [ExprNode.builtin.sizeOf_spec] at *; omega)
    | (apply Prod.Lex.right; have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this
       have := Array.sizeOf_lt_of_mem (a := y) (as := args) (by simp [← Array.mem_toList_iff, hargs])
       simp only [ExprNode.builtin.sizeOf_spec] at *; omega)

/-- The number of named constants `s` knows: no chain of named constants
whose initialisers name the next is longer, since an initialiser names
only constants declared before it. -/
def constantCount (s : State) : Nat :=
  s.constants.size + (s.fn.map (·.constants.size)).getD 0

/-- The value of `e` as an integer constant expression, without the operand
rules (see `checkIntConstForm`). -/
def evalIntConst (s : State) (e : Expr) : CEval Int :=
  evalIntConstN (constantCount s) s e

/-- The operand rules of integer constant expressions (C11 6.6p6), which
hold for every operand, evaluated or not: each operand has integer type and
is an integer or enumeration constant (`offsetof` has become one already),
a constant `sizeof` or `_Alignof`, a named constant (C23 6.6p7), or a
floating constant that is the immediate operand of a cast. Assignment, increment, decrement, call and
comma operators may appear in operands that are not evaluated (6.6p3),
but the operands of all but the comma are objects or functions, which no
integer constant expression has; `evalIntConst` rejects an evaluated
comma. -/
def checkIntConstForm (s : State) (e : Expr) : Except ConstError Unit := do
  let notC {α} (why : String) : Except ConstError α := throw (.notConstant e.loc why)
  let integer (x : Expr) : Except ConstError Unit :=
    if x.ty.ty.isInteger then pure () else throw (.notConstant x.loc "an operand of non-integer type")
  integer e
  match _h : e.node with
  | .intConst _ | .sizeofType .. | .alignofType .. => pure ()
  -- A named constant (C23 6.6p7): the value of a `constexpr` object, or
  -- of a member of one, is an operand like an integer constant.
  | .conv .lvalue x _ _ _ =>
    if (namedConstant s x).isSome then pure ()
    else notC "an object's value"
  | .conv kind x fc _ _ =>
    match kind, x.node, x.ty.ty with
    | .cast, .floatConst _, .float _ | .toBool, .floatConst _, .float _ =>
      if !fc then notC "a floating constant that is not the operand of a cast"
    | .intPromotion, _, _ | .usualArith, _, _ | .cast, _, _ | .assign, _, _
    | .defaultArgPromotion, _, _ | .toBool, _, _ => checkIntConstForm s x
    | _, _, _ => notC "a conversion that is not allowed in an integer constant expression"
  | .unary _ _ x | .logNot x => checkIntConstForm s x
  | .arith _ _ l r _ | .cmp _ _ l r _ | .logAnd l r | .logOr l r | .comma l r =>
    checkIntConstForm s l
    checkIntConstForm s r
  | .cond c a b =>
    checkIntConstForm s c
    checkIntConstForm s a
    checkIntConstForm s b
  | .call .. => notC "a function call"
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign ..
  | .vmPtrCompoundAssign .. => notC "an assignment"
  | .incDec .. | .ptrIncDec .. | .vmPtrIncDec .. => notC "an increment or decrement"
  | .var _ => notC "a variable"
  | .floatConst _ => notC "a floating constant that is not the operand of a cast"
  | .builtin b args _ _ =>
    match b.bitWidth?, hargs : args.toList with
    | some _, [x] => checkIntConstForm s x
    | _, [x, y, c] =>
      match b with
      | .overflowP .. =>
        if c.effectFree then do checkIntConstForm s x; checkIntConstForm s y
        else notC "an overflow predicate whose third operand has side effects"
      | _ => notC "a builtin call that is not a constant"
    | _, _ => notC "a builtin call that is not a constant"
  | _ => notC "an expression that is not an integer constant"
termination_by e
decreasing_by
  all_goals first
    | (have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this; simp at this; omega)
    | (have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this
       have := Array.sizeOf_lt_of_mem (a := x) (as := args) (by simp [← Array.mem_toList_iff, hargs])
       simp only [ExprNode.builtin.sizeOf_spec] at *; omega)
    | (have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this
       have := Array.sizeOf_lt_of_mem (a := y) (as := args) (by simp [← Array.mem_toList_iff, hargs])
       simp only [ExprNode.builtin.sizeOf_spec] at *; omega)

/-- The value of an integer constant expression: its operands are checked
(`checkIntConstForm`), then it is evaluated, skipping the operands of `&&`,
`||` and `?:` that are not evaluated. -/
def evalIntConstExpr (s : State) (e : Expr) : CEval Int := do
  match checkIntConstForm s e with
  | .ok () => evalIntConst s e
  | .error err => throw err

/-- Refuse, at `pos`, an operand `x` of `sizeof` or `typeof` (`what`)
whose type has a hidden bound (one that `reads`: for `sizeof`, one its
size reads, not the bound of an array a pointer in it points to) that a size expression sets in an arm of a
conditional that its constant condition does not select: `sizeof *(0 ?
(int (*)[++n])0 : 0)`, `typeof (*(1 ? 0 : (int (*)[++n])0))`. Nothing sets
the bound, which GCC computes there (14, as a black box: the size is `4 *
(n + 1)`, and `n` is incremented; #400). -/
def refuseUnsetBound (x : TypedSource.Expr) (pos : SrcPos) (what : String)
    (reads : String → Bool := fun _ => true) : ElabM Unit := do
  -- A type that is not variably modified has no hidden bound; `isVMM`
  -- decides a deep type once, where `typeBounds` walks it at each operand
  -- (quadratic in a chain of `typeof (*x)`, #485, #539).
  if !(← isVMM x.ty.ty) then return
  let s ← get
  -- The declarations in the arms that constant conditions do not select.
  let dead := TypedSource.foldSrcE (fun acc e =>
      match e.rawNode with
      | .cond c a b =>
        match (evalIntConst s c.toAstConst).run false with
        | .ok (v, _) => acc ++ (if v == 0 then a else b).decls
        | .error _ => acc
      | _ => acc)
    (fun acc _ => acc) #[] x (kept := false)
  -- Almost always none: the type's bounds are then not walked, and else
  -- they are looked up in a set, and `reads` asked of the declarations in
  -- the arms only (#539).
  if dead.isEmpty then return
  let bs := Std.HashSet.ofList (TypedSource.typeBounds x.ty.ty)
  if dead.any (fun d => bs.contains d.var.name && reads d.var.name) then
    fail pos "unsupported.vla-dead-arm"
      s!"{what} of a variable length array type whose size expression is in the arm of a conditional that its constant condition does not select is not supported"

end LeanCFrontend.Elab
