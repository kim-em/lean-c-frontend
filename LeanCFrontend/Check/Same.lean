/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.WellTyped
import LeanCFrontend.Ast.TypeMemo

/-!
# Equality of declarations, by reduction

The derived `==` of expressions, statements and static initialisers is a
`partial` function, which the kernel does not reduce, and they have no
`DecidableEq`. `same` here is a structural equality of them, and of the
declarations that hold them (objects, functions) and the type tables
(composites, enums), which `decide +kernel` reduces, each with
`same_sound`: `same a b = true → a = b`. `Check.Extends` uses it to
compare a program's declarations with another's (issue #273).
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-- Equality of arrays through their lists. `Array`'s own decision
indexes the array, which in the kernel walks its list each time
(quadratic); this one walks the two lists once. -/
def arrayDecEq {α : Type} [DecidableEq α] (a b : Array α) : Decidable (a = b) :=
  decidable_of_iff (a.toList = b.toList) Array.toList_inj

/-- Here, and in the instances derived below, arrays are compared through
their lists (`arrayDecEq`). -/
local instance (priority := high) {α : Type} [DecidableEq α] : DecidableEq (Array α) := arrayDecEq

deriving instance DecidableEq for OuterBound
deriving instance DecidableEq for StringData
deriving instance DecidableEq for EnumInfo

/-! Types are compared by `qtSame` and `ftSame`: in the kernel, by
structural recursion (`QualType.beqS`); in compiled code, by
`TypeMemo.typeEqDag` (`@[csimp]`), the same exact equality (typedef
spellings included) in time linear in the nodes of the two types as
stored, which share their components, where a tree walk can take time
exponential in them (`typedef T0 (*T1)(T0); typedef T1 (*T2)(T1); ...`). -/

/-- Equality of qualified types (`qtSame_iff`). -/
def qtSame (a b : QualType) : Bool := QualType.beqS a b

/-- Equality of function types (`ftSame_iff`). -/
def ftSame (a b : FunType) : Bool := FunType.beqS a b

theorem qtSame_iff (a b : QualType) : qtSame a b = true ↔ a = b := QualType.beqS_iff a b

theorem ftSame_iff (a b : FunType) : ftSame a b = true ↔ a = b := FunType.beqS_iff a b

/-- `ftSame` in compiled code: `typeEqDag` on the two function types. -/
def ftSameC (a b : FunType) : Bool :=
  TypeMemo.typeEqDag (.mk (.function a) {} none) (.mk (.function b) {} none)

@[csimp] theorem qtSame_eq_typeEqDag : @qtSame = @TypeMemo.typeEqDag := by
  funext a b
  exact Bool.eq_iff_iff.2 ((qtSame_iff a b).trans TypeMemo.typeEqDag_iff.symm)

@[csimp] theorem ftSame_eq_ftSameC : @ftSame = @ftSameC := by
  funext a b
  refine Bool.eq_iff_iff.2 ((ftSame_iff a b).trans ?_)
  rw [ftSameC, TypeMemo.typeEqDag_iff]
  constructor
  · intro h; rw [h]
  · intro h; cases h; rfl

/-- Structural equality of `AtomicRMWOp`, whose types are `QualType`s. -/
def AtomicRMWOp.same : AtomicRMWOp → AtomicRMWOp → Bool
  | .arith o k c t f e, .arith o' k' c' t' f' e' =>
    decide (o = o') && decide (k = k') && qtSame c c' && decide (t = t') && decide (f = f') &&
      decide (e = e')
  | .nand k c t f, .nand k' c' t' f' =>
    decide (k = k') && qtSame c c' && decide (t = t') && decide (f = f')
  | .ptrAdd e s a, .ptrAdd e' s' a' => decide (e = e') && decide (s = s') && decide (a = a')
  | .intPtrAdd e f, .intPtrAdd e' f' => decide (e = e') && decide (f = f')
  | _, _ => false

theorem AtomicRMWOp.same_sound : ∀ a b : AtomicRMWOp, AtomicRMWOp.same a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;>
    simp only [AtomicRMWOp.same, Bool.and_eq_true, decide_eq_true_eq, qtSame_iff,
      Bool.false_eq_true] at h <;> simp_all

mutual
def Expr.same : Expr → Expr → Bool
  | .mk x0 x1 x2 x3, b => match b with
    | .mk y0 y1 y2 y3 => ExprNode.same x0 y0 && qtSame x1 y1 && decide (x2 = y2) && decide (x3 = y3)
def ExprNode.same : ExprNode → ExprNode → Bool
  | .var x0, b => match b with
    | .var y0 => decide (x0 = y0)
    | _ => false
  | .intConst x0, b => match b with
    | .intConst y0 => decide (x0 = y0)
    | _ => false
  | .floatConst x0, b => match b with
    | .floatConst y0 => decide (x0 = y0)
    | _ => false
  | .complexConst x0 x1, b => match b with
    | .complexConst y0 y1 => decide (x0 = y0) && decide (x1 = y1)
    | _ => false
  | .stringLit x0, b => match b with
    | .stringLit y0 => decide (x0 = y0)
    | _ => false
  | .sizeofType x0 x1 x2, b => match b with
    | .sizeofType y0 y1 y2 => qtSame x0 y0 && decide (x1 = y1) && decide (x2 = y2)
    | _ => false
  | .alignofType x0 x1 x2, b => match b with
    | .alignofType y0 y1 y2 => qtSame x0 y0 && decide (x1 = y1) && decide (x2 = y2)
    | _ => false
  | .vlaSizeof x0 x1, b => match b with
    | .vlaSizeof y0 y1 => qtSame x0 y0 && Expr.same x1 y1
    | _ => false
  | .vlaBoundExpr x0 x1 x2, b => match b with
    | .vlaBoundExpr y0 y1 y2 => decide (x0 = y0) && Expr.same x1 y1 && Expr.same x2 y2
    | _ => false
  | .conv x0 x1 x2 x3 x4, b => match b with
    | .conv y0 y1 y2 y3 y4 => decide (x0 = y0) && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3) && decide (x4 = y4)
    | _ => false
  | .unary x0 x1 x2, b => match b with
    | .unary y0 y1 y2 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2
    | _ => false
  | .logNot x0, b => match b with
    | .logNot y0 => Expr.same x0 y0
    | _ => false
  | .arith x0 x1 x2 x3 x4, b => match b with
    | .arith y0 y1 y2 y3 y4 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && Expr.same x3 y3 && decide (x4 = y4)
    | _ => false
  | .cmp x0 x1 x2 x3 x4, b => match b with
    | .cmp y0 y1 y2 y3 y4 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && Expr.same x3 y3 && decide (x4 = y4)
    | _ => false
  | .ptrAdd x0 x1 x2 x3, b => match b with
    | .ptrAdd y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .ptrDiff x0 x1 x2, b => match b with
    | .ptrDiff y0 y1 y2 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2)
    | _ => false
  | .vmPtrAdd x0 x1 x2 x3, b => match b with
    | .vmPtrAdd y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2 && decide (x3 = y3)
    | _ => false
  | .vmPtrDiff x0 x1 x2, b => match b with
    | .vmPtrDiff y0 y1 y2 => Expr.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2
    | _ => false
  | .logAnd x0 x1, b => match b with
    | .logAnd y0 y1 => Expr.same x0 y0 && Expr.same x1 y1
    | _ => false
  | .logOr x0 x1, b => match b with
    | .logOr y0 y1 => Expr.same x0 y0 && Expr.same x1 y1
    | _ => false
  | .cond x0 x1 x2, b => match b with
    | .cond y0 y1 y2 => Expr.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2
    | _ => false
  | .comma x0 x1, b => match b with
    | .comma y0 y1 => Expr.same x0 y0 && Expr.same x1 y1
    | _ => false
  | .deref x0 x1, b => match b with
    | .deref y0 y1 => Expr.same x0 y0 && decide (x1 = y1)
    | _ => false
  | .addrOf x0, b => match b with
    | .addrOf y0 => Expr.same x0 y0
    | _ => false
  | .labelAddr x0 x1, b => match b with
    | .labelAddr y0 y1 => decide (x0 = y0) && decide (x1 = y1)
    | _ => false
  | .member x0 x1 x2, b => match b with
    | .member y0 y1 y2 => Expr.same x0 y0 && decide (x1 = y1) && decide (x2 = y2)
    | _ => false
  | .bitField x0 x1 x2, b => match b with
    | .bitField y0 y1 y2 => Expr.same x0 y0 && decide (x1 = y1) && decide (x2 = y2)
    | _ => false
  | .complexPart x0 x1, b => match b with
    | .complexPart y0 y1 => decide (x0 = y0) && Expr.same x1 y1
    | _ => false
  | .assign x0 x1, b => match b with
    | .assign y0 y1 => Expr.same x0 y0 && Expr.same x1 y1
    | _ => false
  | .compoundAssign x0 x1 x2 x3 x4 x5 x6 x7, b => match b with
    | .compoundAssign y0 y1 y2 y3 y4 y5 y6 y7 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && Expr.same x3 y3 && qtSame x4 y4 && decide (x5 = y5) && decide (x6 = y6) && decide (x7 = y7)
    | _ => false
  | .ptrCompoundAssign x0 x1 x2 x3, b => match b with
    | .ptrCompoundAssign y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .intPtrAddAssign x0 x1 x2 x3, b => match b with
    | .intPtrAddAssign y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .incDec x0 x1 x2 x3 x4 x5, b => match b with
    | .incDec y0 y1 y2 y3 y4 y5 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && decide (x3 = y3) && qtSame x4 y4 && decide (x5 = y5)
    | _ => false
  | .ptrIncDec x0 x1 x2 x3, b => match b with
    | .ptrIncDec y0 y1 y2 y3 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && decide (x3 = y3)
    | _ => false
  | .vmPtrCompoundAssign x0 x1 x2 x3, b => match b with
    | .vmPtrCompoundAssign y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2 && decide (x3 = y3)
    | _ => false
  | .vmPtrIncDec x0 x1 x2 x3, b => match b with
    | .vmPtrIncDec y0 y1 y2 y3 => decide (x0 = y0) && decide (x1 = y1) && Expr.same x2 y2 && Expr.same x3 y3
    | _ => false
  | .call x0 ⟨x1⟩ x2 x3, b => match b with
    | .call y0 ⟨y1⟩ y2 y3 => Expr.same x0 y0 && Expr.sameL x1 y1 && ftSame x2 y2 && decide (x3 = y3)
    | _ => false
  | .builtin x0 ⟨x1⟩ x2 x3, b => match b with
    | .builtin y0 ⟨y1⟩ y2 y3 => decide (x0 = y0) && Expr.sameL x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .vaArg x0, b => match b with
    | .vaArg y0 => Expr.same x0 y0
    | _ => false
  | .compoundLit x0 ⟨x1⟩, b => match b with
    | .compoundLit y0 ⟨y1⟩ => decide (x0 = y0) && InitStep.sameL x1 y1
    | _ => false
  | .stmtExpr x0 ⟨x1⟩ x2, b => match b with
    | .stmtExpr y0 ⟨y1⟩ y2 => decide (x0 = y0) && Stmt.sameL x1 y1 && Expr.sameO x2 y2
    | _ => false
  | .atomicLoad x0 x1 x2, b => match b with
    | .atomicLoad y0 y1 y2 => Expr.same x0 y0 && decide (x1 = y1) && decide (x2 = y2)
    | _ => false
  | .atomicStore x0 x1 x2 x3, b => match b with
    | .atomicStore y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .atomicExchange x0 x1 x2 x3, b => match b with
    | .atomicExchange y0 y1 y2 y3 => Expr.same x0 y0 && Expr.same x1 y1 && decide (x2 = y2) && decide (x3 = y3)
    | _ => false
  | .atomicRMW x0 x1 x2 x3 x4, b => match b with
    | .atomicRMW y0 y1 y2 y3 y4 => AtomicRMWOp.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2 && decide (x3 = y3) && decide (x4 = y4)
    | _ => false
  | .atomicCompareExchange x0 x1 x2 x3 x4 x5 x6 x7, b => match b with
    | .atomicCompareExchange y0 y1 y2 y3 y4 y5 y6 y7 => Expr.same x0 y0 && Expr.same x1 y1 && Expr.same x2 y2 && decide (x3 = y3) && decide (x4 = y4) && decide (x5 = y5) && decide (x6 = y6) && decide (x7 = y7)
    | _ => false
  | .atomicFence x0, b => match b with
    | .atomicFence y0 => decide (x0 = y0)
    | _ => false
  | .atomicSignalFence x0, b => match b with
    | .atomicSignalFence y0 => decide (x0 = y0)
    | _ => false
def Stmt.same : Stmt → Stmt → Bool
  | .expr x0, b => match b with
    | .expr y0 => Expr.same x0 y0
    | _ => false
  | .init x0 ⟨x1⟩, b => match b with
    | .init y0 ⟨y1⟩ => decide (x0 = y0) && InitStep.sameL x1 y1
    | _ => false
  | .block x0 ⟨x1⟩, b => match b with
    | .block y0 ⟨y1⟩ => decide (x0 = y0) && Stmt.sameL x1 y1
    | _ => false
  | .ite x0 x1 x2, b => match b with
    | .ite y0 y1 y2 => Expr.same x0 y0 && Stmt.same x1 y1 && Stmt.same x2 y2
    | _ => false
  | .while x0 x1, b => match b with
    | .while y0 y1 => Expr.same x0 y0 && Stmt.same x1 y1
    | _ => false
  | .doWhile x0 x1, b => match b with
    | .doWhile y0 y1 => Stmt.same x0 y0 && Expr.same x1 y1
    | _ => false
  | .«for» x0 x1 x2 x3, b => match b with
    | .«for» y0 y1 y2 y3 => Expr.sameO x0 y0 && Expr.sameO x1 y1 && Stmt.same x2 y2 && decide (x3 = y3)
    | _ => false
  | .switch x0 x1, b => match b with
    | .switch y0 y1 => Expr.same x0 y0 && Stmt.same x1 y1
    | _ => false
  | .case x0 x1 x2, b => match b with
    | .case y0 y1 y2 => decide (x0 = y0) && decide (x1 = y1) && Stmt.same x2 y2
    | _ => false
  | .default x0, b => match b with
    | .default y0 => Stmt.same x0 y0
    | _ => false
  | .label x0 x1, b => match b with
    | .label y0 y1 => decide (x0 = y0) && Stmt.same x1 y1
    | _ => false
  | .goto x0, b => match b with
    | .goto y0 => decide (x0 = y0)
    | _ => false
  | .computedGoto x0, b => match b with
    | .computedGoto y0 => Expr.same x0 y0
    | _ => false
  | .«break», b => match b with
    | .«break» => true
    | _ => false
  | .«continue», b => match b with
    | .«continue» => true
    | _ => false
  | .ret x0, b => match b with
    | .ret y0 => Expr.sameO x0 y0
    | _ => false
  | .null, b => match b with
    | .null => true
    | _ => false
  | .vlaBound x0 x1, b => match b with
    | .vlaBound y0 y1 => decide (x0 = y0) && Expr.same x1 y1
    | _ => false
  | .vlaAlloc x0 x1 x2, b => match b with
    | .vlaAlloc y0 y1 y2 => decide (x0 = y0) && Expr.same x1 y1 && decide (x2 = y2)
    | _ => false
  | .vlaFree x0, b => match b with
    | .vlaFree y0 => decide (x0 = y0)
    | _ => false
  | .vlaExit x0 x1, b => match b with
    | .vlaExit y0 y1 => decide (x0 = y0) && Stmt.same x1 y1
    | _ => false
  | .vmDecl x0, b => match b with
    | .vmDecl y0 => decide (x0 = y0)
    | _ => false
  | .vmStatic x0 x1, b => match b with
    | .vmStatic y0 y1 => decide (x0 = y0) && qtSame x1 y1
    | _ => false
  | .asm x0 ⟨x1⟩ ⟨x2⟩, b => match b with
    | .asm y0 ⟨y1⟩ ⟨y2⟩ => decide (x0 = y0) && Expr.sameL x1 y1 && Expr.sameL x2 y2
    | _ => false
  | .pragma x0, b => match b with
    | .pragma y0 => decide (x0 = y0)
    | _ => false
def Expr.sameO : Option Expr → Option Expr → Bool
  | none, none => true
  | some x, some y => Expr.same x y
  | _, _ => false
def Expr.sameL : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => Expr.same x y && Expr.sameL xs ys
  | _, _ => false
def InitStep.same : InitStep → InitStep → Bool
  | .store x0 x1, .store y0 y1 => decide (x0 = y0) && Expr.same x1 y1
  | .zero x0, .zero y0 => decide (x0 = y0)
  | .string x0 x1 x2, .string y0 y1 y2 => decide (x0 = y0) && decide (x1 = y1) && decide (x2 = y2)
  | _, _ => false
def InitStep.sameL : List InitStep → List InitStep → Bool
  | [], [] => true
  | x :: xs, y :: ys => InitStep.same x y && InitStep.sameL xs ys
  | _, _ => false
def Stmt.sameL : List Stmt → List Stmt → Bool
  | [], [] => true
  | x :: xs, y :: ys => Stmt.same x y && Stmt.sameL xs ys
  | _, _ => false
end

mutual
theorem Expr.same_sound : ∀ a b : Expr, Expr.same a b = true → a = b
  | .mk x0 x1 x2 x3, .mk y0 y1 y2 y3, h => by
    simp only [Expr.same, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have e0 := ExprNode.same_sound _ _ h0
    have e1 := (qtSame_iff _ _).1 h1
    have e2 := of_decide_eq_true h2
    have e3 := of_decide_eq_true h3
    subst e0 e1 e2 e3
    rfl
theorem ExprNode.same_sound : ∀ a b : ExprNode, ExprNode.same a b = true → a = b
  | .var x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .intConst x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .floatConst x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .complexConst x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .stringLit x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .sizeofType x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := (qtSame_iff _ _).1 h0
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .alignofType x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := (qtSame_iff _ _).1 h0
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .vlaSizeof x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := (qtSame_iff _ _).1 h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .vlaBoundExpr x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .conv x0 x1 x2 x3 x4, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      have e4 := of_decide_eq_true h4
      subst e0 e1 e2 e3 e4
      rfl
    · exact absurd h Bool.false_ne_true
  | .unary x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .logNot x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .arith x0 x1 x2 x3 x4, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := Expr.same_sound _ _ h3
      have e4 := of_decide_eq_true h4
      subst e0 e1 e2 e3 e4
      rfl
    · exact absurd h Bool.false_ne_true
  | .cmp x0 x1 x2 x3 x4, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := Expr.same_sound _ _ h3
      have e4 := of_decide_eq_true h4
      subst e0 e1 e2 e3 e4
      rfl
    · exact absurd h Bool.false_ne_true
  | .ptrAdd x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .ptrDiff x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmPtrAdd x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmPtrDiff x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .logAnd x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .logOr x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .cond x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .comma x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .deref x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := of_decide_eq_true h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .addrOf x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .labelAddr x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .member x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .bitField x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .complexPart x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .assign x0 x1, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .compoundAssign x0 x1 x2 x3 x4 x5 x6 x7, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 y5 y6 y7 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := Expr.same_sound _ _ h3
      have e4 := (qtSame_iff _ _).1 h4
      have e5 := of_decide_eq_true h5
      have e6 := of_decide_eq_true h6
      have e7 := of_decide_eq_true h7
      subst e0 e1 e2 e3 e4 e5 e6 e7
      rfl
    · exact absurd h Bool.false_ne_true
  | .ptrCompoundAssign x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .intPtrAddAssign x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .incDec x0 x1 x2 x3 x4 x5, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 y5 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      have e4 := (qtSame_iff _ _).1 h4
      have e5 := of_decide_eq_true h5
      subst e0 e1 e2 e3 e4 e5
      rfl
    · exact absurd h Bool.false_ne_true
  | .ptrIncDec x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmPtrCompoundAssign x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmPtrIncDec x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := Expr.same_sound _ _ h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .call x0 ⟨x1⟩ x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.sameL_sound _ _ h1
      have e2 := (ftSame_iff _ _).1 h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .builtin x0 ⟨x1⟩ x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.sameL_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .vaArg x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .compoundLit x0 ⟨x1⟩, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := InitStep.sameL_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .stmtExpr x0 ⟨x1⟩ x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Stmt.sameL_sound _ _ h1
      have e2 := Expr.sameO_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicLoad x0 x1 x2, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicStore x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicExchange x0 x1 x2 x3, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicRMW x0 x1 x2 x3 x4, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
      have e0 := AtomicRMWOp.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      have e4 := of_decide_eq_true h4
      subst e0 e1 e2 e3 e4
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicCompareExchange x0 x1 x2 x3 x4 x5 x6 x7, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 y4 y5 y6 y7 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := Expr.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      have e4 := of_decide_eq_true h4
      have e5 := of_decide_eq_true h5
      have e6 := of_decide_eq_true h6
      have e7 := of_decide_eq_true h7
      subst e0 e1 e2 e3 e4 e5 e6 e7
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicFence x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .atomicSignalFence x0, b, h => by
    rw [ExprNode.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
theorem Stmt.same_sound : ∀ a b : Stmt, Stmt.same a b = true → a = b
  | .expr x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .init x0 ⟨x1⟩, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := InitStep.sameL_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .block x0 ⟨x1⟩, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Stmt.sameL_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .ite x0 x1 x2, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Stmt.same_sound _ _ h1
      have e2 := Stmt.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .while x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Stmt.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .doWhile x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Stmt.same_sound _ _ h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .«for» x0 x1 x2 x3, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 y3 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      have e0 := Expr.sameO_sound _ _ h0
      have e1 := Expr.sameO_sound _ _ h1
      have e2 := Stmt.same_sound _ _ h2
      have e3 := of_decide_eq_true h3
      subst e0 e1 e2 e3
      rfl
    · exact absurd h Bool.false_ne_true
  | .switch x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := Expr.same_sound _ _ h0
      have e1 := Stmt.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .case x0 x1 x2, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1
      have e2 := Stmt.same_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .default x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Stmt.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .label x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Stmt.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .goto x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .computedGoto x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.same_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .«break», b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    · rfl
    · exact absurd h Bool.false_ne_true
  | .«continue», b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    · rfl
    · exact absurd h Bool.false_ne_true
  | .ret x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := Expr.sameO_sound _ _ h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .null, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    · rfl
    · exact absurd h Bool.false_ne_true
  | .vlaBound x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .vlaAlloc x0 x1 x2, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.same_sound _ _ h1
      have e2 := of_decide_eq_true h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .vlaFree x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .vlaExit x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Stmt.same_sound _ _ h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmDecl x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
  | .vmStatic x0 x1, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := (qtSame_iff _ _).1 h1
      subst e0 e1
      rfl
    · exact absurd h Bool.false_ne_true
  | .asm x0 ⟨x1⟩ ⟨x2⟩, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 y1 y2 =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have e0 := of_decide_eq_true h0
      have e1 := Expr.sameL_sound _ _ h1
      have e2 := Expr.sameL_sound _ _ h2
      subst e0 e1 e2
      rfl
    · exact absurd h Bool.false_ne_true
  | .pragma x0, b, h => by
    rw [Stmt.same.eq_def] at h
    dsimp only at h
    split at h
    next y0 =>
      have h0 := h
      have e0 := of_decide_eq_true h0
      subst e0
      rfl
    · exact absurd h Bool.false_ne_true
theorem Expr.sameO_sound : ∀ a b : Option Expr, Expr.sameO a b = true → a = b
  | none, none, _ => rfl
  | some x, some y, h => by rw [Expr.same_sound x y (by simpa [Expr.sameO] using h)]
  | none, some _, h | some _, none, h => by simp [Expr.sameO] at h
theorem Expr.sameL_sound : ∀ a b : List Expr, Expr.sameL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Expr.sameL, Bool.and_eq_true] at h
    rw [Expr.same_sound x y h.1, Expr.sameL_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Expr.sameL] at h
theorem InitStep.same_sound : ∀ a b : InitStep, InitStep.same a b = true → a = b
  | .store x0 x1, .store y0 y1, h => by
    simp only [InitStep.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.same_sound x1 y1 h.2]
  | .zero x0, .zero y0, h => by
    simp only [InitStep.same, decide_eq_true_eq] at h
    rw [h]
  | .string x0 x1 x2, .string y0 y1 y2, h => by
    simp only [InitStep.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, h.2]
  | .store .., .zero .., h | .store .., .string .., h | .zero .., .store .., h | .zero .., .string .., h
  | .string .., .store .., h | .string .., .zero .., h => by simp [InitStep.same] at h
theorem InitStep.sameL_sound : ∀ a b : List InitStep, InitStep.sameL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [InitStep.sameL, Bool.and_eq_true] at h
    rw [InitStep.same_sound x y h.1, InitStep.sameL_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [InitStep.sameL] at h
theorem Stmt.sameL_sound : ∀ a b : List Stmt, Stmt.sameL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Stmt.sameL, Bool.and_eq_true] at h
    rw [Stmt.same_sound x y h.1, Stmt.sameL_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Stmt.sameL] at h
end

/-! ## Declarations and type tables -/

/-- `f` on the values of two options. -/
def optSame {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

theorem optSame_sound {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ a b : Option α, optSame f a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by rw [hf a b h]
  | none, some _, h | some _, none, h => absurd h Bool.false_ne_true

/-- `f` on the elements of two lists of the same length. -/
def listSame {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listSame f as bs
  | _, _ => false

theorem listSame_sound {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ a b : List α, listSame f a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listSame, Bool.and_eq_true] at h
    rw [hf a b h.1, listSame_sound hf as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => absurd h Bool.false_ne_true

mutual
/-- Structural equality of static initialisers. -/
def StaticInit.same : StaticInit → StaticInit → Bool
  | .scalar e, .scalar e' => Expr.same e e'
  | .array ⟨xs⟩, .array ⟨ys⟩ => StaticInit.sameL xs ys
  | .string us, .string us' => decide (us = us')
  | .struct ⟨xs⟩, .struct ⟨ys⟩ => StaticInit.sameL xs ys
  | .union i x, .union j y => decide (i = j) && StaticInit.same x y
  | .zero, .zero => true
  | _, _ => false
def StaticInit.sameL : List StaticInit → List StaticInit → Bool
  | [], [] => true
  | x :: xs, y :: ys => StaticInit.same x y && StaticInit.sameL xs ys
  | _, _ => false
end

mutual
theorem StaticInit.same_sound : ∀ a b : StaticInit, StaticInit.same a b = true → a = b
  | .scalar e, .scalar e', h => by
    rw [Expr.same_sound e e' (by simpa [StaticInit.same] using h)]
  | .array ⟨xs⟩, .array ⟨ys⟩, h => by
    rw [StaticInit.sameL_sound xs ys (by simpa [StaticInit.same] using h)]
  | .string us, .string us', h => by
    rw [show us = us' from of_decide_eq_true (by simpa [StaticInit.same] using h)]
  | .struct ⟨xs⟩, .struct ⟨ys⟩, h => by
    rw [StaticInit.sameL_sound xs ys (by simpa [StaticInit.same] using h)]
  | .union i x, .union j y, h => by
    simp only [StaticInit.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, StaticInit.same_sound x y h.2]
  | .zero, .zero, _ => rfl
  | .scalar _, .array _, h | .scalar _, .string _, h | .scalar _, .struct _, h | .scalar _, .union .., h
  | .scalar _, .zero, h | .array _, .scalar _, h | .array _, .string _, h | .array _, .struct _, h
  | .array _, .union .., h | .array _, .zero, h | .string _, .scalar _, h | .string _, .array _, h
  | .string _, .struct _, h | .string _, .union .., h | .string _, .zero, h | .struct _, .scalar _, h
  | .struct _, .array _, h | .struct _, .string _, h | .struct _, .union .., h | .struct _, .zero, h
  | .union .., .scalar _, h | .union .., .array _, h | .union .., .string _, h | .union .., .struct _, h
  | .union .., .zero, h | .zero, .scalar _, h | .zero, .array _, h | .zero, .string _, h
  | .zero, .struct _, h | .zero, .union .., h => by simp [StaticInit.same] at h
theorem StaticInit.sameL_sound : ∀ a b : List StaticInit, StaticInit.sameL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [StaticInit.sameL, Bool.and_eq_true] at h
    rw [StaticInit.same_sound x y h.1, StaticInit.sameL_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [StaticInit.sameL] at h
end

/-- Structural equality of `LocalVar`. -/
def LocalVar.same (a b : LocalVar) : Bool :=
  decide (a.name = b.name) &&
    decide (a.source = b.source) &&
    qtSame a.type b.type &&
    decide (a.align = b.align) &&
    decide (a.explicitAlign = b.explicitAlign) &&
    decide (a.loc = b.loc) &&
    decide (a.asmRegister = b.asmRegister) &&
    decide (a.notRegisterable = b.notRegisterable)

theorem LocalVar.same_sound (a b : LocalVar) (h : LocalVar.same a b = true) : a = b := by
  cases a; cases b
  simp only [LocalVar.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have e2 := (qtSame_iff _ _).1 h2
  have e3 := of_decide_eq_true h3
  have e4 := of_decide_eq_true h4
  have e5 := of_decide_eq_true h5
  have e6 := of_decide_eq_true h6
  have e7 := of_decide_eq_true h7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rfl

/-- Structural equality of `Param`. -/
def Param.same (a b : Param) : Bool :=
  LocalVar.same a.var b.var &&
    qtSame a.incoming b.incoming &&
    decide (a.fenvAccess = b.fenvAccess) &&
    decide (a.outerBound = b.outerBound)

theorem Param.same_sound (a b : Param) (h : Param.same a b = true) : a = b := by
  cases a; cases b
  simp only [Param.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have e0 := LocalVar.same_sound _ _ h0
  have e1 := (qtSame_iff _ _).1 h1
  have e2 := of_decide_eq_true h2
  have e3 := of_decide_eq_true h3
  subst e0 e1 e2 e3
  rfl

/-- Structural equality of `FunctionBody`. -/
def FunctionBody.same (a b : FunctionBody) : Bool :=
  listSame Param.same a.params.toList b.params.toList &&
    listSame LocalVar.same a.locals.toList b.locals.toList &&
    decide (a.knr = b.knr) &&
    Stmt.same a.body b.body

theorem FunctionBody.same_sound (a b : FunctionBody) (h : FunctionBody.same a b = true) : a = b := by
  cases a; cases b
  simp only [FunctionBody.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have e0 := (fun h => Array.toList_inj.1 (listSame_sound Param.same_sound _ _ h)) h0
  have e1 := (fun h => Array.toList_inj.1 (listSame_sound LocalVar.same_sound _ _ h)) h1
  have e2 := of_decide_eq_true h2
  have e3 := Stmt.same_sound _ _ h3
  subst e0 e1 e2 e3
  rfl

/-- Structural equality of `FunctionDecl`. -/
def FunctionDecl.same (a b : FunctionDecl) : Bool :=
  decide (a.name = b.name) &&
    decide (a.symbol = b.symbol) &&
    ftSame a.type b.type &&
    decide (a.linkage = b.linkage) &&
    decide (a.definition = b.definition) &&
    decide (a.isInline = b.isInline) &&
    decide (a.noreturn = b.noreturn) &&
    decide (a.alwaysInline = b.alwaysInline) &&
    decide (a.noinline = b.noinline) &&
    decide (a.attrs = b.attrs) &&
    optSame FunctionBody.same a.body b.body &&
    decide (a.align = b.align) &&
    decide (a.loc = b.loc) &&
    decide (a.outputLoc = b.outputLoc) &&
    decide (a.declLocs = b.declLocs) &&
    decide (a.ownAttrs = b.ownAttrs) &&
    decide (a.typeQuals = b.typeQuals)

theorem FunctionDecl.same_sound (a b : FunctionDecl) (h : FunctionDecl.same a b = true) : a = b := by
  cases a; cases b
  simp only [FunctionDecl.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have e2 := (ftSame_iff _ _).1 h2
  have e3 := of_decide_eq_true h3
  have e4 := of_decide_eq_true h4
  have e5 := of_decide_eq_true h5
  have e6 := of_decide_eq_true h6
  have e7 := of_decide_eq_true h7
  have e8 := of_decide_eq_true h8
  have e9 := of_decide_eq_true h9
  have e10 := optSame_sound FunctionBody.same_sound _ _ h10
  have e11 := of_decide_eq_true h11
  have e12 := of_decide_eq_true h12
  have e13 := of_decide_eq_true h13
  have e14 := of_decide_eq_true h14
  have e15 := of_decide_eq_true h15
  have e16 := of_decide_eq_true h16
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
  rfl

/-- Structural equality of `GlobalInit`. -/
def GlobalInit.same (a b : GlobalInit) : Bool :=
  StaticInit.same a.typed b.typed &&
    decide (a.flat = b.flat) &&
    decide (a.freeFloat = b.freeFloat) &&
    decide (a.flexCount = b.flexCount)

theorem GlobalInit.same_sound (a b : GlobalInit) (h : GlobalInit.same a b = true) : a = b := by
  cases a; cases b
  simp only [GlobalInit.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have e0 := StaticInit.same_sound _ _ h0
  have e1 := of_decide_eq_true h1
  have e2 := of_decide_eq_true h2
  have e3 := of_decide_eq_true h3
  subst e0 e1 e2 e3
  rfl

/-- Structural equality of `GlobalVar`. -/
def GlobalVar.same (a b : GlobalVar) : Bool :=
  decide (a.name = b.name) &&
    decide (a.symbol = b.symbol) &&
    qtSame a.type b.type &&
    decide (a.linkage = b.linkage) &&
    decide (a.status = b.status) &&
    decide (a.threadLocal = b.threadLocal) &&
    decide (a.tlsModel = b.tlsModel) &&
    decide (a.align = b.align) &&
    decide (a.explicitAlign = b.explicitAlign) &&
    decide (a.attrs = b.attrs) &&
    optSame GlobalInit.same a.init b.init &&
    decide (a.readOnly = b.readOnly) &&
    decide (a.loc = b.loc) &&
    decide (a.outputLoc = b.outputLoc) &&
    decide (a.declLocs = b.declLocs) &&
    decide (a.common = b.common) &&
    decide (a.nocommon = b.nocommon) &&
    decide (a.labelOwner = b.labelOwner) &&
    decide (a.ownAttrs = b.ownAttrs)

theorem GlobalVar.same_sound (a b : GlobalVar) (h : GlobalVar.same a b = true) : a = b := by
  cases a; cases b
  simp only [GlobalVar.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := h
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have e2 := (qtSame_iff _ _).1 h2
  have e3 := of_decide_eq_true h3
  have e4 := of_decide_eq_true h4
  have e5 := of_decide_eq_true h5
  have e6 := of_decide_eq_true h6
  have e7 := of_decide_eq_true h7
  have e8 := of_decide_eq_true h8
  have e9 := of_decide_eq_true h9
  have e10 := optSame_sound GlobalInit.same_sound _ _ h10
  have e11 := of_decide_eq_true h11
  have e12 := of_decide_eq_true h12
  have e13 := of_decide_eq_true h13
  have e14 := of_decide_eq_true h14
  have e15 := of_decide_eq_true h15
  have e16 := of_decide_eq_true h16
  have e17 := of_decide_eq_true h17
  have e18 := of_decide_eq_true h18
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  rfl

/-- Structural equality of `Member`. -/
def Member.same (a b : Member) : Bool :=
  decide (a.name = b.name) &&
    qtSame a.type b.type &&
    decide (a.offset = b.offset) &&
    decide (a.bitField = b.bitField) &&
    decide (a.align = b.align) &&
    decide (a.alignas = b.alignas) &&
    decide (a.gnuAligned = b.gnuAligned) &&
    decide (a.declRange = b.declRange)

theorem Member.same_sound (a b : Member) (h : Member.same a b = true) : a = b := by
  cases a; cases b
  simp only [Member.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e0 := of_decide_eq_true h0
  have e1 := (qtSame_iff _ _).1 h1
  have e2 := of_decide_eq_true h2
  have e3 := of_decide_eq_true h3
  have e4 := of_decide_eq_true h4
  have e5 := of_decide_eq_true h5
  have e6 := of_decide_eq_true h6
  have e7 := of_decide_eq_true h7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rfl

/-- Structural equality of `Composite`. -/
def Composite.same (a b : Composite) : Bool :=
  decide (a.tag = b.tag) &&
    decide (a.isUnion = b.isUnion) &&
    listSame Member.same a.members.toList b.members.toList &&
    decide (a.size = b.size) &&
    decide (a.align = b.align) &&
    decide (a.complete = b.complete) &&
    decide (a.hasFlexibleArray = b.hasFlexibleArray) &&
    decide (a.packed = b.packed) &&
    decide (a.fileScope = b.fileScope) &&
    decide (a.inFunction = b.inFunction) &&
    decide (a.defRange = b.defRange) &&
    decide (a.transparentUnion = b.transparentUnion) &&
    decide (a.mayAlias = b.mayAlias) &&
    decide (a.linkedForward = b.linkedForward) &&
    decide (a.linkedCompatible = b.linkedCompatible)

theorem Composite.same_sound (a b : Composite) (h : Composite.same a b = true) : a = b := by
  cases a; cases b
  simp only [Composite.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have e2 := (fun h => Array.toList_inj.1 (listSame_sound Member.same_sound _ _ h)) h2
  have e3 := of_decide_eq_true h3
  have e4 := of_decide_eq_true h4
  have e5 := of_decide_eq_true h5
  have e6 := of_decide_eq_true h6
  have e7 := of_decide_eq_true h7
  have e8 := of_decide_eq_true h8
  have e9 := of_decide_eq_true h9
  have e10 := of_decide_eq_true h10
  have e11 := of_decide_eq_true h11
  have e12 := of_decide_eq_true h12
  have e13 := of_decide_eq_true h13
  have e14 := of_decide_eq_true h14
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  rfl

end LeanCFrontend.Check
