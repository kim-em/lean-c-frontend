/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.WellTyped
import LeanCFrontend.Check.KernelRec
import LeanCFrontend.Ast.TypeIntern
import LeanCFrontend.Ast.TypeMemo
import Std.Data.HashMap
import Std.Data.HashSet
import LeanCFrontend.Util.KMap

/-!
# The checker

`checkWellTyped t p` decides `WellTyped t p` (`LeanCFrontend.Check.WellTyped`)
in one pass over the program, and `LeanCFrontend.Check.Soundness` proves that
it is sound. It never uses the elaborator: each fact is re-derived from the
rules in the specification.

Symbols, the local objects of a function, the names in scope and the
visible labels live in hash maps and sets, so each reference is checked in
constant time (`KMap` and `KSet`, which the kernel reduces too, as it
does the whole checker: `decide +kernel` decides `checkWellTyped` on a
frozen program, issue #253); `switch` labels are checked for overlap by sorting. Local
conditions of nodes are decided by the `Decidable` instances of their
specification predicates.

Statements carry no source positions in the AST, so an error in a statement
names the enclosing function and the nearest expression's position.
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-- String equality in this file is `strEqK` (`decEqK`), which the kernel
decides by comparing one number per string (issue #269), where
`String.decEq` walks lists of `UInt8`; the compiled code compares natively
(`strEqK_eq_fast`). -/
local instance (priority := high) instDecidableEqStringK : DecidableEq String := decEqK

/-! ## Integer bounds from tables

`minVal` and `maxVal` compute powers of two, which for widths of 32 bits and
more are allocated big integers; the compiled checker reads them from tables
instead (`@[csimp]`, proved equal). -/

def negPow2Table : Array Int := (Array.range 130).map fun i => -((2 : Int) ^ i)
def pow2m1Table : Array Int := (Array.range 130).map fun i => (2 : Int) ^ i - 1

def minValC (t : Target) (k : IntKind) : Int :=
  if k = .bool then 0
  else if t.isSigned k then negPow2Table[t.intWidth k - 1]?.getD (-(2 ^ (t.intWidth k - 1) : Int))
  else 0

def maxValC (t : Target) (k : IntKind) : Int :=
  if k = .bool then 1
  else if t.isSigned k then pow2m1Table[t.intWidth k - 1]?.getD ((2 ^ (t.intWidth k - 1) : Int) - 1)
  else pow2m1Table[t.intWidth k]?.getD ((2 ^ t.intWidth k : Int) - 1)

theorem getD_table (f : Nat → Int) (n : Nat) (d : Int) (hd : d = f n) :
    ((Array.range 130).map f)[n]?.getD d = f n := by
  by_cases h : n < 130 <;> simp [h, hd]

@[csimp] theorem minVal_eq_minValC : @minVal = @minValC := by
  funext t k
  simp only [minVal, minValC, negPow2Table]
  rw [getD_table (fun i => -((2 : Int) ^ i)) _ _ rfl]

@[csimp] theorem maxVal_eq_maxValC : @maxVal = @maxValC := by
  funext t k
  simp only [maxVal, maxValC, pow2m1Table]
  rw [getD_table (fun i => (2 : Int) ^ i - 1) _ _ rfl, getD_table (fun i => (2 : Int) ^ i - 1) _ _ rfl]

/-! The kernel cannot use the tables: it builds `Array.range 130` by
pushes, each of which copies the list so far, and maps over it, so the first
`Representable` it decides in a declaration costs it most of a second
(issue #410). `minValK` and `maxValK` compute the bounds as `Nat` powers of
two, which the kernel computes natively (GMP), and the compiled code reads
them from the tables (`@[csimp]`). -/

/-- `minVal`, the power a `Nat` one (`minValK_eq`). -/
def minValK (t : Target) (k : IntKind) : Int :=
  if k = .bool then 0 else if t.isSigned k then -(((2 ^ (t.intWidth k - 1) : Nat) : Int)) else 0

/-- `maxVal`, the powers `Nat` ones (`maxValK_eq`). -/
def maxValK (t : Target) (k : IntKind) : Int :=
  if k = .bool then 1
  else if t.isSigned k then (((2 ^ (t.intWidth k - 1) - 1 : Nat)) : Int)
  else (((2 ^ t.intWidth k - 1 : Nat)) : Int)

theorem minValK_eq (t : Target) (k : IntKind) : minValK t k = minVal t k := by
  simp only [minValK, minVal, Int.natCast_pow, Int.cast_ofNat_Int]

theorem maxValK_eq (t : Target) (k : IntKind) : maxValK t k = maxVal t k := by
  have h : ∀ n : Nat, (((2 ^ n - 1 : Nat)) : Int) = (2 : Int) ^ n - 1 := fun n => by
    rw [Int.ofNat_sub (Nat.one_le_two_pow), Int.natCast_pow]; rfl
  simp only [maxValK, maxVal, h]

@[csimp] theorem minValK_eq_minValC : @minValK = @minValC := by
  funext t k; rw [minValK_eq, minVal_eq_minValC]

@[csimp] theorem maxValK_eq_maxValC : @maxValK = @maxValC := by
  funext t k; rw [maxValK_eq, maxVal_eq_maxValC]

instance (priority := high) instDecidableRepresentableC {t : Target} {k : IntKind} {v : Int} :
    Decidable (Representable t k v) :=
  decidable_of_iff (minValK t k ≤ v ∧ v ≤ maxValK t k) (by
    rw [Representable, minValK_eq, maxValK_eq])

def fitsAllC (t : Target) (a b : IntKind) : Bool :=
  decide (minValC t b ≤ minValC t a ∧ maxValC t a ≤ maxValC t b)

@[csimp] theorem fitsAll_eq_fitsAllC : @fitsAll = @fitsAllC := by
  funext t a b; simp only [fitsAll, fitsAllC, minVal_eq_minValC, maxVal_eq_maxValC]

def promoteKindC (t : Target) (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then (if fitsAllC t k .int then .int else .uint) else k

@[csimp] theorem promoteKind_eq_promoteKindC : @promoteKind = @promoteKindC := by
  funext t k; simp only [promoteKind, promoteKindC, fitsAll_eq_fitsAllC]

/-- `fitsAll` for the kernel: the bounds as `Nat` powers (`minValK`,
`maxValK`) rather than `Int` ones, which the kernel computes by repeated
multiplication (issue #410). -/
def fitsAllK (t : Target) (a b : IntKind) : Bool :=
  decide (minValK t b ≤ minValK t a ∧ maxValK t a ≤ maxValK t b)

theorem fitsAllK_eq (t : Target) (a b : IntKind) : fitsAllK t a b = fitsAll t a b :=
  Bool.eq_iff_iff.2 (by simp [fitsAllK, fitsAll, minValK_eq, maxValK_eq])

/-- `promoteKind` for the kernel, through `fitsAllK` (`promoteKindK_eq`). -/
def promoteKindK (t : Target) (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then (if fitsAllK t k .int then .int else .uint) else k

theorem promoteKindK_eq (t : Target) (k : IntKind) : promoteKindK t k = promoteKind t k := by
  simp only [promoteKindK, promoteKind, fitsAllK_eq]

@[csimp] theorem promoteKindK_eq_C : @promoteKindK = @promoteKindC := by
  funext t k; rw [promoteKindK_eq, promoteKind_eq_promoteKindC]

/-! ## Type identity without building erased types

`a.erase = b.erase` is decided by comparing the two types in place, rather
than by building both erased types (which the checker would otherwise do at
almost every node). -/

mutual
def eqEraseC : CType → CType → Bool
  | .pointer a, .pointer b => eqEraseQ a b
  | .array a n, .array b m => eqEraseQ a b && decide (n = m)
  | .function f, .function g => eqEraseF f g
  | .atomic a s x, .atomic b s' y => eqEraseC a b && decide (s = s') && decide (x = y)
  | a, b => CType.beqS a b
def eqEraseQ : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => eqEraseC t t' && decide (q = q')
def eqEraseF : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    eqEraseQ r r' && eqEraseL ps ps' && decide (v = v') && decide (p = p')
def eqEraseL : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => eqEraseQ a b && eqEraseL as bs
  | _, _ => false
end

mutual
theorem eqEraseC_iff : (a b : CType) → (eqEraseC a b = true ↔ a.erase = b.erase)
  | .pointer x, b => by
    cases b <;> simp [eqEraseC, CType.erase, CType.beqS, eqEraseQ_iff x]
  | .array x n, b => by
    cases b <;> simp [eqEraseC, CType.erase, CType.beqS, eqEraseQ_iff x]
  | .function f, b => by
    cases b <;> simp [eqEraseC, CType.erase, CType.beqS, eqEraseF_iff f]
  | .atomic x s a, b => by
    cases b <;> simp [eqEraseC, CType.erase, CType.beqS, eqEraseC_iff x, and_assoc]
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b
  | .nullptr, b => by
    cases b <;> simp [eqEraseC, CType.erase, CType.beqS]
theorem eqEraseQ_iff : (a b : QualType) → (eqEraseQ a b = true ↔ a.erase = b.erase)
  | .mk t q w, .mk t' q' w' => by simp [eqEraseQ, QualType.erase, eqEraseC_iff t t']
theorem eqEraseF_iff : (a b : FunType) → (eqEraseF a b = true ↔ a.erase = b.erase)
  | .mk r ps v p, .mk r' ps' v' p' => by
    simp [eqEraseF, FunType.erase, eqEraseQ_iff r r', eqEraseL_iff ps ps', and_assoc]
theorem eqEraseL_iff : (a b : List QualType) →
    (eqEraseL a b = true ↔ QualType.eraseList a = QualType.eraseList b)
  | [], b => by cases b <;> simp [eqEraseL, QualType.eraseList]
  | x :: xs, b => by
    cases b <;> simp [eqEraseL, QualType.eraseList, eqEraseQ_iff x, eqEraseL_iff xs]
end

/-! The elaborator shares the components of types, so a type can be
exponentially larger as a tree than in memory (issue #19), and two types
built separately share nothing (issue #329). `eqEraseC` is `CType.same`
(`eqEraseC_eq_same`), which the compiled code computes with a
pointer-equality shortcut at every level and through a memo of the pairs
of nodes it has compared (`Ast.CType.sameM`), so the compiled checker
compares types with it (`@[csimp]`). -/

theorem eqEraseC_refl (a : CType) : eqEraseC a a = true := (eqEraseC_iff a a).2 rfl
theorem eqEraseQ_refl (a : QualType) : eqEraseQ a a = true := (eqEraseQ_iff a a).2 rfl

deriving instance LawfulBEq for Quals, ArrayLen, IntKind, FloatKind

theorem beq_eq_decide' {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := Bool.eq_iff_iff.2 (by simp)

mutual
theorem eqEraseC_eq_same : ∀ a b : CType, eqEraseC a b = CType.same a b
  | .pointer x, b => by cases b <;> simp [eqEraseC, CType.same, CType.beqS, eqEraseQ_eq_same x]
  | .array x n, b => by
    cases b <;> simp [beq_eq_decide', eqEraseC, CType.same, CType.beqS, eqEraseQ_eq_same x]
  | .function f, b => by cases b <;> simp [eqEraseC, CType.same, CType.beqS, eqEraseF_eq_same f]
  | .atomic x s a, b => by
    cases b <;> simp [beq_eq_decide', eqEraseC, CType.same, CType.beqS, eqEraseC_eq_same x]
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b
  | .nullptr, b => by
    cases b <;> simp [beq_eq_decide', eqEraseC, CType.same, CType.beqS]
theorem eqEraseQ_eq_same : ∀ a b : QualType, eqEraseQ a b = QualType.same a b
  | .mk t q w, .mk t' q' w' => by
    simp [beq_eq_decide', eqEraseQ, QualType.same, eqEraseC_eq_same t t']
theorem eqEraseF_eq_same : ∀ a b : FunType, eqEraseF a b = FunType.same a b
  | .mk r ps v p, .mk r' ps' v' p' => by
    simp [beq_eq_decide', eqEraseF, FunType.same, eqEraseQ_eq_same r r', eqEraseL_eq_same ps ps']
theorem eqEraseL_eq_same : ∀ a b : List QualType, eqEraseL a b = QualType.sameList a b
  | [], b => by cases b <;> simp [eqEraseL, QualType.sameList]
  | x :: xs, b => by
    cases b <;> simp [eqEraseL, QualType.sameList, eqEraseQ_eq_same x, eqEraseL_eq_same xs]
end

def eqEraseCFast (a b : CType) : Bool := CType.same a b
def eqEraseQFast (a b : QualType) : Bool := QualType.same a b

@[csimp] theorem eqEraseC_eq_fast : @eqEraseC = @eqEraseCFast := by
  funext a b; exact eqEraseC_eq_same a b
@[csimp] theorem eqEraseQ_eq_fast : @eqEraseQ = @eqEraseQFast := by
  funext a b; exact eqEraseQ_eq_same a b

/-! The kernel decides `a.erase = b.erase` through `eqEraseK`, `eqEraseC`
written with the recursors (the cost of structural recursion to the kernel:
`CType.beqK`, issue #410). It is `CType.beqK` but for the typedef names,
which it ignores. -/

/-- The `QualType.mk` case of `eqEraseK`: the typedef names are ignored. -/
def eqEraseKQmk (_ : CType) (q : Quals) (_ : Option String) (ih : CType → Bool) :
    QualType → Bool
  | .mk t' q' _ => ih t' && Quals.beqK q q'

/-- `eqEraseC` with the recursors (`eqEraseK_eq`). -/
noncomputable def eqEraseK : CType → CType → Bool :=
  @CType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic eqEraseKQmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `eqEraseQ` with the recursors (`eqEraseKQ_eq`). -/
noncomputable def eqEraseKQ : QualType → QualType → Bool :=
  @QualType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic eqEraseKQmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `eqEraseF` with the recursors (`eqEraseKF_eq`). -/
noncomputable def eqEraseKF : FunType → FunType → Bool :=
  @FunType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic eqEraseKQmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `eqEraseL` with the recursors (`eqEraseKL_eq`). -/
noncomputable def eqEraseKL : List QualType → List QualType → Bool :=
  @CType.rec_1 (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic eqEraseKQmk
    BeqK.fmk BeqK.nil BeqK.cons

mutual
theorem eqEraseK_eq : (a b : CType) → eqEraseK a b = eqEraseC a b
  | .pointer x, b => by
    cases b <;> simp only [eqEraseC, CType.beqS] <;> first | rfl | exact eqEraseKQ_eq x _
  | .array x n, b => by
    cases b <;> simp only [eqEraseC, CType.beqS] <;> first | rfl | (rw [← eqEraseKQ_eq x]; rfl)
  | .function f, b => by
    cases b <;> simp only [eqEraseC, CType.beqS] <;> first | rfl | exact eqEraseKF_eq f _
  | .atomic x s a, b => by
    cases b <;> simp only [eqEraseC, CType.beqS] <;> first | rfl | (rw [← eqEraseK_eq x]; rfl)
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b
  | .nullptr, b => by cases b <;> simp only [eqEraseC, CType.beqS] <;> rfl
theorem eqEraseKQ_eq : (a b : QualType) → eqEraseKQ a b = eqEraseQ a b
  | .mk t q w, .mk t' q' w' => by
    simp only [eqEraseQ, ← eqEraseK_eq t t', ← Quals.beqK_eq]; rfl
theorem eqEraseKF_eq : (a b : FunType) → eqEraseKF a b = eqEraseF a b
  | .mk r ps v p, .mk r' ps' v' p' => by
    simp only [eqEraseF, ← eqEraseKQ_eq r r', ← eqEraseKL_eq ps ps']; rfl
theorem eqEraseKL_eq : (a b : List QualType) → eqEraseKL a b = eqEraseL a b
  | [], b => by cases b <;> simp only [eqEraseL] <;> rfl
  | x :: xs, b => by
    cases b <;> simp only [eqEraseL] <;> first | rfl |
      (rw [← eqEraseKQ_eq x, ← eqEraseKL_eq xs]; rfl)
end

@[csimp] theorem eqEraseK_eq_fast : @eqEraseK = @eqEraseCFast := by
  funext a b; rw [eqEraseK_eq, eqEraseC_eq_fast]
@[csimp] theorem eqEraseKQ_eq_fast : @eqEraseKQ = @eqEraseQFast := by
  funext a b; rw [eqEraseKQ_eq, eqEraseQ_eq_fast]

/-- `isDefaultPromoted`, comparing in place: the promoted type of a type
the promotions leave unchanged is the type itself, so the shortcut finds
it at once. -/
def isDefaultPromotedC (t : Target) (p : Program) (ty : CType) : Bool :=
  eqEraseK (defaultPromote t p ty) ty

@[csimp] theorem isDefaultPromoted_eq_C : @isDefaultPromoted = @isDefaultPromotedC := by
  funext t p ty
  simp only [isDefaultPromoted, isDefaultPromotedC, eqEraseK_eq]
  exact Bool.eq_iff_iff.2 (by simp [eqEraseC_iff])

instance (priority := high) instDecidableEqEraseC (a b : CType) : Decidable (a.erase = b.erase) :=
  decidable_of_iff (eqEraseK a b) (by rw [eqEraseK_eq]; exact eqEraseC_iff a b)
instance (priority := high) instDecidableEqEraseQ (a b : QualType) :
    Decidable (a.erase = b.erase) :=
  decidable_of_iff (eqEraseKQ a b) (by rw [eqEraseKQ_eq]; exact eqEraseQ_iff a b)

/-! ## Allocation-free forms of type queries

`intKindOf` and `sizeOfTy` return an `Option`, which the compiled code
allocates; the checker asks these at every member and constant, and on a
large program each allocation lands on a cold part of the heap. The forms
below answer the same questions without the `Option`. -/

/-- `isCompleteObj` without building the size. -/
def isCompleteObjC (t : Target) (p : Program) : CType → Bool
  | .void | .function _ => false
  | .int _ | .float _ | .complex _ | .pointer _ | .nullptr => true
  | .enum id =>
    match p.enums[id]? with
    | some e => e.complete
    | none => false
  | .array (.mk e _ _) (.fixed _) => isCompleteObjC t p e
  | .array _ .incomplete | .array _ (.variable _) | .array _ .unspecified => false
  | .composite id =>
    match p.composites[id]? with
    | some c => c.complete
    | none => false
  | ty@(.atomic ..) => (sizeOfTy t p ty).isSome

theorem isCompleteObj_eq_C (t : Target) (p : Program) :
    ∀ ty, isCompleteObj t p ty = isCompleteObjC t p ty
  | .array (.mk e _ _) (.fixed _) => by
    rw [isCompleteObjC, ← isCompleteObj_eq_C t p e]
    simp only [isCompleteObj, sizeOfTy, Option.isSome_map]
  | .array _ .incomplete => by simp [isCompleteObj, sizeOfTy, isCompleteObjC]
  | .array _ (.variable _) => by simp [isCompleteObj, sizeOfTy, isCompleteObjC]
  | .array _ .unspecified => by simp [isCompleteObj, sizeOfTy, isCompleteObjC]
  | .enum id => by
    simp only [isCompleteObj, sizeOfTy, isCompleteObjC]
    cases p.enums[id]? <;> simp; split <;> simp_all
  | .composite id => by
    simp only [isCompleteObj, sizeOfTy, isCompleteObjC]
    cases p.composites[id]? <;> simp; split <;> simp_all
  | .void | .function _ | .int _ | .float _ | .complex _ | .pointer _ | .nullptr => by
    simp [isCompleteObj, sizeOfTy, isCompleteObjC]
  | .atomic .. => by simp [isCompleteObj, isCompleteObjC]

@[csimp] theorem isCompleteObj_eq_isCompleteObjC : @isCompleteObj = @isCompleteObjC := by
  funext t p ty; exact isCompleteObj_eq_C t p ty

/-- `isCompleteObjC` with the recursor, for the kernel (`isCompleteObjK_eq`). -/
noncomputable def isCompleteObjK (t : Target) (p : Program) : CType → Bool :=
  @CType.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Unit) (fun _ => Unit)
    false (fun _ => true)
    (fun id => match p.enums[id]? with
      | some e => e.complete
      | none => false)
    (fun _ => true) (fun _ => true) (fun _ _ => true)
    (fun _ n ih => match n with
      | .fixed _ => ih
      | _ => false)
    (fun _ _ => false)
    (fun id => match p.composites[id]? with
      | some c => c.complete
      | none => false)
    true (fun b sz al _ => (sizeOfTy t p (.atomic b sz al)).isSome) (fun _ _ _ ih => ih)
    (fun _ _ _ _ _ _ => ()) () (fun _ _ _ _ => ())

theorem isCompleteObjK_eq (t : Target) (p : Program) :
    ∀ ty, isCompleteObjK t p ty = isCompleteObj t p ty
  | .array (.mk e q w) n => by
    rw [isCompleteObj_eq_C]
    cases n <;> unfold isCompleteObjC <;>
      (try rw [← isCompleteObj_eq_C, ← isCompleteObjK_eq t p e]) <;> rfl
  | .void | .function _ | .int _ | .float _ | .complex _ | .pointer _ | .nullptr | .enum _
  | .composite _ | .atomic .. => by
    rw [isCompleteObj_eq_C]; unfold isCompleteObjC; rfl

@[csimp] theorem isCompleteObjK_eq_C : @isCompleteObjK = @isCompleteObjC := by
  funext t p ty; rw [isCompleteObjK_eq, isCompleteObj_eq_isCompleteObjC]

/-- `IntConstOK`'s condition on the type, without `intKindOf`. -/
def intConstB (t : Target) (p : Program) (v : Int) : CType → Bool
  | .nullptr => decide (v = 0)
  | .int k => decide (Representable t k v)
  | .enum id =>
    match p.enums[id]? with
    | some e => decide (Representable t e.compatible v)
    | none => false
  | _ => false

theorem intConstOK_iff {Γ : Env} {v : Int} {T : QualType} {cat : ValueCat} :
    IntConstOK Γ v T cat ↔ cat = .rvalue ∧ intConstB Γ.target Γ.prog v T.ty = true := by
  unfold IntConstOK
  rcases T with ⟨ty, q, w⟩
  simp only [QualType.ty]
  cases ty <;> simp [intConstB, intKindOf]
  case enum id => cases Γ.prog.enums[id]? <;> simp

/-! ## `tyOK` on shared types

The elaborator shares the components of types (a typedef used twice in the
type it names is the same value twice), so a type can be exponentially
larger as a tree than in memory: `typedef T0 (*T1)(T0); typedef T1
(*T2)(T1); ...` (issue #19). `tyOK` walks the tree. The compiled checker
uses `tyOKFast` instead (`@[csimp]`, proved equal), which walks it once per
distinct component: it remembers the function types it has found well
formed (`TyCache`, indexed by a hash of their first levels), and does not
walk them again. (Only a function type has more
than one component, so only through function types does the tree grow
faster than the type in memory; the other types are walked as by `tyOK`.) Components are
compared with `TypeIntern.typeEq`, which takes a pointer-equality shortcut,
so a shared component is recognised in constant time. -/

/-- A set of types, indexed by a hash of their first levels: each hash
keeps at most `TyCache.cap` types, so that a lookup compares a bounded
number of them (with `TypeIntern.typeEq`) even when many types agree in
their first levels (`int (****)[N]` for many `N`, or many function types
`void (struct sN *)`); the types beyond the bound are not added, and are
walked again when met again. -/
structure TyCache where
  m : Std.HashMap UInt64 (List QualType) := {}

def TyCache.cap : Nat := 8

/-- Whether `q`, of hash `h`, is in the set. -/
def TyCache.has (c : TyCache) (h : UInt64) (q : QualType) : Bool :=
  (c.m.getD h []).any fun e => TypeIntern.typeEq e q

/-- Add `q`, of hash `h`, unless its hash already has `cap` types. -/
def TyCache.add (c : TyCache) (h : UInt64) (q : QualType) : TyCache :=
  let l := c.m.getD h []
  if l.length < TyCache.cap then ⟨c.m.insert h (q :: l)⟩ else c

/-- Every type of the set satisfies `P`. -/
def TyCache.All (P : QualType → Prop) (c : TyCache) : Prop := ∀ h, ∀ e ∈ c.m.getD h [], P e

theorem TyCache.empty_all (P : QualType → Prop) : TyCache.All P {} := by
  intro h e he; simp at he

theorem TyCache.has_ok {P : QualType → Prop} {c : TyCache} (hc : c.All P) {h : UInt64}
    {q : QualType} (hq : c.has h q = true) : P q := by
  simp only [TyCache.has, List.any_eq_true] at hq
  obtain ⟨e, he, heq⟩ := hq
  rw [← TypeIntern.typeEq_eq heq]
  exact hc h e he

theorem TyCache.add_all {P : QualType → Prop} {c : TyCache} (hc : c.All P) (h : UInt64)
    {q : QualType} (hq : P q) : (c.add h q).All P := by
  simp only [TyCache.add]
  split
  · intro k e he
    simp only [Std.HashMap.getD_insert] at he
    split at he
    next hk =>
      rcases List.mem_cons.1 he with rfl | he
      · exact hq
      · rw [eq_of_beq hk] at he; exact hc k e he
    next => exact hc k e he
  · exact hc

/-- The function types found well formed so far (`TypeIntern.hashQ 2`). -/
abbrev TyMemo := TyCache

section
variable (t : Target) (p : Program)

mutual
/-- `tyOK`, skipping the components of the memo, and adding to it those it
finds well formed. -/
def tyOKM (M : TyMemo) : CType → Bool × TyMemo
  | .int k => (k.wf, M)
  | .enum id => (decide (id < p.enums.size), M)
  | .composite id => (decide (id < p.composites.size), M)
  | .pointer q => qtyOKM M q
  | .array q _ => qtyOKM M q
  | .function f => funTyOKM M f
  | .atomic b sz al =>
    let r := tyOKM M b
    (r.1 && atomicTyOK t p b sz al, r.2)
  | _ => (true, M)
def qtyOKM (M : TyMemo) : QualType → Bool × TyMemo
  | .mk ty qs w =>
    match ty with
    | .function _ =>
      let h := TypeIntern.hashQ 2 (.mk ty qs w)
      if M.has h (.mk ty qs w) then (true, M)
      else
        let r := tyOKM M ty
        (r.1, if r.1 then r.2.add h (.mk ty qs w) else r.2)
    | _ => tyOKM M ty
def funTyOKM (M : TyMemo) : FunType → Bool × TyMemo
  | .mk r ps _ _ =>
    let x := qtyOKM M r
    if x.1 then qtysOKM x.2 ps else (false, x.2)
def qtysOKM (M : TyMemo) : List QualType → Bool × TyMemo
  | [] => (true, M)
  | q :: qs =>
    let x := qtyOKM M q
    if x.1 then qtysOKM x.2 qs else (false, x.2)
end

/-- Every component of the memo is well formed. -/
def TyMemo.Inv (M : TyMemo) : Prop := M.All (qtyOK t p · = true)

mutual
theorem tyOKM_spec : ∀ (M : TyMemo) (ty : CType), M.Inv t p →
    (tyOKM t p M ty).1 = tyOK t p ty ∧ (tyOKM t p M ty).2.Inv t p
  | M, .pointer q, hM => by simp only [tyOKM, tyOK]; exact qtyOKM_spec M q hM
  | M, .array q _, hM => by simp only [tyOKM, tyOK]; exact qtyOKM_spec M q hM
  | M, .function f, hM => by simp only [tyOKM, tyOK]; exact funTyOKM_spec M f hM
  | M, .atomic b sz al, hM => by
    have ih := tyOKM_spec M b hM
    simp only [tyOKM, tyOK]
    exact ⟨by rw [ih.1], ih.2⟩
  | M, .void, hM | M, .int _, hM | M, .enum _, hM | M, .float _, hM | M, .complex _, hM
  | M, .composite _, hM | M, .nullptr, hM => ⟨by simp [tyOKM, tyOK], hM⟩
theorem qtyOKM_spec : ∀ (M : TyMemo) (q : QualType), M.Inv t p →
    (qtyOKM t p M q).1 = qtyOK t p q ∧ (qtyOKM t p M q).2.Inv t p
  | M, .mk ty qs w, hM => by
    have ih := tyOKM_spec M ty hM
    have key : ∀ (h : UInt64), (if M.has h (.mk ty qs w) then (true, M)
        else ((tyOKM t p M ty).1, if (tyOKM t p M ty).1 then (tyOKM t p M ty).2.add h (QualType.mk ty qs w)
          else (tyOKM t p M ty).2)).1 = qtyOK t p (.mk ty qs w) ∧
        (if M.has h (.mk ty qs w) then (true, M)
        else ((tyOKM t p M ty).1, if (tyOKM t p M ty).1 then (tyOKM t p M ty).2.add h (QualType.mk ty qs w)
          else (tyOKM t p M ty).2)).2.Inv t p := by
      intro h
      split
      next hh => exact ⟨(TyCache.has_ok hM hh).symm, hM⟩
      next =>
        refine ⟨by simp only [qtyOK]; exact ih.1, ?_⟩
        split
        next hok =>
          exact TyCache.add_all ih.2 h (by simp only [qtyOK]; rw [← ih.1]; exact hok)
        next => exact ih.2
    cases ty <;> first
      | exact key _
      | (simp only [qtyOKM, qtyOK]; exact ih)
theorem funTyOKM_spec : ∀ (M : TyMemo) (f : FunType), M.Inv t p →
    (funTyOKM t p M f).1 = funTyOK t p f ∧ (funTyOKM t p M f).2.Inv t p
  | M, .mk r ps _ _, hM => by
    have ih := qtyOKM_spec M r hM
    simp only [funTyOKM, funTyOK]
    split
    next h1 =>
      have ih2 := qtysOKM_spec _ ps ih.2
      rw [← ih.1, h1]; exact ⟨by simpa using ih2.1, ih2.2⟩
    next h1 =>
      rw [← ih.1]; exact ⟨by simp [h1], ih.2⟩
theorem qtysOKM_spec : ∀ (M : TyMemo) (l : List QualType), M.Inv t p →
    (qtysOKM t p M l).1 = qtysOK t p l ∧ (qtysOKM t p M l).2.Inv t p
  | M, [], hM => ⟨by simp [qtysOKM, qtysOK], hM⟩
  | M, q :: qs, hM => by
    have ih := qtyOKM_spec M q hM
    simp only [qtysOKM, qtysOK]
    split
    next h1 =>
      have ih2 := qtysOKM_spec _ qs ih.2
      rw [← ih.1, h1]; exact ⟨by simpa using ih2.1, ih2.2⟩
    next h1 =>
      rw [← ih.1]; exact ⟨by simp [h1], ih.2⟩
end

end

/-- `tyOK`, through the memo (which starts empty) from the outermost
function type on; above it, as `tyOK` does, without building the memo's
pairs. -/
def tyOKFast (t : Target) (p : Program) : CType → Bool
  | .int k => k.wf
  | .enum id => decide (id < p.enums.size)
  | .composite id => decide (id < p.composites.size)
  | .pointer (.mk ty _ _) => tyOKFast t p ty
  | .array (.mk ty _ _) _ => tyOKFast t p ty
  | .function f => (funTyOKM t p {} f).1
  | .atomic b sz al => tyOKFast t p b && atomicTyOK t p b sz al
  | _ => true

theorem tyOKFast_eq (t : Target) (p : Program) : ∀ ty, tyOKFast t p ty = tyOK t p ty
  | .pointer (.mk ty _ _) => by simp only [tyOKFast, tyOK, qtyOK]; exact tyOKFast_eq t p ty
  | .array (.mk ty _ _) _ => by simp only [tyOKFast, tyOK, qtyOK]; exact tyOKFast_eq t p ty
  | .function f => by
    simp only [tyOKFast, tyOK]; exact (funTyOKM_spec t p {} f (TyCache.empty_all _)).1
  | .atomic b _ _ => by simp only [tyOKFast, tyOK]; rw [tyOKFast_eq t p b]
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    simp [tyOKFast, tyOK]

@[csimp] theorem tyOK_eq_tyOKFast : @tyOK = @tyOKFast := by
  funext t p ty
  exact (tyOKFast_eq t p ty).symm

/-- `qtyOK` through `tyOKFast`: the compiled `qtyOK` calls the `tyOK`
compiled before the `@[csimp]` above (the conditions of `sizeof` and
`_Alignof` ask it). -/
def qtyOKFast (t : Target) (p : Program) (q : QualType) : Bool := tyOKFast t p q.ty

@[csimp] theorem qtyOK_eq_qtyOKFast : @qtyOK = @qtyOKFast := by
  funext t p q
  obtain ⟨ty, _, _⟩ := q
  simp only [qtyOK, qtyOKFast, QualType.ty, tyOKFast_eq]

/-- The bit-field part of `MemberWF`, for the member's integer kind. -/
def bitFieldWFB (t : Target) (C : Composite) (m : Member) (bf : BitFieldLayout)
    (k : IntKind) : Bool :=
  decide (bf.width ≤ (if k = .bool then 1 else t.intWidth k) ∧ bf.signed = t.isSigned k ∧
    bf.bitPos + bf.width ≤ 8 * bf.unitSize ∧ bf.unitOffset + bf.unitSize ≤ C.size ∧
    (bf.width > 0 → m.offset = bf.unitOffset + bf.bitPos / 8))

/-- Decide `MemberWF` without allocating for the common member types. -/
def memberWFB (t : Target) (p : Program) (C : Composite) (m : Member) : Bool :=
  tyOK t p m.type.ty && (!C.isUnion || m.offset == 0) &&
  match m.bitField with
  | none =>
    match m.type.ty with
    | .int k => decide (m.offset + (t.intLayout k).size ≤ C.size)
    | .pointer _ => decide (m.offset + t.pointer.size ≤ C.size)
    | ty =>
      match sizeOfTy t p ty with
      | some s => decide (m.offset + s ≤ C.size)
      | none => C.hasFlexibleArray && decide (m.offset ≤ C.size) &&
        match ty with
        | .array e .incomplete => isCompleteObj t p e.ty
        | _ => false
  | some bf =>
    match m.type.ty with
    | .int k => bitFieldWFB t C m bf k
    | .enum id =>
      match p.enums[id]? with
      | some e => bitFieldWFB t C m bf e.compatible
      | none => false
    | _ => false

theorem memberWFB_iff {t : Target} {p : Program} {C : Composite} {m : Member} :
    memberWFB t p C m = true ↔ MemberWF t p C m := by
  rcases m with ⟨n, ⟨ty, q, w⟩, off, bf⟩
  unfold memberWFB MemberWF
  simp only [QualType.ty]
  cases hu : C.isUnion <;> cases bf <;> cases ty <;>
    simp [sizeOfTy, intKindOf, bitFieldWFB, and_assoc, Nat.pos_iff_ne_zero, Decidable.imp_iff_not_or]
  all_goals (repeat' split) <;> simp_all [sizeOfTy, and_assoc]

instance (priority := high) instDecidableMemberWFC {t : Target} {p : Program} {C : Composite}
    {m : Member} : Decidable (MemberWF t p C m) :=
  decidable_of_iff _ memberWFB_iff

/-! ## Decidability of the local conditions -/

section
variable {Γ : Env}

/-! `NoPendingPromotion` and `IntPromotionOK` through `bitFieldReadK`,
`bitFieldRead?` with the recursors rather than well-founded recursion,
which the kernel reduces many times more slowly (issue #410). -/

/-- Decide `NoPendingPromotion` (`noPendingK_iff`). -/
def noPendingK (Γ : Env) (x : Expr) : Bool :=
  match bitFieldReadK Γ x with
  | some bf =>
    match bitFieldPromotion? Γ bf with
    | some k => decide (x.ty.ty = .int k)
    | none => true
  | none => true

theorem noPendingK_iff : noPendingK Γ x = true ↔ NoPendingPromotion Γ x := by
  simp only [noPendingK, NoPendingPromotion, bitFieldReadK_eq]
  split <;> (try split) <;> simp_all

instance (priority := high) instDecidableNoPendingPromotionK :
    Decidable (NoPendingPromotion Γ x) :=
  decidable_of_iff _ noPendingK_iff

/-- Decide `Common` (`commonK_iff`): `tyOK` and `typeBounds` with the
recursors, and the bounds looked up by `strEqK`. -/
def commonK (Γ : Env) (T : QualType) (cat : ValueCat) : Bool :=
  tyOKK Γ.target Γ.prog T.ty &&
    decide (cat = .rvalue → (T.ty = .float .longDouble → Γ.target.longDoubleValues = true) ∧
      T.ty ≠ .complex .longDouble ∧ T.ty.isAtomic = false) &&
    (typeBoundsK T.ty).all fun b => Γ.scope.any (strEqK b)

theorem commonK_iff : commonK Γ T cat = true ↔ Common Γ T cat := by
  simp only [commonK, Common, tyOKK_eq, typeBoundsK_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, strEqK_iff, exists_eq_right', and_assoc]

instance (priority := high) instDecidableCommonK : Decidable (Common Γ T cat) :=
  decidable_of_iff _ commonK_iff
instance : Decidable (IntConstOK Γ v T cat) := decidable_of_iff _ intConstOK_iff.symm
instance : Decidable (SizeofOK Γ A v T cat) := by unfold SizeofOK; infer_instance
instance : Decidable (AlignofOK Γ A v T cat) := by unfold AlignofOK; infer_instance
instance : Decidable (VlaSizeofOK Γ A sz T cat) := by unfold VlaSizeofOK; infer_instance
instance : Decidable (FloatConstOK Γ bits T cat) := by
  unfold FloatConstOK; repeat' (first | infer_instance | split)
instance : Decidable (ComplexConstOK re im T cat) := by
  unfold ComplexConstOK; repeat' (first | infer_instance | split)
instance : Decidable (ComplexPartOK x T cat) := by
  unfold ComplexPartOK; repeat' (first | infer_instance | split)
/-- Decide `ConvPairOK` (`convPairK_iff`), the integer promotions through
`promoteKindK` and type identity through `eqEraseK`. -/
def convPairK (Γ : Env) (k : ConvKind) (src dst : CType) : Bool :=
  match k with
  | .intPromotion =>
    match intKindOf Γ.prog src with
    | some s => decide (dst = .int (promoteKindK Γ.target s))
    | none => false
  | .usualArith =>
    isArithTy Γ.target Γ.prog src && isArithTy Γ.target Γ.prog dst &&
      (!isComplexTy src || isComplexTy dst) &&
      decide (commonReal Γ.target Γ.prog (corrReal src) (corrReal dst) = some (corrReal dst))
  | .assign => isArithTy Γ.target Γ.prog src && isArithTy Γ.target Γ.prog dst
  | .cast =>
    (isArithTy Γ.target Γ.prog src && isArithTy Γ.target Γ.prog dst) ||
      (eqEraseK src dst && (isPointerTy src || isCompositeTy src))
  | .toBool => isScalarTy Γ.target Γ.prog src && decide (dst = .int .bool)
  | _ => false

theorem convPairK_iff : convPairK Γ k s d = true ↔ ConvPairOK Γ k s d := by
  cases k <;> simp only [convPairK, ConvPairOK] <;> try split
  all_goals simp_all [promoteKindK_eq, eqEraseK_eq, eqEraseC_iff, Decidable.imp_iff_not_or,
    Bool.or_eq_true, Bool.and_eq_true, and_assoc]

instance (priority := high) instDecidableConvPairOKK : Decidable (ConvPairOK Γ k s d) :=
  decidable_of_iff _ convPairK_iff
instance : Decidable (IntPromotionOK Γ x T) :=
  match h : (bitFieldReadK Γ x).bind (bitFieldPromotion? Γ) with
  | some k => decidable_of_iff (T = .int k) (by
      rw [IntPromotionOK, ← bitFieldReadK_eq, h])
  | none => decidable_of_iff (ConvPairOK Γ .intPromotion x.ty.ty T) (by
      rw [IntPromotionOK, ← bitFieldReadK_eq, h])
/-- `ConvOK` decided by cases, for the kinds `convOKK` does not decide
itself. -/
instance instDecidableConvOKSpec : Decidable (ConvOK Γ k x T) := by
  unfold ConvOK; repeat' (first | infer_instance | split)

/-- Decide `ConvOK` (`convOKK_iff`): `ConvPairOK` and `IntPromotionOK`
through their deciders, completeness through `isCompleteObjK`, type
identity through `eqEraseK`; the other kinds (array and function decay,
null pointer constants, default argument promotions, `void`) through
`instDecidableConvOKSpec`. -/
def convOKK (Γ : Env) (k : ConvKind) (x : Expr) (T : QualType) : Bool :=
  match k with
  | .lvalue =>
    decide (T.quals = {}) && decide (x.cat = .lvalue) && !isArrayTy x.ty.ty &&
      eqEraseK T.ty x.ty.ty && (decide (x.ty.ty = .void) || isCompleteObjK Γ.target Γ.prog x.ty.ty)
  | .intPromotion =>
    decide (T.quals = {}) && decide (x.cat = .rvalue) && decide (IntPromotionOK Γ x T.ty)
  | .usualArith | .assign | .cast | .toBool =>
    decide (T.quals = {}) && decide (x.cat = .rvalue) && convPairK Γ k x.ty.ty T.ty
  | .pointerToInt =>
    decide (T.quals = {}) && decide (x.cat = .rvalue) && isPointerTy x.ty.ty &&
      isIntegerTy Γ.prog T.ty
  | .intToPointer =>
    decide (T.quals = {}) && decide (x.cat = .rvalue) && isIntegerTy Γ.prog x.ty.ty &&
      isPointerTy T.ty
  | .pointerToPointer =>
    decide (T.quals = {}) && decide (x.cat = .rvalue) && isPointerTy x.ty.ty && isPointerTy T.ty
  -- (The other kinds by `ConvOK`'s own decider, qualifiers included.)
  | k => decide (ConvOK Γ k x T)

theorem convOKK_iff : convOKK Γ k x T = true ↔ ConvOK Γ k x T := by
  cases k <;> simp only [convOKK, Bool.and_eq_true, decide_eq_true_eq] <;>
    simp_all [ConvOK, isCompleteObjK_eq, eqEraseK_eq, eqEraseC_iff, convPairK_iff, and_assoc]

instance (priority := high) instDecidableConvOKK : Decidable (ConvOK Γ k x T) :=
  decidable_of_iff _ convOKK_iff

instance : Decidable (CastFlagOK Γ k fc x T) := by
  unfold CastFlagOK; repeat' (first | infer_instance | split)
instance : Decidable (UnaryOK Γ op k x T cat) := by
  unfold UnaryOK; repeat' (first | infer_instance | split)
instance : Decidable (LogNotOK Γ x T cat) := by unfold LogNotOK; infer_instance
instance : Decidable (ArithOK Γ op k l r T cat) := by
  unfold ArithOK; repeat' (first | infer_instance | split)
instance : Decidable (CmpOK Γ op k l r T cat) := by
  unfold CmpOK; repeat' (first | infer_instance | split)
instance : Decidable (PtrAddOK Γ p i sz T cat) := by unfold PtrAddOK; infer_instance
instance : Decidable (LogicOK Γ l r T cat) := by unfold LogicOK; infer_instance
instance : Decidable (CondOK Γ c a b T cat) := by unfold CondOK; infer_instance
instance : Decidable (CommaOK l r T cat) := by unfold CommaOK; infer_instance
instance : Decidable (DerefOK x sub T cat) := by
  unfold DerefOK; repeat' (first | infer_instance | split)
instance : Decidable (AddrOfOK x T cat) := by unfold AddrOfOK; infer_instance
instance : Decidable (LabelAddrOK Γ f l T cat) := by unfold LabelAddrOK; split <;> infer_instance
instance : Decidable (ComputedGotoOK Γ e) := by unfold ComputedGotoOK; infer_instance
instance : Decidable (MemberOK Γ bit x c i T cat) := by
  unfold MemberOK; repeat' (first | infer_instance | split)
instance : Decidable (LvalueShapeOK Γ l) := by unfold LvalueShapeOK; infer_instance
instance : Decidable (AssignOK Γ l r T cat) := by unfold AssignOK; infer_instance
instance : Decidable (CompoundAssignOK Γ op k l r ct a b T cat) := by
  unfold CompoundAssignOK; repeat' (first | infer_instance | split)
instance : Decidable (PtrCompoundAssignOK Γ l i sz T cat) := by
  unfold PtrCompoundAssignOK; infer_instance
instance : Decidable (IntPtrFromOK fromC A) := by unfold IntPtrFromOK; infer_instance
instance : Decidable (IntPtrAddAssignOK Γ l q sz fromC T cat) := by
  unfold IntPtrAddAssignOK; infer_instance
instance : Decidable (IncDecOK Γ l k ct T cat) := by
  unfold IncDecOK; repeat' (first | infer_instance | split)
instance : Decidable (PtrIncDecOK Γ l sz T cat) := by unfold PtrIncDecOK; infer_instance
instance : Decidable (VlaBoundExprOK Γ v b e rest T cat) := by unfold VlaBoundExprOK; infer_instance
instance : Decidable (TransparentArgOK Γ a P) := by
  unfold TransparentArgOK; repeat' (first | infer_instance | split)
instance : Decidable (VaArgPackOK Γ ft n pack) := by
  unfold VaArgPackOK; repeat' (first | infer_instance | split)
/-- `isDefaultPromoted` decided by comparing in place (`isDefaultPromotedC`),
rather than by building both erased types (issue #424). -/
instance (priority := high) instDecidableIsDefaultPromotedC {t : Target} {p : Program}
    {ty : CType} : Decidable (isDefaultPromoted t p ty = true) :=
  decidable_of_iff (isDefaultPromotedC t p ty = true) (by rw [isDefaultPromoted_eq_C])

/-- `embedderOK`, with the arguments' promotions decided by `isDefaultPromotedC`
and `noPendingK`, and type identity through `eqEraseK` (`embedderOKK_eq`). -/
def embedderOKK (Γ : Env) (d : BuiltinDecl) (args : Array Expr) (T : QualType) : Bool :=
  let common := builtinCommonArgs d args
  (if d.variadic then args.size ≥ d.params.size else args.size == d.params.size) && T.quals == {} &&
  args.all (fun a => isCompleteObj Γ.target Γ.prog a.ty.ty && !isArrayTy a.ty.ty) &&
  (args.toList.drop d.params.size).all (fun a =>
    isDefaultPromotedC Γ.target Γ.prog a.ty.ty && noPendingK Γ a) &&
  (d.params.toList.zip args.toList).all (fun pa =>
    match pa.1 with
    | .typed t => eqEraseK pa.2.ty.ty t.toQualType.ty
    | .scalar => isScalarTy Γ.target Γ.prog pa.2.ty.ty
    | .common => true) &&
  (match common with
   | [] => true
   | c :: cs => isCommonTy Γ c.ty.ty && cs.all fun a => eqEraseK a.ty.ty c.ty.ty) &&
  match d.result, common with
  | .typed t, _ => eqEraseK T.ty t.toQualType.ty
  | .common, c :: _ => eqEraseK T.ty c.ty.ty
  | .common, [] => false

theorem embedderOKK_eq : embedderOKK Γ d args T = embedderOK Γ d args T := by
  have hp : ∀ (a : Expr) (i : Decidable (NoPendingPromotion Γ a)), @decide _ i = noPendingK Γ a :=
    fun a _ => Bool.eq_iff_iff.2 (by rw [noPendingK_iff]; simp)
  have he : ∀ (a b : CType) (i : Decidable (a.erase = b.erase)), @decide _ i = eqEraseK a b :=
    fun a b _ => Bool.eq_iff_iff.2 (by rw [eqEraseK_eq, eqEraseC_iff]; simp)
  simp only [embedderOKK, embedderOK, hp, he, isDefaultPromoted_eq_C]
  rfl

/-- `embedderOK` decided through `embedderOKK`. -/
instance (priority := high) instDecidableEmbedderOKK {d : BuiltinDecl} {args : Array Expr}
    {T : QualType} : Decidable (embedderOK Γ d args T = true) :=
  decidable_of_iff (embedderOKK Γ d args T = true) (by rw [embedderOKK_eq])

instance : Decidable (CallOK Γ fn args ft T cat) := by unfold CallOK; infer_instance
instance : Decidable (GeneratedCallOK Γ fn ft g) := by unfold GeneratedCallOK; infer_instance
instance : Decidable (MemcpyConstSizeOK Γ n) := by
  unfold MemcpyConstSizeOK; repeat' (first | infer_instance | split)
instance : Decidable (BuiltinOK Γ b args name T cat) := by
  unfold BuiltinOK; repeat' (first | infer_instance | split)
instance : Decidable (VaArgOK Γ ap T cat) := by unfold VaArgOK; infer_instance
instance : Decidable (AtomicObjOK Γ x) := by
  unfold AtomicObjOK; repeat' (first | infer_instance | split)
instance : Decidable (AtomicLoadOK Γ x o T cat) := by unfold AtomicLoadOK; infer_instance
instance : Decidable (AtomicStoreOK Γ x v o b T cat) := by unfold AtomicStoreOK; infer_instance
instance : Decidable (AtomicExchangeOK Γ x v b T cat) := by unfold AtomicExchangeOK; infer_instance
instance : Decidable (RMWOpOK Γ op A v) := by
  unfold RMWOpOK; repeat' (first | infer_instance | split)
instance : Decidable (AtomicRMWOK Γ op x v T cat) := by unfold AtomicRMWOK; infer_instance
instance : Decidable (AtomicCmpxchgOK Γ x e d s f b wb T cat) := by unfold AtomicCmpxchgOK; infer_instance
instance : Decidable (FenceOK T cat) := by unfold FenceOK; infer_instance
instance : Decidable (StmtExprValueOK v T cat) := by
  unfold StmtExprValueOK; repeat' (first | infer_instance | split)
instance : Decidable (StoreOK Γ O path v) := by
  unfold StoreOK; repeat' (first | infer_instance | split)
instance : Decidable (StringStepOK Γ O path units count) := by
  unfold StringStepOK; repeat' (first | infer_instance | split)
instance : Decidable (CondExprOK Γ c) := by unfold CondExprOK; infer_instance
instance : Decidable (CompositeWF t p C) := by unfold CompositeWF; infer_instance
instance : Decidable (EnumWF t e) := by unfold EnumWF; infer_instance
instance : Decidable (StringWF t s) := by unfold StringWF; infer_instance

end

/-! ## Errors -/

/-- A checker failure: what failed, and where. A failure on elaborator output
is a frontend bug. -/
structure CheckError where
  loc : Option SrcPos
  msg : String
  deriving Repr, Inhabited, BEq

instance : ToString CheckError where
  toString e := match e.loc with
    | some l => s!"{l}: internal error (checker): {e.msg}"
    | none => s!"internal error (checker): {e.msg}"

abbrev Check := Except CheckError Unit

def failAt (loc : Option SrcPos) (msg : String) : Check := .error ⟨loc, msg⟩

/-- Require a condition. Inlined as a macro, so that the message is built
only on failure. -/
@[macro_inline] def req (b : Bool) (loc : Option SrcPos) (msg : String) : Check :=
  if b then .ok () else failAt loc msg

/-- `req` with a message computed only on failure. -/
def reqL (b : Bool) (loc : Option SrcPos) (msg : Unit → String) : Check :=
  if b then .ok () else failAt loc (msg ())

/-! ## Helpers -/

/-- Insert names into a set, failing on a name already present (or
repeated). -/
def insertFresh (s : KSet) : List String → Option KSet
  | [] => some s
  | x :: xs => if s.contains x then none else insertFresh (s.insert x) xs

/-- The first element of a list that occurs earlier in it (or in `s`). -/
def firstDup (s : KSet) : List String → Option String
  | [] => none
  | x :: xs => if s.contains x then some x else firstDup (s.insert x) xs

/-- Check every element of a list. -/
def forAllL (f : α → Check) : List α → Check
  | [] => .ok ()
  | x :: xs => do f x; forAllL f xs

mutual
/-- Whether some part of a type is `const` (`ConstWithin`), given for each
composite whether some part of one of its members is (`T`; `true` for a
composite out of its range). -/
def constTyB (T : Array Bool) : QualType → Bool
  | .mk ty q _ => q.const || constCTyB T ty
/-- `constTyB` of an unqualified type. -/
def constCTyB (T : Array Bool) : CType → Bool
  | .array e _ => constTyB T e
  | .composite c => T[c]?.getD true
  | .atomic b _ _ => constCTyB T b
  | _ => false
end

/-- The state of the depth-first walk of the composites by by-value
containment (`rankVisit`): for each composite, 0 if unvisited, 1 while on
the walk's path, and `r + 2` when finished with rank `r`; and whether some
part of it is `const`, set when it is finished. -/
structure RankSt where
  state : Array Nat
  const : Array Bool

/-- Visit composite `c` (at most `fuel` deep): finish the composites it
contains by value, then `c`, one above the highest of them, computing its
`const` entry from theirs. On a cycle the ranks come out inconsistent,
which `acyclicB` rejects. -/
def rankVisit (p : Program) : Nat → Nat → RankSt → RankSt
  | 0, _, s => s
  | fuel + 1, c, s =>
    if s.state[c]?.getD 1 != 0 then s else
    match p.composites[c]? with
    | none => s
    | some C =>
      let s := { s with state := s.state.set! c 1 }
      let s := C.members.foldl (fun s m =>
        match valueComposite? m.type.ty with
        | some d => rankVisit p fuel d s
        | none => s) s
      let r := C.members.foldl (fun r m =>
        match valueComposite? m.type.ty with
        | some d => max r ((s.state[d]?.getD 2) - 1)
        | none => r) 0
      let k := C.members.any fun m => constTyB s.const m.type
      { state := s.state.set! c (r + 2), const := s.const.set! c k }

/-- The walk over every composite. -/
def compositeRanks (p : Program) : RankSt :=
  let n := p.composites.size
  (List.range n).foldl (fun s c => rankVisit p (n + 1) c s)
    { state := Array.replicate n 0, const := Array.replicate n false }

/-- The rank of a composite after the walk. -/
def RankSt.rank (s : RankSt) (c : Nat) : Nat := s.state[c]?.getD 0 - 2

/-- Decide that `rank` witnesses `CompositesAcyclic` (`acyclicB_sound`). -/
def acyclicB (p : Program) (rank : Nat → Nat) : Bool :=
  (List.range p.composites.size).all fun c =>
    match p.composites[c]? with
    | some C => C.members.toList.all fun m =>
        match valueComposite? m.type.ty with
        | some d => decide (rank d < rank c)
        | none => true
    | none => true

/-- One round of computing the composites with a `const` part. -/
def constStep (p : Program) (T : Array Bool) : Array Bool :=
  p.composites.map fun C => C.members.any fun m => constTyB T m.type

/-- For each composite, whether some part of it is `const`: as computed by
the walk `compositeRanks`, in containment order, if it is a fixed point of
`constStep` (which marks every composite with a member with a `const` part:
`constTable_stable`); otherwise (only for cyclic containment, which the
checker rejects) every composite, which only makes the checker stricter.
Linear in the size of the composite table. -/
def constTable (p : Program) : Array Bool :=
  let T := (compositeRanks p).const
  if constStep p T == T then T else Array.replicate p.composites.size true

mutual
/-- Decide `Compatible` (sound: `compatB_sound`): two types with
components are compatible when their components are (which two types of
the same erasure are, `Compatible.same`), and two without when they have
the same erasure, are an enumerated type and its compatible integer
type, or are the entries of a linked program's structure or union that
separate units declare (`Compatible.linkedTag`). -/
def compatB (t : Target) (p : Program) : CType → CType → Bool
  | .enum e, .int k => decide (intKindOf p (.enum e) = some k)
  | .int k, .enum e => decide (intKindOf p (.enum e) = some k)
  | .pointer (.mk x xq _), .pointer (.mk y yq _) => decide (xq.cvr = yq.cvr) && compatB t p x y
  | .array (.mk x xq _) n, .array (.mk y yq _) m =>
    decide (xq.cvr = yq.cvr) && compatB t p x y &&
      decide (n = m ∨ n = .incomplete ∨ m = .incomplete ∨ n.nonConst ∨ m.nonConst)
  | .atomic x xs _, .atomic y ys _ => decide (xs = ys) && compatB t p x y || p.linkedTagCompatTy x y
  | .function (.mk (.mk r rq _) ps v pr), .function (.mk (.mk r' rq' _) qs v' pr') =>
    decide (rq.cvr = rq'.cvr) && compatB t p r r' &&
    match pr, pr' with
    | true, true => decide (v = v') && compatParamsB t p ps qs
    | false, false => true
    | true, false => !v && ps.all fun q => decide (SelfPromoting t p q.ty)
    | false, true => !v' && qs.all fun q => decide (SelfPromoting t p q.ty)
  | a, b => eqEraseK a b || p.linkedTagCompatTy a b

/-- Decide `ParamsCompatible`. -/
def compatParamsB (t : Target) (p : Program) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk a _ _ :: as, .mk b _ _ :: bs => compatB t p a b && compatParamsB t p as bs
  | _, _ => false
end

mutual
theorem compatB_refl (t : Target) (p : Program) : ∀ a : CType, compatB t p a a = true
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    simp [compatB, eqEraseK_eq, eqEraseC_refl]
  | .pointer (.mk x _ _) => by simp [compatB, compatB_refl t p x]
  | .array (.mk x _ _) _ => by simp [compatB, compatB_refl t p x]
  | .atomic x _ _ => by simp [compatB, compatB_refl t p x]
  | .function (.mk (.mk r _ _) ps _ pr) => by
    cases pr <;> simp [compatB, compatB_refl t p r, compatParamsB_refl t p ps]
theorem compatParamsB_refl (t : Target) (p : Program) :
    ∀ l : List QualType, compatParamsB t p l l = true
  | [] => by simp [compatParamsB]
  | .mk a _ _ :: as => by simp [compatParamsB, compatB_refl t p a, compatParamsB_refl t p as]
end

/-- What the walks of `compatBM` return: the memo, and the result. -/
abbrev CompatBRes (t : Target) (p : Program) (x : Bool) := PairRes (compatB t p) x

mutual
/-- `compatB`, with the pointer-equality shortcut at every type
(`PairMemo.sameOr`), and each pair of the components of function types
through the memo (`PairMemo.part`): on two chains of typedefs built
separately, the return type and the parameters of one level are the same
pair of nodes (issue #329). (Each a `partial def` whose result carries its
proof.) -/
partial def compatBM (t : Target) (p : Program) (S : Squash (PairMemo (compatB t p)))
    (a b : CType) : CompatBRes t p (compatB t p a b) :=
  PairMemo.sameOr (fun _ => true) (compatB_refl t p) S a b fun _ =>
    match a, b with
    | .pointer (.mk x xq xw), .pointer (.mk y yq yw) =>
      if h : xq.cvr = yq.cvr then
        let r := compatBM t p S x y
        ⟨r.1, by simp [compatB, r.2, h]⟩
      else ⟨(S, false), by simp [compatB, h]⟩
    | .array (.mk x xq xw) n, .array (.mk y yq yw) m =>
      if h : xq.cvr = yq.cvr ∧ (n = m ∨ n = .incomplete ∨ m = .incomplete ∨ n.nonConst ∨ m.nonConst) then
        let r := compatBM t p S x y
        ⟨r.1, by simp only [compatB, r.2, h, decide_true, Bool.true_and, Bool.and_true]⟩
      else ⟨(S, false), by
        simp only [compatB]
        by_cases h1 : xq.cvr = yq.cvr <;> simp_all⟩
    | .atomic x xs xa, .atomic y ys ya =>
      if h : xs = ys then
        let r := compatBM t p S x y
        ⟨(r.1.1, r.1.2 || p.linkedTagCompatTy x y), by simp [compatB, r.2, h]⟩
      else ⟨(S, p.linkedTagCompatTy x y), by simp [compatB, h]⟩
    | .function (.mk (.mk r rq rw) ps v pr), .function (.mk (.mk r' rq' rw') qs v' pr') =>
      if h : rq.cvr = rq'.cvr then
        let rr := compatBPart t p S r r'
        if hr : rr.1.2 = true then
          match pr, pr' with
          | true, true =>
            if hv : v = v' then
              let rl := compatParamsBM t p rr.1.1 ps qs
              ⟨rl.1, by simp [compatB, ← rr.2, hr, h, hv, rl.2]⟩
            else ⟨(rr.1.1, false), by simp [compatB, hv]⟩
          | false, false => ⟨(rr.1.1, true), by simp [compatB, ← rr.2, hr, h]⟩
          | true, false =>
            ⟨(rr.1.1, !v && ps.all fun q => decide (SelfPromoting t p q.ty)), by
              simp [compatB, ← rr.2, hr, h]⟩
          | false, true =>
            ⟨(rr.1.1, !v' && qs.all fun q => decide (SelfPromoting t p q.ty)), by
              simp [compatB, ← rr.2, hr, h]⟩
        else ⟨(rr.1.1, false), by simp [compatB, ← rr.2, hr]⟩
      else ⟨(S, false), by simp [compatB, h]⟩
    | a, b => ⟨(S, compatB t p a b), rfl⟩

/-- A component of a function type: types without components directly,
others through the memo. -/
partial def compatBPart (t : Target) (p : Program) (S : Squash (PairMemo (compatB t p)))
    (a b : CType) : CompatBRes t p (compatB t p a b) :=
  PairMemo.part (fun _ => true) (compatB_refl t p) S a b (fun _ => ⟨compatB t p a b, rfl⟩)
    fun S => compatBM t p S a b

partial def compatParamsBM (t : Target) (p : Program) (S : Squash (PairMemo (compatB t p)))
    (l l' : List QualType) : CompatBRes t p (compatParamsB t p l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [compatParamsB]⟩
  | .mk a _ _ :: as, .mk b _ _ :: bs =>
    let r := compatBPart t p S a b
    if hr : r.1.2 = true then
      let rs := compatParamsBM t p r.1.1 as bs
      ⟨rs.1, by simp [compatParamsB, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [compatParamsB, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [compatParamsB]⟩
end

/-- `compatB`, through a memo of its own (`compatBM`). -/
def compatBF (t : Target) (p : Program) (a b : CType) : { r : Bool // r = compatB t p a b } :=
  ⟨(compatBM t p default a b).1.2, (compatBM t p default a b).2⟩

/-- Whether a type is a function type whose components are not all flat
(`FunType.isFlatParts`). -/
@[inline] def isDeepFun : CType → Bool
  | .function f => !f.isFlatParts
  | _ => false

mutual
/-- `compatB`, with the pointer-equality shortcut at every type, and the
function types whose components are not all flat through the memo, one
for each (`compatBF`), from there on: most types are small, and compared
directly. -/
def compatBP (t : Target) (p : Program) (a b : CType) : { r : Bool // r = compatB t p a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) (compatB_refl t p) a b fun _ =>
    if isDeepFun a then compatBF t p a b else
    match a, b with
    | .pointer (.mk x xq _), .pointer (.mk y yq _) =>
      ⟨decide (xq.cvr = yq.cvr) && (compatBP t p x y).1, by simp [compatB, (compatBP t p x y).2]⟩
    | .array (.mk x xq _) n, .array (.mk y yq _) m =>
      ⟨decide (xq.cvr = yq.cvr) && (compatBP t p x y).1 &&
        decide (n = m ∨ n = .incomplete ∨ m = .incomplete ∨ n.nonConst ∨ m.nonConst), by
        simp [compatB, (compatBP t p x y).2]⟩
    | .atomic x xs _, .atomic y ys _ =>
      ⟨decide (xs = ys) && (compatBP t p x y).1 || p.linkedTagCompatTy x y, by
        simp [compatB, (compatBP t p x y).2]⟩
    | .function (.mk (.mk r rq _) ps v pr), .function (.mk (.mk r' rq' _) qs v' pr') =>
      ⟨decide (rq.cvr = rq'.cvr) && (compatBP t p r r').1 &&
        (match pr, pr' with
         | true, true => decide (v = v') && (compatParamsBP t p ps qs).1
         | false, false => true
         | true, false => !v && ps.all fun q => decide (SelfPromoting t p q.ty)
         | false, true => !v' && qs.all fun q => decide (SelfPromoting t p q.ty)), by
        cases pr <;> cases pr' <;> simp [compatB, (compatBP t p r r').2, (compatParamsBP t p ps qs).2]⟩
    | a, b => ⟨compatB t p a b, rfl⟩
termination_by structural a
def compatParamsBP (t : Target) (p : Program) :
    (l l' : List QualType) → { r : Bool // r = compatParamsB t p l l' }
  | [], [] => ⟨true, by simp [compatParamsB]⟩
  | .mk a _ _ :: as, .mk b _ _ :: bs =>
    ⟨(compatBP t p a b).1 && (compatParamsBP t p as bs).1, by
      simp [compatParamsB, (compatBP t p a b).2, (compatParamsBP t p as bs).2]⟩
  | [], _ :: _ | _ :: _, [] => ⟨false, by simp [compatParamsB]⟩
termination_by structural l => l
end

/-- `compatB` by `compatBP`: what the compiled checker computes
(`@[csimp]`). -/
def compatBFast (t : Target) (p : Program) (a b : CType) : Bool := (compatBP t p a b).1

@[csimp] theorem compatB_eq_fast : @compatB = @compatBFast := by
  funext t p a b; exact (compatBP t p a b).2.symm

/-- Decide `PointeesCompatible`. -/
def ptrPairCompat (t : Target) (p : Program) : CType → CType → Bool
  | .pointer a, .pointer b => compatB t p a.ty b.ty
  | _, _ => false

/-- No two of the ranges overlap: each has `lo ≤ hi`, and sorted by `lo`
each ends before the next begins. -/
def chainB : List (Int × Int) → Bool
  | a :: b :: rest => decide (a.2 < b.1) && chainB (b :: rest)
  | _ => true

/-- No two of the ranges overlap, and each has `lo ≤ hi`: as the kernel
decides it, pair by pair (it does not reduce `List.mergeSort`, which is
defined by well-founded recursion; issue #253). The compiled code sorts
(`rangesDisjointBFast`). -/
def rangesDisjointB (rs : List (Int × Int)) : Bool :=
  rs.all (fun r => decide (r.1 ≤ r.2)) && decide (rs.Pairwise fun a b => a.2 < b.1 ∨ b.2 < a.1)

/-- `rangesDisjointB` in `O(n log n)`: sorted by `lo`, each range ends
before the next begins. -/
def rangesDisjointBFast (rs : List (Int × Int)) : Bool :=
  rs.all (fun r => decide (r.1 ≤ r.2)) && chainB (rs.mergeSort fun a b => decide (a.1 ≤ b.1))

theorem chainB_pairwise : ∀ (l : List (Int × Int)), (∀ r ∈ l, r.1 ≤ r.2) → chainB l = true →
    l.Pairwise (fun a b => a.2 < b.1)
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: rest, hl, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hrest⟩ := h
    have ih := chainB_pairwise (b :: rest) (fun r hr => hl r (List.mem_cons_of_mem _ hr)) hrest
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hab
    · have hbc := (List.pairwise_cons.1 ih).1 c hc
      have := hl b (by simp)
      omega

theorem chainB_of_pairwise : ∀ (l : List (Int × Int)), (∀ r ∈ l, r.1 ≤ r.2) →
    l.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) →
    l.Pairwise (fun a b => a.2 < b.1 ∨ b.2 < a.1) → chainB l = true
  | [], _, _, _ | [_], _, _, _ => rfl
  | a :: b :: rest, hl, hs, hd => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq]
    have hab := (List.pairwise_cons.1 hs).1 b (by simp)
    have dab := (List.pairwise_cons.1 hd).1 b (by simp)
    have hb := hl b (by simp)
    simp only [decide_eq_true_eq] at hab
    refine ⟨by omega, chainB_of_pairwise (b :: rest) (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      (List.pairwise_cons.1 hs).2 (List.pairwise_cons.1 hd).2⟩

@[csimp] theorem rangesDisjointB_eq_rangesDisjointBFast : @rangesDisjointB = @rangesDisjointBFast := by
  funext rs
  simp only [rangesDisjointB, rangesDisjointBFast]
  cases hle : rs.all (fun r => decide (r.1 ≤ r.2))
  · rfl
  simp only [Bool.true_and]
  simp only [List.all_eq_true, decide_eq_true_eq] at hle
  have hp := List.mergeSort_perm rs (fun a b => decide (a.1 ≤ b.1))
  have hle' : ∀ r ∈ rs.mergeSort (fun a b => decide (a.1 ≤ b.1)), r.1 ≤ r.2 :=
    fun r hr => hle r (hp.mem_iff.1 hr)
  have symm : ∀ {x y : Int × Int}, (x.2 < y.1 ∨ y.2 < x.1) → (y.2 < x.1 ∨ x.2 < y.1) :=
    fun h => h.symm
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · intro hd
    exact chainB_of_pairwise _ hle'
      (List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) rs)
      ((hp.pairwise_iff symm).2 hd)
  · intro hc
    exact (hp.pairwise_iff symm).1 ((chainB_pairwise _ hle' hc).imp Or.inl)

/-! ## Contents of static initialisers without sorting

`contents` (`WellTyped`) sorts the writes of an initialiser by position.
The writes that `typedWrites` and `flatWrites` produce are already in
descending order of position, except for short ascending runs (the bytes of
an address, of a bit-field). `runsAsc` reverses the list and those runs in
one pass; when the result is strictly ascending, it is the sorted list
(`contents_of_strictAsc`), and no write needs merging with another. Otherwise
(two writes of one byte, from bit-fields sharing it) `initAgreesB` sorts as
`contents` does. -/

/-- The writes of `l`, reversed, with each maximal strictly ascending run
kept in its order, onto `out`; `run` is the current run, last first. -/
def runsAsc (run out : List Write) : List Write → List Write
  | [] => run.reverse ++ out
  | w :: rest =>
    match run with
    | r :: _ => if r.pos < w.pos then runsAsc (w :: run) out rest else runsAsc [w] (run.reverse ++ out) rest
    | [] => runsAsc [w] out rest

/-- Positions strictly ascending. -/
def strictAsc : List Write → Bool
  | a :: b :: rest => decide (a.pos < b.pos) && strictAsc (b :: rest)
  | _ => true

/-- The nonzero cells of a list of writes, with their positions: what
`contents` gives for a sorted list with no two writes of one byte. -/
def nzCells (A : List Write) : List (Nat × Cell) :=
  (A.filter fun w => w.cell ≠ .byte 0).map fun w => (w.pos, w.cell)

/-- `l` without its leading writes of zero bytes. -/
def dropZ : List Write → List Write
  | [] => []
  | l@(a :: as) => if a.cell = .byte 0 then dropZ as else l

/-- `nzCells A = nzCells B`, without building either (`eqNZ_sound`). -/
def eqNZ : List Write → List Write → Bool
  | [], bs => (dropZ bs).isEmpty
  | a :: as, bs =>
    if a.cell = .byte 0 then eqNZ as bs
    else match dropZ bs with
      | b :: bs' => decide (a.pos = b.pos) && decide (a.cell = b.cell) && eqNZ as bs'
      | [] => false

section
variable (t : Target) (p : Program)

/-- `scalarWrites`, comparing the types in place (`eqEraseC`) rather than
building both erased types: erasing a type that shares its components
builds the tree, exponentially larger than the type in memory (issue
#19). -/
def scalarWritesC (T : CType) (pos : Nat) (e : Expr) : Option (List Write) :=
  if e.ty.ty.erase ≠ T.nonAtomic.erase then none else
  let ptr (a : Expr) : Option (List Write) :=
    match ptrVal t p true addrFuel a with
    | some (.int v) => some (bytesAt pos (leBytes t.pointer.size (toBits (8 * t.pointer.size) v)) [])
    | some (.addr s o) => if t.pointer.size = 8 then some (relocAt pos s o) else none
    | some (.label f l) => if t.pointer.size = 8 then some (labelAt pos f l) else none
    | none => none
  match T.nonAtomic with
  | .float .float =>
    match e.node with
    | .floatConst (.binary32 b) => some (bytesAt pos (leBytes 4 b.toNat) [])
    | _ => none
  | .float .double =>
    match e.node with
    | .floatConst (.binary64 b) => some (bytesAt pos (leBytes 8 b.toNat) [])
    | _ => none
  | .float .longDouble =>
    match e.node with
    | .floatConst v =>
      if t.longDoubleValues && v.format = t.floatFormat .longDouble then
        some (bytesAt pos (leBytes (t.floatLayout .longDouble).size v.toNat) [])
      else none
    | _ => none
  | .complex .float =>
    match e.node with
    | .complexConst (.binary32 re) (.binary32 im) =>
      some (bytesAt (pos + 4) (leBytes 4 im.toNat) (bytesAt pos (leBytes 4 re.toNat) []))
    | _ => none
  | .complex .double =>
    match e.node with
    | .complexConst (.binary64 re) (.binary64 im) =>
      some (bytesAt (pos + 8) (leBytes 8 im.toNat) (bytesAt pos (leBytes 8 re.toNat) []))
    | _ => none
  | .pointer _ => ptr e
  | .nullptr =>
    match ptrVal t p true addrFuel e with
    | some (.int 0) => some []
    | _ => none
  | ty =>
    match intKindOf p ty, e.node with
    | some k, .intConst v =>
      let n := (t.intLayout k).size
      some (bytesAt pos (leBytes n (toBits (8 * n) v)) [])
    | some k, .conv .pointerToInt a _ _ _ =>
      if (t.intLayout k).size = t.pointer.size then ptr a else none
    | some .bool, .conv .toBool a _ _ _ => (ptrTruth t p a).map fun v => bytesAt pos [v] []
    | _, _ => none

@[csimp] theorem scalarWrites_eq_scalarWritesC : @scalarWrites = @scalarWritesC := by
  funext t p T pos e
  simp only [scalarWrites, scalarWritesC]
  congr 1

/-! The checker's walks over a static initialiser ask whether a symbol is an
undefined weak one of `wk`, the set `checkWellTyped` builds once
(`weakUndefinedSymbols`), and not of the program: `ptrVal` (its code,
`ptrValT`) asks the program once per evaluation, scanning its objects and
functions (`anyWeak`), so that checking took time the number of
initialisers with a pointer conditional times the number of symbols
(40000 initialisers `&g ? &g : 0` took 3.25 s, #553). With `wk` the
undefined weak symbols, each is the specification's
(`scalarWritesW_weakUndefined`, `bitFieldInitW_weakUndefined`). -/

/-- `ptrTruth`, with `wk` in place of `weakUndefined p` (`ptrValW`). -/
def ptrTruthW (wk : String → Bool) (a : Expr) : Option Nat :=
  match ptrValW t p wk true addrFuel a with
  | some (.int v) => some (if v = 0 then 0 else 1)
  | some (.addr _ _) | some (.label ..) => some 1
  | none => none

/-- `scalarWrites` (as `scalarWritesC`), with `wk` in place of
`weakUndefined p` (`ptrValW`). -/
def scalarWritesW (wk : String → Bool) (T : CType) (pos : Nat) (e : Expr) : Option (List Write) :=
  if e.ty.ty.erase ≠ T.nonAtomic.erase then none else
  let ptr (a : Expr) : Option (List Write) :=
    match ptrValW t p wk true addrFuel a with
    | some (.int v) => some (bytesAt pos (leBytes t.pointer.size (toBits (8 * t.pointer.size) v)) [])
    | some (.addr s o) => if t.pointer.size = 8 then some (relocAt pos s o) else none
    | some (.label f l) => if t.pointer.size = 8 then some (labelAt pos f l) else none
    | none => none
  match T.nonAtomic with
  | .float .float =>
    match e.node with
    | .floatConst (.binary32 b) => some (bytesAt pos (leBytes 4 b.toNat) [])
    | _ => none
  | .float .double =>
    match e.node with
    | .floatConst (.binary64 b) => some (bytesAt pos (leBytes 8 b.toNat) [])
    | _ => none
  | .float .longDouble =>
    match e.node with
    | .floatConst v =>
      if t.longDoubleValues && v.format = t.floatFormat .longDouble then
        some (bytesAt pos (leBytes (t.floatLayout .longDouble).size v.toNat) [])
      else none
    | _ => none
  | .complex .float =>
    match e.node with
    | .complexConst (.binary32 re) (.binary32 im) =>
      some (bytesAt (pos + 4) (leBytes 4 im.toNat) (bytesAt pos (leBytes 4 re.toNat) []))
    | _ => none
  | .complex .double =>
    match e.node with
    | .complexConst (.binary64 re) (.binary64 im) =>
      some (bytesAt (pos + 8) (leBytes 8 im.toNat) (bytesAt pos (leBytes 8 re.toNat) []))
    | _ => none
  | .pointer _ => ptr e
  | .nullptr =>
    match ptrValW t p wk true addrFuel e with
    | some (.int 0) => some []
    | _ => none
  | ty =>
    match intKindOf p ty, e.node with
    | some k, .intConst v =>
      let n := (t.intLayout k).size
      some (bytesAt pos (leBytes n (toBits (8 * n) v)) [])
    | some k, .conv .pointerToInt a _ _ _ =>
      if (t.intLayout k).size = t.pointer.size then ptr a else none
    | some .bool, .conv .toBool a _ _ _ => (ptrTruthW t p wk a).map fun v => bytesAt pos [v] []
    | _, _ => none

/-- `bitFieldInit`, with `wk` in place of `weakUndefined p` (`ptrValW`). -/
def bitFieldInitW (wk : String → Bool) (base : Nat) (m : Member) (bf : BitFieldLayout) :
    StaticInit → Option (List Write)
  | .zero => some []
  | .scalar e =>
    if e.ty.ty.erase = m.type.ty.erase then
      match e.node with
      | .intConst v => some (bitFieldWrites base bf v)
      | .conv .toBool a _ _ _ =>
        if m.type.ty = .int .bool then (ptrTruthW t p wk a).map fun v => bitFieldWrites base bf v else none
      | .conv .pointerToInt a _ _ _ =>
        match intKindOf p m.type.ty with
        | some k =>
          if (t.intLayout k).size = t.pointer.size ∧ t.pointer.size = 8 ∧
              bf.width = 8 * t.pointer.size ∧ bf.bitPos % 8 = 0 then
            match ptrValW t p wk true addrFuel a with
            | some (.addr s o) => some (relocAt (base + bf.unitOffset + bf.bitPos / 8) s o)
            | some (.label f l) => some (labelAt (base + bf.unitOffset + bf.bitPos / 8) f l)
            | _ => none
          else none
        | none => none
      | _ => none
    else none
  | _ => none

theorem ptrTruthW_weakUndefined : ptrTruthW t p (weakUndefined p) = ptrTruth t p := by
  funext a
  rw [ptrTruthW, ptrTruth, (ptrValW_weakUndefined t p).2]
  rcases ptrVal t p true addrFuel a with _ | (_ | _ | _) <;> rfl

theorem scalarWritesW_weakUndefined : scalarWritesW t p (weakUndefined p) = scalarWrites t p := by
  funext T pos e
  simp only [scalarWritesW, scalarWrites, ptrTruthW_weakUndefined, (ptrValW_weakUndefined t p).2]
  congr 1

theorem bitFieldInitW_weakUndefined : bitFieldInitW t p (weakUndefined p) = bitFieldInit t p := by
  funext base m bf x
  cases x <;> simp only [bitFieldInitW, bitFieldInit, ptrTruthW_weakUndefined, (ptrValW_weakUndefined t p).2]
  congr 1

/-! The walks over static initialisers below recurse on an element of an
array, and along the array; their measure is a size (`sizeOf` of the
initialiser, or of the elements from `i` on), a single `Nat`, so that they
are defined by `WellFounded.Nat.fix`, which the kernel reduces (issue
#253), and not by a lexicographic order, which it does not. -/

theorem sizeOf_getElem_lt_drop {α : Type} [SizeOf α] (xs : Array α) (i : Nat) (h : i < xs.size) :
    sizeOf xs[i] < sizeOf (xs.toList.drop i) := by
  rw [List.drop_eq_getElem_cons (l := xs.toList) (by simpa using h)]
  simp only [List.cons.sizeOf_spec, Array.getElem_toList]
  omega

theorem sizeOf_drop_succ_lt {α : Type} [SizeOf α] (xs : Array α) (i : Nat) (h : i < xs.size) :
    sizeOf (xs.toList.drop (i + 1)) < sizeOf (xs.toList.drop i) := by
  have e : xs.toList.drop i = xs.toList[i]'(by simpa using h) :: xs.toList.drop (i + 1) :=
    List.drop_eq_getElem_cons _
  rw [e]
  simp only [List.cons.sizeOf_spec]
  omega

theorem sizeOf_toList_lt {α : Type} [SizeOf α] (xs : Array α) : sizeOf xs.toList < sizeOf xs := by
  cases xs; simp

/-- The decrease of the measures of the walks over static initialisers. -/
macro "init_decreasing" : tactic => `(tactic| (
  all_goals first
    | exact sizeOf_getElem_lt_drop _ _ ‹_›
    | exact sizeOf_drop_succ_lt _ _ ‹_›
    | (simp only [List.drop_zero, StaticInit.array.sizeOf_spec, StaticInit.struct.sizeOf_spec,
        StaticInit.union.sizeOf_spec]
       first | (have := sizeOf_toList_lt (α := StaticInit) ‹_›; omega) | omega)))

variable (wk : String → Bool)

mutual
/-- `typedWrites`, iterating over the arrays of the initialiser in place
rather than converting them to lists, and with `wk` in place of
`weakUndefined p` (`typedWritesA_eq`). -/
def typedWritesA : CType → Nat → StaticInit → Option (List Write)
  | _, _, .zero => some []
  | T, pos, .scalar e => scalarWritesW t p wk T pos e
  | T, pos, .string units =>
    match T.nonAtomic with
    | .array el (.fixed n) =>
      match intKindOf p el.ty with
      | some k =>
        if isStringElemKind t k && unitsFit t k units && units.size ≤ n then
          some (unitsAt (t.intLayout k).size pos [] units.toList)
        else none
      | none => none
    | _ => none
  | T, pos, .array elems =>
    match T.nonAtomic with
    | .array el (.fixed n) =>
      if elems.size = n then
        match sizeOfTy t p el.ty with
        | some sz => arrayWritesA el.ty sz elems 0 pos []
        | none => none
      else none
    | _ => none
  | T, pos, .struct inits =>
    match T.nonAtomic with
    | .composite c =>
      match p.composites[c]? with
      | some C =>
        if !C.isUnion && C.complete && inits.size = C.members.size then
          structWritesA pos C.members inits 0 []
        else none
      | none => none
    | _ => none
  | T, pos, .union i init =>
    match T.nonAtomic with
    | .composite c =>
      match p.composites[c]? with
      | some C =>
        if C.isUnion && C.complete then
          match C.members[i]? with
          | some m =>
            match m.bitField with
            | some bf => bitFieldInitW t p wk pos m bf init
            | none => typedWritesA m.type.ty (pos + m.offset) init
          | none => none
        else none
      | none => none
    | _ => none
termination_by _ _ x => sizeOf x
decreasing_by init_decreasing
/-- `arrayWrites` over the elements of `xs` from `i` on. -/
def arrayWritesA (el : CType) (sz : Nat) (xs : Array StaticInit) (i pos : Nat) (acc : List Write) :
    Option (List Write) :=
  if h : i < xs.size then
    match typedWritesA el pos xs[i] with
    | some ws => arrayWritesA el sz xs (i + 1) (pos + sz) (ws ++ acc)
    | none => none
  else some acc
termination_by sizeOf (xs.toList.drop i)
decreasing_by init_decreasing
/-- `structWrites` over the members `ms` and initialisers `xs` from `i` on. -/
def structWritesA (base : Nat) (ms : Array Member) (xs : Array StaticInit) (i : Nat)
    (acc : List Write) : Option (List Write) :=
  if h : i < xs.size then
    match ms[i]? with
    | some m =>
      let w := match m.bitField with
        | some bf => bitFieldInitW t p wk base m bf xs[i]
        | none => typedWritesA m.type.ty (base + m.offset) xs[i]
      match w with
      | some ws => structWritesA base ms xs (i + 1) (ws ++ acc)
      | none => none
    | none => none
  else if i < ms.size then none else some acc
termination_by sizeOf (xs.toList.drop i)
decreasing_by init_decreasing
end

end

/-- `typedContents`, from `typedWritesA` (`typedContentsW_eq`). -/
def typedContentsW (t : Target) (p : Program) (wk : String → Bool) (T : CType) (init : StaticInit) :
    Option (List (Nat × Cell)) :=
  match typedWritesA t p wk T 0 init, sizeOfTy t p T with
  | some ws, some n => if ws.all (·.pos < n) then contents ws else none
  | _, _ => none

/-- The contents part of `InitAgrees`, as it states it (`typedContentsW`). -/
def initContentsSlow (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  match typedContentsW t p wk T.ty gi.typed with
  | some c => decide (some c = flatContents gi.flat.toList)
  | none => false

/-! ## Arrays element by element

An array's initialiser is compared element by element when it can be: the
flattened items are cut into pieces of the element size (`takeChunk`,
splitting runs of zeros), and each element's typed writes are compared with
its piece's (`chunksAgree`). Only one element's writes are built at a time.
(`chunkedOK_sound`.) -/

/-- The first `n` bytes of a list of flattened items, and the rest; a run of
zeros may be split, any other item must lie on one side. -/
def takeChunk : Nat → List DataItem → Option (List DataItem × List DataItem)
  | 0, F => some ([], F)
  | _ + 1, [] => none
  | n + 1, it :: rest =>
    match it with
    | .zeros k =>
      if k ≤ n + 1 then (takeChunk (n + 1 - k) rest).map fun (c, r) => (.zeros k :: c, r)
      else some ([.zeros (n + 1)], .zeros (k - (n + 1)) :: rest)
    | _ =>
      if itemSize it ≤ n + 1 then (takeChunk (n + 1 - itemSize it) rest).map fun (c, r) => (it :: c, r)
      else none

/-- Writes all at positions in `[lo, lo + n)`. -/
def inRangeB (lo n : Nat) (A : List Write) : Bool := A.all fun w => decide (lo ≤ w.pos ∧ w.pos < lo + n)

def isZeroInit : StaticInit → Bool
  | .zero => true
  | _ => false

/-- A run of `z` zero bytes before `F`. -/
def zerosPre (z : Nat) (F : List DataItem) : List DataItem := if z = 0 then F else .zeros z :: F

/-- A leading run of zeros of `F`, as a count. -/
def leadZeros : List DataItem → Nat × List DataItem
  | .zeros k :: r => (k, r)
  | F => (0, F)

/-- Elements `i` on of an array initialiser `xs` (elements of type `el`, of
size `sz`) agree with the flattened items of the rest of the array, which
are `z` zero bytes and then `F`. An element initialised to zero inside a run
of zeros is passed over without building anything. -/
def chunksAgree (t : Target) (p : Program) (wk : String → Bool) (el : CType) (sz : Nat) (xs : Array StaticInit) (i z : Nat)
    (F : List DataItem) : Bool :=
  if h : i < xs.size then
    if sz ≤ z && isZeroInit xs[i] then chunksAgree t p wk el sz xs (i + 1) (z - sz) F
    else
      match takeChunk sz (zerosPre z F) with
      | some (c, rest) =>
        match typedWritesA t p wk el (i * sz) xs[i] with
        | some w =>
          let A := runsAsc [] [] w
          let B := runsAsc [] [] (flatWrites (i * sz) [] c)
          inRangeB (i * sz) sz A && inRangeB (i * sz) sz B && strictAsc A && strictAsc B &&
            eqNZ A B && chunksAgree t p wk el sz xs (i + 1) (leadZeros rest).1 (leadZeros rest).2
        | none => false
      | none => false
  else z == 0 && F.isEmpty
termination_by xs.size - i

/-- The contents part of `InitAgrees` for an array, element by element. -/
def chunkedOK (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  match T.ty, gi.typed with
  | .array el (.fixed n), .array xs =>
    match sizeOfTy t p el.ty with
    | some sz => decide (xs.size = n) && chunksAgree t p wk el.ty sz xs 0 0 gi.flat.toList
    | none => false
  | _, _ => false

/-- The contents part of `InitAgrees` from the writes of the whole object. -/
def wholeOK (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  match sizeOfTy t p T.ty with
  | some n =>
    match (typedWritesA t p wk T.ty 0 gi.typed).map (runsAsc [] []) with
    | some A =>
      let B := runsAsc [] [] (flatWrites 0 [] gi.flat.toList)
      if A.all (·.pos < n) && strictAsc A && strictAsc B then eqNZ A B
      else initContentsSlow t p wk T gi
    | none => false
  | none => false

/-- Decide `InitAgrees` (sound: `initAgreesB_sound`): an array element by
element (`chunkedOK`), or else the whole object (`wholeOK`). When the writes
of both forms are in order after `runsAsc`, their contents are compared
without sorting or building them; otherwise as `InitAgrees` states it. Each
list of writes is used only by `runsAsc`, which can then reuse its cells. -/
def initAgreesB (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  let flat := gi.flat.toList
  flat.all (itemWF t) && zerosMerged flat && decide (some (flatSize flat) = sizeOfTy t p T.ty) &&
  (chunkedOK t p wk T gi || wholeOK t p wk T gi)

/-- `contents W = flatContents F`, with `contents W` defined: when the
writes of both, after `runsAsc`, are in order, compared without sorting or
building them, as `wholeOK` does; otherwise as stated
(`contentsEqB_sound`). -/
def contentsEqB (W : List Write) (F : List DataItem) : Bool :=
  let A := runsAsc [] [] W
  let B := runsAsc [] [] (flatWrites 0 [] F)
  if strictAsc A && strictAsc B then eqNZ A B
  else match contents W with
    | some c => decide (some c = flatContents F)
    | none => false

/-- Decide `FlexInitAgrees` (sound: `flexInitAgreesB_sound`): as it states
it, with the typed writes built by `typedWritesA` and the contents compared
by `contentsEqB`. -/
def flexInitAgreesB (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  match flexMember? p T.ty, gi.typed with
  | some (off, e), .struct ⟨inits⟩ =>
    match inits.reverse with
    | last :: rest =>
      (match last with
       | .array xs => decide (xs.size = gi.flexCount)
       | .string us => decide (us.size = gi.flexCount)
       | _ => false) &&
      match sizeOfTy t p T.ty, sizeOfTy t p e.ty,
          typedWritesA t p wk T.ty 0 (.struct ⟨rest.reverse ++ [.zero]⟩),
          typedWritesA t p wk (.array e (.fixed gi.flexCount)) off last with
      | some n, some es, some ws, some fs =>
        gi.flat.toList.all (itemWF t) && zerosMerged gi.flat.toList &&
          decide (flatSize gi.flat.toList = n + gi.flexCount * es) &&
          decide (n + gi.flexCount * es ≤ t.intMax t.ptrdiffT) &&
          (fs ++ ws).all (·.pos < n + gi.flexCount * es) &&
          contentsEqB (fs ++ ws) gi.flat.toList
      | _, _, _, _ => false
    | [] => false
  | _, _ => false

/-- Decide `GlobalInitAgrees` (sound: `globalInitAgreesB_sound`): as
`initAgreesB`, or for an initialised flexible array member as
`flexInitAgreesB`. -/
def globalInitAgreesB (t : Target) (p : Program) (wk : String → Bool) (T : QualType) (gi : GlobalInit) : Bool :=
  if gi.flexCount = 0 then initAgreesB t p wk T gi else flexInitAgreesB t p wk T gi

/-! ## Variably modified types -/

/-- Decide `LeavesOK`: `target` is a suffix of what is in scope, and `fs`
the variable length arrays of the rest. -/
def leavesB (live target : Live) (fs : List String) : Bool :=
  let k := live.length - target.length
  decide (target.length ≤ live.length ∧ live.drop k = target ∧ vlaNames (live.take k) = fs)

/-- Decide `VMPtrAddOK`. -/
def vmPtrAddB (Γ : Env) (ptr idx sz : Expr) (T : QualType) (cat : ValueCat) : Bool :=
  decide (cat = .rvalue ∧ ptr.cat = .rvalue ∧ idx.cat = .rvalue ∧ NoPendingPromotion Γ idx ∧
    T.quals = {} ∧ T.ty.erase = ptr.ty.ty.erase ∧ isIntegerTy Γ.prog idx.ty.ty ∧
    isPromotedArith Γ.target idx.ty.ty) &&
  match ptr.ty.ty with
  | .pointer q => vlaSizeB Γ.target Γ.prog q.ty sz
  | _ => false

/-- Decide `SizedPointee`. -/
def sizedPointeeB (Γ : Env) : CType → Bool
  | .pointer q => isCompleteObj Γ.target Γ.prog q.ty || isVLATy q.ty
  | _ => false

/-- Whether `sz` is the canonical size of the pointee of a pointer type. -/
def pointeeSizeB (Γ : Env) (sz : Expr) : CType → Bool
  | .pointer q => vlaSizeB Γ.target Γ.prog q.ty sz
  | _ => false

/-- Decide `VMPointeeSize`. -/
def vmPointeeSizeB (Γ : Env) (sz : Expr) : CType → Bool
  | .pointer q => isVLATy q.ty && vlaSizeB Γ.target Γ.prog q.ty sz
  | _ => false

/-! ## Properties of the types of a program, on shared types

The types of the typedefs and objects of a program share their components
(`TypeMemo`): a chain of typedefs, each adding a level to the one before
(`typedef T1 *T2; ...`), makes each type as deep as the chain, and many
objects may share one large type, so deciding `tyOK` and `isVMTy` by walking
each type takes time quadratic in the chain (issue #88). `globalTypes` and
`nonVMTypes` decide them once per node of these types (`TypeMemo.query`,
keyed by address, iterative; a type of at most 16 nodes directly,
`TypeMemo.ask`), and `checkGlobal`, `vmStaticsOK` and the
typedef check look the types up there (`tyOKQ`, `isVMTyQ`), which is the
property itself whatever the memo holds (`tyOKQ_eq`, `isVMTyQ_eq`).
Likewise in a function, `checkFunction` decides its type and its objects'
types through memos (`Ctx.tys`, `Ctx.vms`), which the check of every
expression node looks its type up in (`commonFast`): a parameter type, or a
local typedef, shared by many parameters or objects is decided once, not
once per use (issue #151). -/

/-- `tyOK` at a node, without its components. -/
def tyHere (t : Target) (p : Program) : CType → Bool
  | .int k => k.wf
  | .enum id => decide (id < p.enums.size)
  | .composite id => decide (id < p.composites.size)
  | .atomic b sz al => atomicTyOK t p b sz al
  | _ => true

/-- The components `tyOK` walks. -/
def tyChildren : CType → List CType
  | .array q _ | .pointer q => [q.ty]
  | .function (.mk r ps _ _) => r.ty :: ps.map QualType.ty
  | .atomic b _ _ => [b]
  | _ => []

/-- Whether a list has at most `n` elements, looking at no more than `n + 1`. -/
def atMost {α : Type} : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: l => atMost n l

/-- Whether `tyChildren` is cheap at a node: not a function type with
more than 16 parameters. -/
def tyCheap : CType → Bool
  | .function (.mk _ ps _ _) => atMost 16 ps
  | _ => true

open TypeMemo in
/-- `tyOK`, node by node. (Inlined, so that the functions of `TypeMemo`
specialised for it call these directly.) -/
@[inline] def tyDag (t : Target) (p : Program) : DagProp where
  here := tyHere t p
  children := tyChildren
  cheap := tyCheap
  leaf := TypeMemo.isLeaf
  leaf_children c h := by cases c <;> simp_all [TypeMemo.isLeaf, tyChildren]
  chain
    | .pointer _ | .array .. => true
    | _ => false
  chainChild
    | .pointer q | .array q _ => q.ty
    | c => c
  chain_spec c h := by
    cases c <;> simp_all [tyHere, tyChildren]
  children_lt c := by
    have hl : ∀ ps : List QualType, sizeSum (ps.map QualType.ty) < sizeOf ps := by
      intro ps
      induction ps with
      | nil => simp [sizeSum]
      | cons q qs ih =>
        obtain ⟨t, _, _⟩ := q
        simp only [List.map_cons, sizeSum, QualType.ty, List.cons.sizeOf_spec,
          QualType.mk.sizeOf_spec]
        omega
    rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, ps, _, _⟩⟩ | _ | _ | _
    all_goals simp only [tyChildren, sizeSum, QualType.ty, CType.pointer.sizeOf_spec, CType.array.sizeOf_spec,
      CType.function.sizeOf_spec, CType.atomic.sizeOf_spec, FunType.mk.sizeOf_spec,
      QualType.mk.sizeOf_spec]
    all_goals first | omega | (have := hl ps; omega) | (simp; omega) | simp

theorem tyDag_here (t : Target) (p : Program) : (tyDag t p).here = tyHere t p := rfl
theorem tyDag_children (t : Target) (p : Program) : (tyDag t p).children = tyChildren := rfl

mutual
theorem tyDag_holds (t : Target) (p : Program) : ∀ c, (tyDag t p).holds c = tyOK t p c
  | .pointer (.mk c _ _) | .array (.mk c _ _) _ => by
    rw [TypeMemo.DagProp.holds_eq]
    simp [tyDag_here, tyDag_children, tyHere, tyChildren, tyOK, qtyOK, QualType.ty, tyDag_holds t p c]
  | .function (.mk (.mk r _ _) ps _ _) => by
    rw [TypeMemo.DagProp.holds_eq]
    simp only [tyDag_here, tyDag_children, tyHere, tyChildren, tyOK, funTyOK, qtyOK, QualType.ty, List.all_cons, tyDag_holds t p r,
      tyDag_params t p ps, Bool.true_and]
  | .atomic b sz al => by
    rw [TypeMemo.DagProp.holds_eq]
    simp only [tyDag_here, tyDag_children, tyHere, tyChildren, tyOK, List.all_cons, List.all_nil, tyDag_holds t p b, Bool.and_true]
    rw [Bool.and_comm]
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    rw [TypeMemo.DagProp.holds_eq]; simp [tyDag_here, tyDag_children, tyHere, tyChildren, tyOK]
theorem tyDag_params (t : Target) (p : Program) :
    ∀ ps, (ps.map QualType.ty).all (tyDag t p).holds = qtysOK t p ps
  | [] => by simp [qtysOK]
  | .mk c _ _ :: ps => by
    simp only [List.map_cons, List.all_cons, qtysOK, qtyOK, QualType.ty, tyDag_holds t p c,
      tyDag_params t p ps]
end

theorem vmDag_holds : ∀ c, TypeMemo.vmDag.holds c = !isVMTy c
  | .pointer (.mk c _ _) => by
    rw [TypeMemo.DagProp.holds_eq]
    simp [TypeMemo.vmDag_here, TypeMemo.vmDag_children, TypeMemo.vmHere, TypeMemo.vmChildren, isVMTy, QualType.ty, vmDag_holds c]
  | .array (.mk c _ _) n => by
    rw [TypeMemo.DagProp.holds_eq]
    cases n <;> simp [TypeMemo.vmDag_here, TypeMemo.vmDag_children, TypeMemo.vmHere, TypeMemo.vmChildren, isVMTy, QualType.ty, ArrayLen.nonConst, vmDag_holds c]
  | .function (.mk (.mk r _ _) _ _ _) => by
    rw [TypeMemo.DagProp.holds_eq]
    simp [TypeMemo.vmDag_here, TypeMemo.vmDag_children, TypeMemo.vmHere, TypeMemo.vmChildren, isVMTy, QualType.ty, FunType.ret, vmDag_holds r]
  | .atomic b _ _ => by
    rw [TypeMemo.DagProp.holds_eq]
    simp [TypeMemo.vmDag_here, TypeMemo.vmDag_children, TypeMemo.vmHere, TypeMemo.vmChildren, isVMTy, vmDag_holds b]
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    rw [TypeMemo.DagProp.holds_eq]; simp [TypeMemo.vmDag_here, TypeMemo.vmDag_children, TypeMemo.vmHere, TypeMemo.vmChildren, isVMTy]

/-- `tyDag t p`, built by a call the compiler does not inline: the fallback
of the memo's walk (`TypeMemo.askWith`), so that this `DagProp` (a closure
for `tyHere t p` and the structure) is built only where a type is walked.
Built from `tyDag t p` at the lookup, it would be shared with the fields the
shallow walk is specialised for, and built before it at every lookup, most
of which (`int`) that walk decides. -/
@[noinline] def tyDagSlow (t : Target) (p : Program) : TypeMemo.DagProp := tyDag t p

theorem tyDagSlow_eq (t : Target) (p : Program) : tyDagSlow t p = tyDag t p := rfl

/-- `TypeMemo.vmDag`, for the fallback of the memo's walk, as `tyDagSlow`. -/
@[noinline] def vmDagSlow : TypeMemo.DagProp := TypeMemo.vmDag

theorem vmDagSlow_eq : vmDagSlow = TypeMemo.vmDag := rfl

/-- The nodes of the types of the typedefs and objects, decided well formed
or not. -/
def globalTypes (t : Target) (p : Program) : TypeMemo.Cache (tyDag t p) :=
  p.globals.foldl (fun S g => (TypeMemo.askWith (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S g.type.ty).1.2)
    (p.typedefs.foldl (fun S td => (TypeMemo.askWith (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S td.2.ty).1.2)
      (TypeMemo.Cache.empty _))

/-- The nodes of the types of the objects, decided variably modified or
not. -/
def nonVMTypes (p : Program) : TypeMemo.Cache TypeMemo.vmDag :=
  p.globals.foldl (fun S g => (TypeMemo.askWith TypeMemo.vmDag vmDagSlow vmDagSlow_eq S g.type.ty).1.2) (TypeMemo.Cache.empty _)

/-! The lookups in the memos below are defined as what they decide
(`tyOK`, `isVMTy`), which the kernel reduces (issue #253; it cannot reduce
the memos, which are keyed by addresses in memory and kept in hash maps);
the compiled code goes through the memos (`@[csimp]`). -/

/-- `tyOK t p q.ty`, through the memo `S` in the compiled code. -/
def tyOKQ {t : Target} {p : Program} (_S : TypeMemo.Cache (tyDag t p)) (q : QualType) : Bool :=
  tyOK t p q.ty

/-- `tyOKQ`, through the memo. -/
def tyOKQFast {t : Target} {p : Program} (S : TypeMemo.Cache (tyDag t p)) (q : QualType) : Bool :=
  (TypeMemo.askWith (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S q.ty).1.1

theorem tyOKQ_eq {t : Target} {p : Program} (S : TypeMemo.Cache (tyDag t p)) (q : QualType) :
    tyOKQ S q = tyOK t p q.ty := rfl

@[csimp] theorem tyOKQ_eq_tyOKQFast : @tyOKQ = @tyOKQFast := by
  funext t p S q
  rw [tyOKQ, tyOKQFast, TypeMemo.askWith_eq, tyDag_holds]

/-- `isVMTy q.ty`, through the memo `S` in the compiled code. -/
def isVMTyQ (_S : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) : Bool :=
  isVMTy q.ty

/-- `isVMTyQ`, through the memo. -/
def isVMTyQFast (S : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) : Bool :=
  !(TypeMemo.askWith TypeMemo.vmDag vmDagSlow vmDagSlow_eq S q.ty).1.1

theorem isVMTyQ_eq (S : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) :
    isVMTyQ S q = isVMTy q.ty := rfl

@[csimp] theorem isVMTyQ_eq_isVMTyQFast : @isVMTyQ = @isVMTyQFast := by
  funext S q
  rw [isVMTyQ, isVMTyQFast, TypeMemo.askWith_eq, vmDag_holds, Bool.not_not]

/-- `tyOK t p q.ty`, through the memos `S` and `G` without adding to them
(`TypeMemo.peek`): for a lookup in memos kept for many lookups, which
`tyOKQ` would copy (the review of the fix for issue #151). -/
def tyOKP {t : Target} {p : Program} (_S _G : TypeMemo.Cache (tyDag t p)) (q : QualType) : Bool :=
  tyOK t p q.ty

/-- `tyOKP`, through the memos. -/
def tyOKPFast {t : Target} {p : Program} (S G : TypeMemo.Cache (tyDag t p)) (q : QualType) : Bool :=
  (TypeMemo.peek _ S G q.ty).1

theorem tyOKP_eq {t : Target} {p : Program} (S G : TypeMemo.Cache (tyDag t p)) (q : QualType) :
    tyOKP S G q = tyOK t p q.ty := rfl

@[csimp] theorem tyOKP_eq_tyOKPFast : @tyOKP = @tyOKPFast := by
  funext t p S G q
  rw [tyOKP, tyOKPFast, TypeMemo.peek_eq, tyDag_holds]

/-- `isVMTy q.ty`, through the memos `S` and `G` without adding to them, in
the compiled code. -/
def isVMTyP (_S _G : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) : Bool :=
  isVMTy q.ty

/-- `isVMTyP`, through the memos. -/
def isVMTyPFast (S G : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) : Bool :=
  !(TypeMemo.peek _ S G q.ty).1

theorem isVMTyP_eq (S G : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) :
    isVMTyP S G q = isVMTy q.ty := rfl

@[csimp] theorem isVMTyP_eq_isVMTyPFast : @isVMTyP = @isVMTyPFast := by
  funext S G q
  rw [isVMTyP, isVMTyPFast, TypeMemo.peek_eq, vmDag_holds, Bool.not_not]

/-- The result of deciding a property within a budget: true, false, or
out of budget. (An enumeration, which the compiled code does not
allocate, where an `Option Bool` would be allocated at every node.) -/
inductive Bud3 where
  | yes | no | out
  deriving DecidableEq

def Bud3.ofBool : Bool → Bud3
  | true => .yes
  | false => .no

/-- `tyOK` of a chain of at most `n` pointer, array and atomic nodes to a
leaf, walked directly; `out` past `n` nodes or at a function type. Most
expression types are such chains: `commonFast` decides them without the
memos, whose lookup allocates at every node. -/
def tyOKChain (t : Target) (p : Program) : Nat → CType → Bud3
  | 0, _ => .out
  | n + 1, .pointer q | n + 1, .array q _ => tyOKChain t p n q.ty
  | n + 1, .atomic b sz al =>
    match tyOKChain t p n b with
    | .yes => .ofBool (atomicTyOK t p b sz al)
    | r => r
  | _ + 1, .function _ => .out
  | _ + 1, c => .ofBool (tyOK t p c)

theorem tyOKChain_spec (t : Target) (p : Program) : ∀ (n : Nat) (c : CType),
    (tyOKChain t p n c = .yes → tyOK t p c = true) ∧ (tyOKChain t p n c = .no → tyOK t p c = false)
  | 0, _ => by simp [tyOKChain]
  | n + 1, .pointer (.mk c _ _) | n + 1, .array (.mk c _ _) _ => by
    simpa [tyOKChain, tyOK, qtyOK, QualType.ty] using tyOKChain_spec t p n c
  | n + 1, .atomic c sz al => by
    have ih := tyOKChain_spec t p n c
    simp only [tyOKChain, tyOK]
    cases e : tyOKChain t p n c <;> cases hc : atomicTyOK t p c sz al <;> simp_all [Bud3.ofBool]
  | _ + 1, .function _ => by simp [tyOKChain]
  | _ + 1, .void | _ + 1, .int _ | _ + 1, .enum _ | _ + 1, .float _
  | _ + 1, .complex _ | _ + 1, .composite _ | _ + 1, .nullptr => by
    simp only [tyOKChain]
    generalize tyOK t p _ = b
    cases b <;> simp [Bud3.ofBool]

/-- `isVMTy` of a type of at most `n` nodes along its declarators, walked
directly; `out` past `n`. -/
def isVMChain : Nat → CType → Bud3
  | 0, _ => .out
  | n + 1, .array q len => if len.nonConst then .yes else isVMChain n q.ty
  | n + 1, .pointer q => isVMChain n q.ty
  | n + 1, .function (.mk r _ _ _) => isVMChain n r.ty
  | n + 1, .atomic b _ _ => isVMChain n b
  | _ + 1, _ => .no

theorem isVMChain_spec : ∀ (n : Nat) (c : CType),
    (isVMChain n c = .yes → isVMTy c = true) ∧ (isVMChain n c = .no → isVMTy c = false)
  | 0, _ => by simp [isVMChain]
  | n + 1, .array (.mk c _ _) len => by
    have ih := isVMChain_spec n c
    simp only [isVMChain, QualType.ty, isVMTy]
    cases hl : len.nonConst <;> simp_all
  | n + 1, .pointer (.mk c _ _) => by
    simpa [isVMChain, isVMTy, QualType.ty] using isVMChain_spec n c
  | n + 1, .function (.mk (.mk r _ _) _ _ _) => by
    simpa [isVMChain, isVMTy, QualType.ty] using isVMChain_spec n r
  | n + 1, .atomic c _ _ => by
    simpa [isVMChain, isVMTy] using isVMChain_spec n c
  | _ + 1, .void | _ + 1, .int _ | _ + 1, .enum _ | _ + 1, .float _
  | _ + 1, .complex _ | _ + 1, .composite _ | _ + 1, .nullptr => by
    simp [isVMChain, isVMTy]

/-- `tyOKP`, deciding a short chain directly (`tyOKChain`). -/
def tyOKE {t : Target} {p : Program} (S G : TypeMemo.Cache (tyDag t p)) (q : QualType) : Bool :=
  match tyOKChain t p 16 q.ty with
  | .yes => true
  | .no => false
  | .out => tyOKP S G q

theorem tyOKE_eq {t : Target} {p : Program} (S G : TypeMemo.Cache (tyDag t p)) (q : QualType) :
    tyOKE S G q = tyOK t p q.ty := by
  unfold tyOKE
  split
  next h => exact ((tyOKChain_spec t p 16 q.ty).1 h).symm
  next h => exact ((tyOKChain_spec t p 16 q.ty).2 h).symm
  next => exact tyOKP_eq S G q

/-- `isVMTyP`, deciding a short chain directly (`isVMChain`). -/
def isVMTyE (S G : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) : Bool :=
  match isVMChain 16 q.ty with
  | .yes => true
  | .no => false
  | .out => isVMTyP S G q

theorem isVMTyE_eq (S G : TypeMemo.Cache TypeMemo.vmDag) (q : QualType) :
    isVMTyE S G q = isVMTy q.ty := by
  unfold isVMTyE
  split
  next h => exact ((isVMChain_spec 16 q.ty).1 h).symm
  next h => exact ((isVMChain_spec 16 q.ty).2 h).symm
  next => exact isVMTyP_eq S G q

/-- A type that is not variably modified reads no hidden bounds. -/
theorem typeBounds_of_not_vm : ∀ c, isVMTy c = false → typeBounds c = []
  | .array (.mk e _ _) n, h => by
    cases n <;> simp_all [isVMTy, typeBounds, ArrayLen.nonConst, typeBounds_of_not_vm e]
  | .pointer (.mk e _ _), h => by simp_all [isVMTy, typeBounds, typeBounds_of_not_vm e]
  | .function (.mk (.mk r _ _) _ _ _), h => by simp_all [isVMTy, typeBounds, typeBounds_of_not_vm r]
  | .atomic b _ _, h => by simp_all [isVMTy, typeBounds, typeBounds_of_not_vm b]
  | .void, _ | .int _, _ | .enum _, _ | .float _, _ | .complex _, _ | .composite _, _
  | .nullptr, _ => by simp [typeBounds]

/-! ## Contexts -/

/-- The arrays of a last statement that frees them. -/
def lastFree? : Stmt → List Stmt → Option (Array String)
  | .vlaFree fs, [] => some fs
  | _, _ => none

theorem lastFree?_eq {s : Stmt} {ss : List Stmt} {fs : Array String} (h : lastFree? s ss = some fs) :
    s = .vlaFree fs ∧ ss = [] := by
  unfold lastFree? at h
  split at h <;> simp_all


/-- What the checker reads of an object that a symbol or another name
names: the fields of its `GlobalVar` that the judgements of references
compare (`GlobalVar.toSym`). A summary, not the object itself, so that a
header program's symbol table can be frozen with it without copying its
objects (`HeaderSummary.syms`, issue #421). -/
structure GlobalSym where
  name : String
  symbol : String
  type : QualType
  linkage : Linkage
  deriving DecidableEq

/-- What the checker reads of a function (`FunctionDecl.toSym`): not its
body. -/
structure FunctionSym where
  name : String
  symbol : String
  type : FunType
  deriving DecidableEq

def _root_.LeanCFrontend.Ast.GlobalVar.toSym (g : GlobalVar) : GlobalSym :=
  ⟨g.name, g.symbol, g.type, g.linkage⟩

def _root_.LeanCFrontend.Ast.FunctionDecl.toSym (f : FunctionDecl) : FunctionSym :=
  ⟨f.name, f.symbol, f.type⟩

/-- What the checker reads of a string literal (`StringData.toSym`): its
element type and the number of its code units, not the units. -/
structure StringSym where
  symbol : String
  elem : IntKind
  size : Nat
  deriving DecidableEq

def _root_.LeanCFrontend.Ast.StringData.toSym (s : StringData) : StringSym :=
  ⟨s.symbol, s.elem, s.units.size⟩

/-- `StringTypeOK` of a string literal's summary (`StringSym.typeOK_toSym`). -/
def StringSym.TypeOK (sd : StringSym) (T : QualType) : Prop :=
  T.erase = (QualType.mk (.array (.mk (.int sd.elem) {} none) (.fixed sd.size)) {} none).erase ∨
  T.erase = (QualType.mk (.array (.mk (.int sd.elem) { const := true } none) (.fixed sd.size)) {} none).erase

theorem StringSym.typeOK_toSym {sd : StringData} {T : QualType} :
    StringSym.TypeOK sd.toSym T ↔ StringTypeOK sd T := Iff.rfl

instance {sd : StringSym} {T : QualType} : Decidable (StringSym.TypeOK sd T) := by
  unfold StringSym.TypeOK; infer_instance

/-- What a symbol names: a summary of its declaration (`GlobalSym`,
`FunctionSym`, `StringSym`), so that a header program's symbol table can
be frozen with it without copying function bodies or string contents
(`HeaderSummary.syms`, issue #421). -/
inductive Sym where
  | global (g : GlobalSym)
  | function (f : FunctionSym)
  | string (s : StringSym)
  deriving DecidableEq

/-- The checker's environment: the specification's `Env`, plus indexes. -/
structure Ctx where
  env : Env
  syms : KMap Sym
  /-- The other C names of the symbols (`Program.sharedGlobals`,
  `Program.sharedFunctions`), by name. -/
  shared : KMap Sym := {}
  vars : KMap LocalVar := {}
  /-- A persistent set (a tree in the compiled code, `KSet.emptyTree`):
  blocks extend it without copying the enclosing block's. -/
  scope : KSet := KSet.emptyTree
  /-- `Env.blockLocals`, as a set. -/
  blockSet : KSet := {}
  labels : KSet := {}
  /-- The variably modified declarations in scope at each label. -/
  labelLive : KMap Live := {}
  /-- The enclosing function, for messages. -/
  fnName : String := ""
  /-- `constTable` of the program. -/
  consts : Array Bool := #[]
  /-- The nodes of the types of the enclosing function and its objects,
  decided well formed or not (`checkFunction`), for `commonFast`. Any memo
  gives the same answers (`tyOKQ_eq`). -/
  tys : TypeMemo.Cache (tyDag env.target env.prog) := TypeMemo.Cache.empty _
  /-- Those nodes, decided variably modified or not (`isVMTyQ_eq`). -/
  vms : TypeMemo.Cache TypeMemo.vmDag := TypeMemo.Cache.empty _
  /-- The memos of the program's types (`globalTypes`, `nonVMTypes`), for
  `commonFast`: the type of a reference to an object, or of a cast, may be
  in neither of the function's. -/
  gtys : TypeMemo.Cache (tyDag env.target env.prog) := TypeMemo.Cache.empty _
  gvms : TypeMemo.Cache TypeMemo.vmDag := TypeMemo.Cache.empty _

/-- The context after statement `s` of a body (`Env.after`). Only the
statements that begin a variably modified declaration's scope change it;
for the others the context is returned as it is, rather than rebuilt. -/
def Ctx.after (C : Ctx) (s : Stmt) : Ctx :=
  match s with
  | .vlaBound .. | .vlaAlloc .. | .vmDecl _ | .vmStatic .. => { C with env := C.env.after s }
  | _ => C

theorem Ctx.after_eq (C : Ctx) (s : Stmt) : C.after s = { C with env := C.env.after s } := by
  cases s <;> rfl

def Ctx.fnMsg (C : Ctx) (m : String) : String :=
  if C.fnName.isEmpty then m else s!"in function '{C.fnName}': {m}"

def vlaJumpMsg : String :=
  "a jump that enters the scope of a variably modified declaration, or frees the wrong arrays (6.8.6)"

def vlaEndMsg : String :=
  "the end of a body does not free exactly the variable length arrays it allocated (6.2.4p7)"

/-- The symbols of `globals`, `functions` and `strings`, inserted into `m`. -/
def insertSyms (m : KMap Sym) (globals : List GlobalVar) (functions : List FunctionDecl)
    (strings : List StringData) : KMap Sym :=
  let m := globals.foldl (fun m g => m.insert g.symbol (.global g.toSym)) m
  let m := functions.foldl (fun m f => m.insert f.symbol (.function f.toSym)) m
  strings.foldl (fun m s => m.insert s.symbol (.string s.toSym)) m

/-- The other names of `globals` and `functions`, inserted into `m`. -/
def insertShared (m : KMap Sym) (globals : List GlobalVar) (functions : List FunctionDecl) : KMap Sym :=
  let m := globals.foldl (fun m g => m.insert g.name (.global g.toSym)) m
  functions.foldl (fun m f => m.insert f.name (.function f.toSym)) m

def buildSyms (p : Program) : KMap Sym :=
  insertSyms {} p.globals.toList p.functions.toList p.strings.toList

def buildShared (p : Program) : KMap Sym :=
  insertShared {} p.sharedGlobals.toList p.sharedFunctions.toList

def buildVars (vs : List LocalVar) : KMap LocalVar :=
  vs.foldl (fun m v => m.insert v.name v) {}

/-- The locals of a block or statement expression: fresh in scope, distinct,
and objects of the function. Returns the new scope set. -/
def localsFresh (C : Ctx) (locals : Array String) : Option KSet :=
  if locals.toList.all (fun x => match C.vars[x]? with
      | some v => isCompleteObj C.env.target C.env.prog v.type.ty
      | none => false) then insertFresh C.scope locals.toList
  else none

/-! ## Expressions and statements -/

section
variable (C : Ctx)

def common (T : QualType) (cat : ValueCat) (loc : SrcPos) : Check :=
  req (decide (Common C.env T cat)) loc
    (C.fnMsg "type refers to a missing composite or enum, or a long double value")

/-- `common`, deciding `tyOK` and whether the type reads hidden bounds
through the memos of the function and of the program (`Ctx.tys`,
`Ctx.vms`, `Ctx.gtys`, `Ctx.gvms`), so that a node of a type that many
expressions share is decided once (the type of an object, a parameter
type of a function pointer's type; issue #151), and not walked again for
each expression. The memos are looked up without adding to them
(`tyOKP`): a type in neither is walked as `tyOK` does, without building a
memo that the next expression would not see. -/
def commonFast (T : QualType) (cat : ValueCat) (loc : SrcPos) : Check :=
  req (tyOKE C.tys C.gtys T &&
      decide ((cat = .rvalue → (T.ty = .float .longDouble → C.env.target.longDoubleValues = true) ∧
        T.ty ≠ .complex .longDouble ∧ T.ty.isAtomic = false)) &&
      (!isVMTyE C.vms C.gvms T || decide (∀ b ∈ typeBounds T.ty, b ∈ C.env.scope))) loc
    (C.fnMsg "type refers to a missing composite or enum, or a long double value")

end

theorem common_eq_commonFast_apply (C : Ctx) (T : QualType) (cat : ValueCat) (loc : SrcPos) :
    common C T cat loc = commonFast C T cat loc := by
  have hb : (decide (Common C.env T cat)) = (tyOKE C.tys C.gtys T &&
      decide ((cat = .rvalue → (T.ty = .float .longDouble → C.env.target.longDoubleValues = true) ∧
        T.ty ≠ .complex .longDouble ∧ T.ty.isAtomic = false)) &&
      (!isVMTyE C.vms C.gvms T || decide (∀ b ∈ typeBounds T.ty, b ∈ C.env.scope))) := by
    rw [tyOKE_eq, isVMTyE_eq]
    apply Bool.eq_iff_iff.2
    rw [decide_eq_true_iff]
    cases hv : isVMTy T.ty
    · simp [Common, typeBounds_of_not_vm _ hv, Decidable.imp_iff_not_or]
    · simp [Common, Decidable.imp_iff_not_or, and_assoc]
  simp only [common, commonFast, hb]

@[csimp] theorem common_eq_commonFast : @common = @commonFast := by
  funext C T cat loc
  exact common_eq_commonFast_apply C T cat loc

mutual

def checkExpr (C : Ctx) : Expr → Check
  | .mk (.vmPtrAdd ptr idx sz _) T cat loc => do
    common C T cat loc
    req (vmPtrAddB C.env ptr idx sz T cat) loc
      (C.fnMsg "pointer arithmetic on a variable length array pointee: operand types or size expression wrong (6.5.6)")
    checkExpr C ptr
    checkExpr C idx
    checkExpr C sz
  | .mk (.vmPtrDiff l r sz) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.ty = .int C.env.target.ptrdiffT) &&
        sizedPointeeB C.env l.ty.ty && sizedPointeeB C.env r.ty.ty &&
        ptrPairCompat C.env.target C.env.prog l.ty.ty r.ty.ty &&
        (pointeeSizeB C.env sz l.ty.ty || pointeeSizeB C.env sz r.ty.ty)) loc
      (C.fnMsg "pointer subtraction on a variable length array pointee: incompatible pointers or wrong size expression (6.5.6)")
    checkExpr C l
    checkExpr C r
    checkExpr C sz
  | .mk (.var (.local n)) T cat loc => do
    common C T cat loc
    match C.vars[n]? with
    | some v =>
      req (decide (cat = .lvalue ∧ v.name = n ∧
            (T.erase = v.type.erase ∨ v.type.incompleteView.map QualType.erase = some T.erase)) &&
          (C.scope.contains n || decide ((n, true) ∈ C.env.vmLive))) loc
        (C.fnMsg s!"local '{n}': not in scope, not an lvalue, or wrong type (6.5.1)")
    | none => failAt loc (C.fnMsg s!"reference to an unknown local '{n}'")
  | .mk (.var (.global s)) T cat loc => do
    common C T cat loc
    match C.syms[s]? with
    | some (.global g) =>
      req (decide (cat = .lvalue ∧ g.symbol = s ∧ T.quals = g.type.quals) &&
          compatB C.env.target C.env.prog T.ty g.type.ty) loc
        (C.fnMsg s!"object '{s}': not an lvalue of a type compatible with its declared type (6.5.1, 6.2.7)")
    | some (.function f) =>
      req (decide (cat = .lvalue ∧ f.symbol = s ∧ T.quals = {}) &&
          compatB C.env.target C.env.prog T.ty (.function f.type)) loc
        (C.fnMsg s!"function designator '{s}' does not have a type compatible with the function's (6.5.1, 6.2.7)")
    | _ => failAt loc (C.fnMsg s!"reference to an unknown symbol '{s}'")
  | .mk (.var (.global s (some n))) T cat loc => do
    common C T cat loc
    match C.shared[n]?, C.syms[s]? with
    | some (.global g), some (.global _) =>
      req (decide (cat = .lvalue ∧ g.name = n ∧ g.symbol = s ∧ T.quals = g.type.quals) &&
          compatB C.env.target C.env.prog T.ty g.type.ty) loc
        (C.fnMsg s!"object '{n}' (symbol '{s}'): not an lvalue of a type compatible with that name's (6.5.1, 6.2.7)")
    | some (.function f), some (.function _) =>
      req (decide (cat = .lvalue ∧ f.name = n ∧ f.symbol = s ∧ T.quals = {}) &&
          compatB C.env.target C.env.prog T.ty (.function f.type)) loc
        (C.fnMsg s!"function designator '{n}' (symbol '{s}') does not have a type compatible with that name's (6.5.1, 6.2.7)")
    | _, _ => failAt loc (C.fnMsg s!"reference to '{n}', not another name of an entity of symbol '{s}'")
  | .mk (.intConst v) T cat loc => do
    common C T cat loc
    req (decide (IntConstOK C.env v T cat)) loc
      (C.fnMsg s!"integer constant {v} is not a representable rvalue of its type (6.4.4.1)")
  | .mk (.sizeofType A v _) T cat loc => do
    common C T cat loc
    req (decide (SizeofOK C.env A v T cat)) loc
      (C.fnMsg s!"sizeof: {v} is not the size of its operand type, or the result is not a size_t rvalue (6.5.3.4)")
  | .mk (.alignofType A v _) T cat loc => do
    common C T cat loc
    req (decide (AlignofOK C.env A v T cat)) loc
      (C.fnMsg s!"_Alignof: {v} is not the alignment of its operand type, or the result is not a size_t rvalue (6.5.3.4)")
  | .mk (.vlaSizeof A sz) T cat loc => do
    common C T cat loc
    req (decide (VlaSizeofOK C.env A sz T cat)) loc
      (C.fnMsg "sizeof of a variable length array type: not its canonical size expression (6.5.3.4)")
    checkExpr C sz
  | .mk (.floatConst bits) T cat loc => do
    common C T cat loc
    req (decide (FloatConstOK C.env bits T cat)) loc (C.fnMsg "malformed floating constant (6.4.4.2)")
  | .mk (.complexConst re im) T cat loc => do
    common C T cat loc
    req (decide (ComplexConstOK re im T cat)) loc (C.fnMsg "malformed complex constant")
  | .mk (.complexPart _ x) T cat loc => do
    common C T cat loc
    req (decide (ComplexPartOK x T cat)) loc
      (C.fnMsg "__real__/__imag__: the operand is not complex, or the result is not its part")
    checkExpr C x
  | .mk (.stringLit s) T cat loc => do
    common C T cat loc
    match C.syms[s]? with
    | some (.string sd) =>
      req (decide (cat = .lvalue ∧ sd.symbol = s ∧ sd.TypeOK T)) loc
        (C.fnMsg s!"string literal '{s}' does not have its array type (6.4.5)")
    | _ => failAt loc (C.fnMsg s!"unknown string literal '{s}'")
  | .mk (.conv k x fc _ rp) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ ConvOK C.env k x T)) loc
      (C.fnMsg s!"conversion {repr k}: the source and target types are not an allowed pair (6.3)")
    req (decide (CastFlagOK C.env k fc x T)) loc
      (C.fnMsg (if fc then s!"conversion {repr k}: not one a cast performs (6.5.4)"
        else "an identity conversion that is not a cast expression (6.5.4)"))
    req (decide (ReplacedOK C.env k rp)) loc
      (C.fnMsg s!"conversion {repr k}: replaces the source conversions {repr rp}, which only a pointer conversion folded in a static initialiser may (docs/AST.md)")
    checkExpr C x
  | .mk (.unary op k x) T cat loc => do
    common C T cat loc
    req (decide (UnaryOK C.env op k x T cat)) loc
      (C.fnMsg "unary operator: operand, result type and arithmetic disagree (6.5.3.3)")
    checkExpr C x
  | .mk (.logNot x) T cat loc => do
    common C T cat loc
    req (decide (LogNotOK C.env x T cat)) loc (C.fnMsg "'!' needs a scalar rvalue (6.5.3.3)")
    checkExpr C x
  | .mk (.arith op k l r _) T cat loc => do
    common C T cat loc
    req (decide (ArithOK C.env op k l r T cat)) loc
      (C.fnMsg s!"arithmetic {repr op} at {repr k}: operand types do not match (6.5.5-6.5.12)")
    checkExpr C l
    checkExpr C r
  | .mk (.cmp op k l r _) T cat loc => do
    common C T cat loc
    req (decide (CmpOK C.env op k l r T cat)) loc
      (C.fnMsg s!"comparison at {repr k}: operand types do not match (6.5.8, 6.5.9)")
    checkExpr C l
    checkExpr C r
  | .mk (.ptrAdd ptr idx sz _) T cat loc => do
    common C T cat loc
    req (decide (PtrAddOK C.env ptr idx sz T cat)) loc
      (C.fnMsg "pointer arithmetic: operand types or element size wrong (6.5.6)")
    checkExpr C ptr
    checkExpr C idx
  | .mk (.ptrDiff l r sz) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧
        T.ty = .int C.env.target.ptrdiffT ∧ ptrElemSize C.env.target C.env.prog l.ty.ty = some sz ∧
        ptrElemSize C.env.target C.env.prog r.ty.ty = some sz ∧ sz > 0) &&
      ptrPairCompat C.env.target C.env.prog l.ty.ty r.ty.ty) loc
      (C.fnMsg "pointer subtraction: incompatible pointers or wrong element size (6.5.6)")
    checkExpr C l
    checkExpr C r
  | .mk (.logAnd l r) T cat loc => do
    common C T cat loc
    req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'&&' needs scalar rvalues (6.5.13)")
    checkExpr C l
    checkExpr C r
  | .mk (.logOr l r) T cat loc => do
    common C T cat loc
    req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'||' needs scalar rvalues (6.5.14)")
    checkExpr C l
    checkExpr C r
  | .mk (.cond c a b) T cat loc => do
    common C T cat loc
    req (decide (CondOK C.env c a b T cat)) loc
      (C.fnMsg "conditional: arms do not have the result type (6.5.15)")
    checkExpr C c
    checkExpr C a
    checkExpr C b
  | .mk (.comma l r) T cat loc => do
    common C T cat loc
    req (decide (CommaOK l r T cat)) loc
      (C.fnMsg "comma: an operand is not an rvalue, or the result type is not the right operand's (6.5.17)")
    checkExpr C l
    checkExpr C r
  | .mk (.deref x sub) T cat loc => do
    common C T cat loc
    req (decide (DerefOK x sub T cat)) loc
      (C.fnMsg "'*' needs a pointer rvalue, gives its pointee lvalue (6.5.3.2); a subscript, of a pointer plus an index (6.5.2.1)")
    checkExpr C x
  | .mk (.addrOf x) T cat loc => do
    common C T cat loc
    req (decide (AddrOfOK x T cat) && !isRegVarExpr C.env x) loc
      (C.fnMsg "'&' needs a non-bit-field lvalue that is not a register variable, gives a pointer to its type (6.5.3.2)")
    checkExpr C x
  | .mk (.labelAddr f l) T cat loc => do
    common C T cat loc
    req (decide (LabelAddrOK C.env f l T cat)) loc
      (C.fnMsg s!"'&&{l}': not a label of the function '{f}' outside its statement expressions, or not of type void * (GCC manual, Labels as Values)")
  | .mk (.member x c i) T cat loc => do
    common C T cat loc
    req (decide (MemberOK C.env false x c i T cat)) loc
      (C.fnMsg s!"member {i} of composite {c}: out of range, a bit-field, or wrong type (6.5.2.3)")
    checkExpr C x
  | .mk (.bitField x c i) T cat loc => do
    common C T cat loc
    req (decide (MemberOK C.env true x c i T cat)) loc
      (C.fnMsg s!"bit-field {i} of composite {c}: out of range, not a bit-field, or wrong type (6.5.2.3)")
    checkExpr C x
  | .mk (.assign l r) T cat loc => do
    common C T cat loc
    req (decide (AssignOK C.env l r T cat) && !constTyB C.consts l.ty)
      loc (C.fnMsg "assignment: not a modifiable lvalue, or operand types differ (6.5.16.1)")
    checkExpr C l
    checkExpr C r
  | .mk (.compoundAssign op k l r ct toC fromC _) T cat loc => do
    common C T cat loc
    req (decide (CompoundAssignOK C.env op k l r ct toC fromC T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "compound assignment: operands, computation type or conversions wrong (6.5.16.2)")
    checkExpr C l
    checkExpr C r
  | .mk (.ptrCompoundAssign l idx sz _) T cat loc => do
    common C T cat loc
    req (decide (PtrCompoundAssignOK C.env l idx sz T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer compound assignment: operands or element size wrong (6.5.16.2)")
    checkExpr C l
    checkExpr C idx
  | .mk (.intPtrAddAssign l q sz fromC) T cat loc => do
    common C T cat loc
    req (decide (IntPtrAddAssignOK C.env l q sz fromC T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "integer += pointer: operands, element size or conversion wrong")
    checkExpr C l
    checkExpr C q
  | .mk (.incDec _ _ l k ct _) T cat loc => do
    common C T cat loc
    req (decide (IncDecOK C.env l k ct T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "increment/decrement: not a modifiable arithmetic lvalue, or wrong arithmetic (6.5.2.4)")
    checkExpr C l
  | .mk (.ptrIncDec _ _ l sz) T cat loc => do
    common C T cat loc
    req (decide (PtrIncDecOK C.env l sz T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer increment/decrement: not a modifiable lvalue or wrong element size (6.5.2.4)")
    checkExpr C l
  | .mk (.vmPtrCompoundAssign l idx sz _) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ LvalueShapeOK C.env l ∧ idx.cat = .rvalue ∧
          NoPendingPromotion C.env idx ∧ isIntegerTy C.env.prog idx.ty.ty ∧
          isPromotedArith C.env.target idx.ty.ty ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase) &&
        vmPointeeSizeB C.env sz l.ty.ty && !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer compound assignment on a variable length array pointee: operands or size expression wrong (6.5.16.2)")
    checkExpr C l
    checkExpr C idx
    checkExpr C sz
  | .mk (.vmPtrIncDec _ _ l sz) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ LvalueShapeOK C.env l ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase) &&
        vmPointeeSizeB C.env sz l.ty.ty && !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer increment/decrement on a variable length array pointee: not a modifiable lvalue or wrong size expression (6.5.2.4)")
    checkExpr C l
    checkExpr C sz
  | .mk (.vlaBoundExpr b e rest) T cat loc => do
    common C T cat loc
    match C.vars[b]? with
    | some v => do
      req (C.scope.contains b && decide (VlaBoundExprOK C.env v b e rest T cat)) loc
        (C.fnMsg s!"bound '{b}' of a type name: not a size_t object in scope, the size is not a promoted integer, or the operand is not an rvalue of the type (6.7.6.2)")
      checkExpr C e
      checkExpr C rest
    | none => failAt loc (C.fnMsg s!"bound of an unknown object '{b}'")
  | .mk (.call fn ⟨args⟩ ft g) T cat loc => do
    common C T cat loc
    req (decide (CallOK C.env fn ⟨args⟩ ft T cat)) loc
      (C.fnMsg "call: callee type, argument count or argument types wrong (6.5.2.2)")
    req (decide (GeneratedCallOK C.env fn ft g)) loc
      (C.fnMsg "generated call: not a direct call of a generic libatomic helper of its type")
    checkExpr C fn
    checkArgs C args
  | .mk (.builtin b ⟨args⟩ name _) T cat loc => do
    common C T cat loc
    req (decide (BuiltinOK C.env b ⟨args⟩ name T cat)) loc
      (C.fnMsg s!"builtin {name}: wrong operands or result type")
    checkExprs C args
  | .mk (.vaArg ap) T cat loc => do
    common C T cat loc
    req (decide (VaArgOK C.env ap T cat)) loc (C.fnMsg "va_arg: wrong operand or type (7.16.1.1)")
    checkExpr C ap
  | .mk (.compoundLit n ⟨init⟩) T cat loc => do
    common C T cat loc
    match C.vars[n]? with
    | some v => do
      req (decide (cat = .lvalue ∧ v.name = n ∧ T.erase = v.type.erase) && C.scope.contains n) loc
        (C.fnMsg s!"compound literal '{n}': not in scope or wrong type (6.5.2.5)")
      checkSteps C v.type.ty loc init
    | none => failAt loc (C.fnMsg s!"compound literal '{n}' is not an object of the function")
  | .mk (.atomicLoad x o _) T cat loc => do
    common C T cat loc
    req (decide (AtomicLoadOK C.env x o T cat)) loc
      (C.fnMsg s!"atomic load ({o.name}): not a lock-free object, a load order, or its value type (7.17.7.2)")
    checkExpr C x
  | .mk (.atomicStore x v o b) T cat loc => do
    common C T cat loc
    req (decide (AtomicStoreOK C.env x v o b T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg s!"atomic store ({o.name}): not a modifiable lock-free object, a store order, or the value type (7.17.7.1)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicExchange x v _ b) T cat loc => do
    common C T cat loc
    req (decide (AtomicExchangeOK C.env x v b T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg "atomic exchange: not a modifiable lock-free object, or the value type (7.17.7.3)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicRMW op x v _ _) T cat loc => do
    common C T cat loc
    req (decide (AtomicRMWOK C.env op x v T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg "atomic read-modify-write: not a modifiable lock-free object, or the operation, operand or computation type is wrong (7.17.7.5)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicCompareExchange x e d _ s f b wb) T cat loc => do
    common C T cat loc
    req (decide (AtomicCmpxchgOK C.env x e d s f b wb T cat) && !constTyB C.consts x.ty &&
        !constTyB C.consts e.ty) loc
      (C.fnMsg s!"atomic compare-exchange ({s.name}, {f.name}): the objects, value types or orders are wrong (7.17.7.4)")
    checkExpr C x
    checkExpr C e
    checkExpr C d
  | .mk (.atomicFence _) T cat loc => do
    common C T cat loc
    req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_thread_fence is a void rvalue (7.17.4)")
  | .mk (.atomicSignalFence _) T cat loc => do
    common C T cat loc
    req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_signal_fence is a void rvalue (7.17.4)")
  | .mk (.stmtExpr locals ⟨body⟩ value) T cat loc => do
    common C T cat loc
    req (decide (StmtExprValueOK value T cat)) loc
      (C.fnMsg "statement expression: result type is not the value's")
    match localsFresh C locals with
    | some sc =>
      let newLabels := labelsOf C.env.vmLive body
      match insertFresh C.labels (newLabels.map Prod.fst) with
      | some ls =>
        let ll := newLabels.foldl (fun m x => m.insert x.1 x.2) C.labelLive
        let C' : Ctx := { C with env := C.env.enterStmtExpr locals ⟨body⟩, scope := sc, blockSet := .ofList locals.toList, labels := ls, labelLive := ll }
        checkStmts C' loc body
        checkOptExpr C' value
      | none => failAt loc (C.fnMsg "statement expression: duplicate label (6.8.1)")
    | none => failAt loc (C.fnMsg "statement expression: its locals are unknown, repeated or already in scope")

def checkExprs (C : Ctx) : List Expr → Check
  | [] => .ok ()
  | e :: es => do checkExpr C e; checkExprs C es

/-- A call's arguments: for one converted into a transparent union, whose
conversion `CallOK` checks, its operand (`Expr.argOperand`); none for a
`__builtin_va_arg_pack()`, which `CallOK` checks. -/
def checkArgs (C : Ctx) : List Expr → Check
  | [] => .ok ()
  | .mk (.conv k x fc fa rp) T cat loc :: es => do
    if k = .toTransparentUnion then checkExpr C x else checkExpr C (.mk (.conv k x fc fa rp) T cat loc)
    checkArgs C es
  | e :: es => do
    if e.isVaArgPack then pure () else checkExpr C e
    checkArgs C es

def checkOptExpr (C : Ctx) : Option Expr → Check
  | none => .ok ()
  | some e => checkExpr C e

def checkOptCond (C : Ctx) : Option Expr → Check
  | none => .ok ()
  | some c => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "for: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c

def checkStep (C : Ctx) (O : CType) (loc : SrcPos) : InitStep → Check
  | .store path v => do
    req (decide (StoreOK C.env O path v)) v.loc
      (C.fnMsg "initialisation: the path does not resolve, or the value has the wrong type (6.7.9)")
    checkExpr C v
  | .zero path =>
    req (pathType C.env.prog O path.toList).isSome loc
      (C.fnMsg "zero initialisation: the path does not resolve (6.7.9)")
  | .string path units count =>
    req (decide (StringStepOK C.env O path units count)) loc
      (C.fnMsg "string initialisation: not a character array, or too many units (6.7.9p14)")

def checkSteps (C : Ctx) (O : CType) (loc : SrcPos) : List InitStep → Check
  | [] => .ok ()
  | s :: ss => do checkStep C O loc s; checkSteps C O loc ss

/-- Check a statement. `loc` is the position of the nearest enclosing
expression, for messages. -/
def checkStmt (C : Ctx) (loc : SrcPos) : Stmt → Check
  | .expr e => do
    req (decide (e.cat = .rvalue)) e.loc
      (C.fnMsg "expression statement: the expression is not an rvalue (6.8.3, 6.3.2.1p2)")
    checkExpr C e
  | .init n ⟨steps⟩ =>
    match C.vars[n]? with
    | some v => do
      req (decide (v.name = n) && C.scope.contains n && C.blockSet.contains n) loc
        (C.fnMsg s!"initialisation of '{n}', which is not in scope or not a local of its block")
      checkSteps C v.type.ty loc steps
    | none => failAt loc (C.fnMsg s!"initialisation of an unknown object '{n}'")
  | .block locals ⟨body⟩ =>
    match localsFresh C locals with
    | some sc => checkStmts { C with env := C.env.enterBlock locals, scope := sc, blockSet := .ofList locals.toList } loc body
    | none => failAt loc (C.fnMsg "block: its locals are unknown, repeated or already in scope")
  | .ite c a b => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "if: the condition is not a scalar rvalue (6.8.4.1)")
    checkExpr C c
    checkStmt C c.loc a
    checkStmt C c.loc b
  | .while c s => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "while: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c
    checkStmt { C with env := C.env.enterLoop } c.loc s
  | .doWhile s c => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "do: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c
    checkStmt { C with env := C.env.enterLoop } c.loc s
  | .for cnd step s _ => do
    checkOptCond C cnd
    checkOptExpr C step
    checkStmt { C with env := C.env.enterLoop } loc s
  | .switch e s =>
    match switchKindOf C.env.target e.ty.ty with
    | some k => do
      req (decide (e.cat = .rvalue)) e.loc (C.fnMsg "switch: the controlling expression is not an rvalue")
      checkExpr C e
      let cs := casesAcc C.env.vmLive [] s
      req (rangesDisjointB (cs.filterMap (·.1.range?)) &&
          decide ((cs.filter (·.1 = .dflt)).length ≤ 1)) e.loc
        (C.fnMsg "switch: duplicate case value or default label (6.8.4.2p3)")
      req (cs.all fun c => decide (c.2 = C.env.vmLive)) e.loc
        (C.fnMsg "switch: a case label in the scope of a variably modified declaration (6.8.4.2p2)")
      checkStmt { C with env := C.env.enterSwitch k } e.loc s
    | none => failAt e.loc (C.fnMsg "switch: the controlling expression is not of a promoted integer type (6.8.4.2)")
  | .case lo hi s =>
    match C.env.switchKind with
    | some k => do
      req (decide (Representable C.env.target k lo ∧ Representable C.env.target k hi ∧ lo ≤ hi)) loc
        (C.fnMsg s!"case {lo}: not a value of the controlling type (6.8.4.2p5)")
      checkStmt C loc s
    | none => failAt loc (C.fnMsg "case label outside a switch (6.8.1p2)")
  | .default s => do
    req C.env.switchKind.isSome loc (C.fnMsg "default label outside a switch (6.8.1p2)")
    checkStmt C loc s
  | .label _ s => checkStmt C loc s
  | .goto n =>
    match C.labelLive[n]? with
    | some T => req (leavesB C.env.vmLive T C.env.frees) loc
        (C.fnMsg s!"goto '{n}' enters the scope of a variably modified declaration, or frees the wrong arrays (6.8.6.1)")
    | none => failAt loc (C.fnMsg s!"goto to an undefined label '{n}' (6.8.6.1)")
  | .computedGoto e => do
    req (decide (ComputedGotoOK C.env e)) e.loc
      (C.fnMsg "goto *: the target is not a void * rvalue, or a variably modified declaration is in scope at it or at a label (GCC manual, Labels as Values)")
    checkExpr C e
  | .break => do
    req C.env.canBreak loc (C.fnMsg "break outside a loop or switch (6.8.6.3)")
    req (leavesB C.env.vmLive C.env.breakLive C.env.frees) loc (C.fnMsg vlaJumpMsg)
  | .continue => do
    req C.env.canContinue loc (C.fnMsg "continue outside a loop (6.8.6.2)")
    req (leavesB C.env.vmLive C.env.continueLive C.env.frees) loc (C.fnMsg vlaJumpMsg)
  | .ret none => do
    req (decide (C.env.ret.ty = .void)) loc
      (C.fnMsg "return without a value in a function not returning void (6.8.6.4)")
    req (leavesB C.env.vmLive [] C.env.frees) loc (C.fnMsg vlaJumpMsg)
  | .ret (some e) => do
    req (decide (e.cat = .rvalue ∧ e.ty.ty.erase = C.env.ret.ty.nonAtomic.erase ∧ C.env.ret.ty ≠ .void)) e.loc
      (C.fnMsg "return: the value does not have the return type, or the function returns void (6.8.6.4)")
    req (leavesB C.env.vmLive [] C.env.frees) loc (C.fnMsg vlaJumpMsg)
    checkExpr C e
  | .null => .ok ()
  | .vlaBound .. | .vlaAlloc .. | .vmDecl _ | .vmStatic .. =>
    failAt loc (C.fnMsg "a variably modified declaration that is not a statement of a body")
  | .vlaFree _ => failAt loc (C.fnMsg "vlaFree that does not end a block")
  | .vlaExit fs j => do
    req (!fs.toList.isEmpty && C.env.frees.isEmpty && j.isJump) loc
      (C.fnMsg "vlaExit: no arrays, nested, or not around a jump")
    checkStmt { C with env := { C.env with frees := fs.toList } } loc j
  | .asm a ⟨outs⟩ ⟨ins⟩ => do
    req (decide (AsmOK C.env a ⟨outs⟩ ⟨ins⟩) && outs.all (fun x => !constTyB C.consts x.ty)) a.loc
      (C.fnMsg "asm: an operand or clobber does not fit its constraint, or an output is not modifiable (GCC manual, Extended Asm)")
    checkExprs C outs
    checkExprs C ins
  | .pragma _ => .ok ()

/-- Check the statements of a body, each in the scope the ones before it
leave; at the end, the arrays the body allocated are freed. -/
def checkStmts (C : Ctx) (loc : SrcPos) : List Stmt → Check
  | [] => req (leavesB C.env.vmLive C.env.blockLive []) loc (C.fnMsg vlaEndMsg)
  | s :: ss =>
    match lastFree? s ss with
    | some fs => req (!fs.toList.isEmpty && leavesB C.env.vmLive C.env.blockLive fs.toList) loc
        (C.fnMsg vlaEndMsg)
    | none =>
      bind (match s with
      | .vlaBound b e =>
        match C.vars[b]? with
        | some v => do
          req (C.scope.contains b && decide (v.name = b ∧ v.type.ty = .int C.env.target.sizeT ∧
              v.type.quals = {} ∧ BoundSizeOK C.env e)) loc
            (C.fnMsg s!"bound '{b}': not a size_t object in scope, or the size is not a promoted integer (6.7.6.2)")
          checkExpr C e
        | none => failAt loc (C.fnMsg s!"bound of an unknown object '{b}'")
      | .vlaAlloc x size align =>
        match C.vars[x]? with
        | some v => do
          req (!C.scope.contains x && isVLATy v.type.ty &&
              vlaSizeB C.env.target C.env.prog v.type.ty size && decide (v.name = x ∧ v.align = align) &&
              decide (∀ b ∈ typeBounds v.type.ty, (b, false) ∈ C.env.vmLive) &&
              (match alignOfTy C.env.target C.env.prog v.type.ty with
               | some a => align % a == 0
               | none => false)) loc
            (C.fnMsg s!"variable length array '{x}': bound by a block, not of a variable length array type, with bounds not set, or the wrong size or alignment (6.7.6.2)")
          checkExpr C size
        | none => failAt loc (C.fnMsg s!"allocation of an unknown object '{x}'")
      | .vmDecl x =>
        match C.vars[x]? with
        | some v =>
          req (C.scope.contains x && isVMTy v.type.ty && !isVLATy v.type.ty && decide (v.name = x)) loc
            (C.fnMsg s!"variably modified declaration of '{x}': not an object in scope of such a type (6.7.6)")
        | none => failAt loc (C.fnMsg s!"declaration of an unknown object '{x}'")
      | .vmStatic x T =>
        match C.syms[x]? with
        | some (.global g) =>
          req (decide (g.symbol = x ∧ g.linkage = .none) && isVMTy T.ty && !isVLATy T.ty &&
              decide (∀ b ∈ typeBounds T.ty, (b, false) ∈ C.env.vmLive) &&
              compatB C.env.target C.env.prog T.ty g.type.ty) loc
            (C.fnMsg s!"static variably modified declaration of '{x}': not a lifted object, not of such a type, with bounds not set, or of a type incompatible with the object's (6.7.6.2)")
        | _ => failAt loc (C.fnMsg s!"declaration of an unknown static object '{x}'")
      | s => checkStmt C loc s) fun _ =>
      checkStmts (C.after s) loc ss

end

/-! ## The expression and statement checkers on the recursors

`decide +kernel` unfolds `checkStmt` and `checkExpr`, defined by structural
recursion over the mutual block, through their `brecOn` table and the
`casesOn` of the block at every node (issue #424). `checkStmtK` is
`checkStmt` with the block's recursors, as the passes of `KernelRec` are:
the function on each type of the block (`checkKE`, `checkKN`, `checkKS`,
...) is that type's recursor with the same motives and minor premises
(`checkKRec%`), each premise the case of `checkExpr`, `checkStep` or
`checkStmt` for its constructor. A flag in the motives of expressions and
statements tells apart the two ways the lists check them: `checkArgs`
checks the operand of a conversion into a transparent union and skips a
`__builtin_va_arg_pack()` (`argCheck`), and `checkStmts` checks the
variably modified declarations that `checkStmt` rejects (`itemCheck`); in
the motive of an optional expression it marks a `for` condition
(`checkOptCond`). `checkStmtK_eq` proves it equal to `checkStmt`;
`checkFunction` decides through it, and the compiled code uses `checkStmt`
(`@[csimp]`).
-/

/-- A conversion into a transparent union (`checkArgs` checks its operand). -/
def isTUnion : ConvKind → Bool
  | .toTransparentUnion => true
  | _ => false

/-- `__builtin_va_arg_pack` (`Expr.isVaArgPack`). -/
def isVaArgPackB : Builtin → Bool
  | .vaArgPack => true
  | _ => false

/-- What `checkArgs` checks of one argument. -/
def argCheck (C : Ctx) (e : Expr) : Check :=
  match e with
  | .mk (.conv k x fc fa rp) T cat loc =>
    if k = .toTransparentUnion then checkExpr C x else checkExpr C (.mk (.conv k x fc fa rp) T cat loc)
  | e => if e.isVaArgPack then pure () else checkExpr C e

/-- What `checkStmts` checks of a statement of a body that does not end it. -/
def itemCheck (C : Ctx) (loc : SrcPos) (s : Stmt) : Check :=
  match s with
  | .vlaBound b e =>
    match C.vars[b]? with
    | some v => do
      req (C.scope.contains b && decide (v.name = b ∧ v.type.ty = .int C.env.target.sizeT ∧
          v.type.quals = {} ∧ BoundSizeOK C.env e)) loc
        (C.fnMsg s!"bound '{b}': not a size_t object in scope, or the size is not a promoted integer (6.7.6.2)")
      checkExpr C e
    | none => failAt loc (C.fnMsg s!"bound of an unknown object '{b}'")
  | .vlaAlloc x size align =>
    match C.vars[x]? with
    | some v => do
      req (!C.scope.contains x && isVLATy v.type.ty &&
          vlaSizeB C.env.target C.env.prog v.type.ty size && decide (v.name = x ∧ v.align = align) &&
          decide (∀ b ∈ typeBounds v.type.ty, (b, false) ∈ C.env.vmLive) &&
          (match alignOfTy C.env.target C.env.prog v.type.ty with
           | some a => align % a == 0
           | none => false)) loc
        (C.fnMsg s!"variable length array '{x}': bound by a block, not of a variable length array type, with bounds not set, or the wrong size or alignment (6.7.6.2)")
      checkExpr C size
    | none => failAt loc (C.fnMsg s!"allocation of an unknown object '{x}'")
  | .vmDecl x =>
    match C.vars[x]? with
    | some v =>
      req (C.scope.contains x && isVMTy v.type.ty && !isVLATy v.type.ty && decide (v.name = x)) loc
        (C.fnMsg s!"variably modified declaration of '{x}': not an object in scope of such a type (6.7.6)")
    | none => failAt loc (C.fnMsg s!"declaration of an unknown object '{x}'")
  | .vmStatic x T =>
    match C.syms[x]? with
    | some (.global g) =>
      req (decide (g.symbol = x ∧ g.linkage = .none) && isVMTy T.ty && !isVLATy T.ty &&
          decide (∀ b ∈ typeBounds T.ty, (b, false) ∈ C.env.vmLive) &&
          compatB C.env.target C.env.prog T.ty g.type.ty) loc
        (C.fnMsg s!"static variably modified declaration of '{x}': not a lifted object, not of such a type, with bounds not set, or of a type incompatible with the object's (6.7.6.2)")
    | _ => failAt loc (C.fnMsg s!"declaration of an unknown static object '{x}'")
  | s => checkStmt C loc s


/-- The recursor application of `checkK`: the motives and minor premises. -/
local macro "checkKRec%" r:ident : term => `(@$r
    (fun _ => Ctx → Bool → Check) (fun _ => Ctx → Bool → QualType → ValueCat → SrcPos → Check) (fun _ => Ctx → CType → SrcPos → Check) (fun _ => Ctx → Bool → SrcPos → Check) (fun _ => Ctx → Bool → Check) (fun _ => Ctx → CType → SrcPos → Check) (fun _ => Ctx → SrcPos → Check) (fun _ => Ctx → Bool → Check) (fun _ => Ctx → Bool → Check) (fun _ => Ctx → CType → SrcPos → Check) (fun _ => Ctx → SrcPos → Check)
    (fun node ty cat loc node_ih => fun C asArg => node_ih C asArg ty cat loc)
    (fun v => fun C asArg T cat loc =>
      match v with
        | .local n => do
          common C T cat loc
          match C.vars[n]? with
          | some v =>
            req (decide (cat = .lvalue ∧ v.name = n ∧
                  (T.erase = v.type.erase ∨ v.type.incompleteView.map QualType.erase = some T.erase)) &&
                (C.scope.contains n || decide ((n, true) ∈ C.env.vmLive))) loc
              (C.fnMsg s!"local '{n}': not in scope, not an lvalue, or wrong type (6.5.1)")
          | none => failAt loc (C.fnMsg s!"reference to an unknown local '{n}'")
        | .global s none => do
          common C T cat loc
          match C.syms[s]? with
          | some (.global g) =>
            req (decide (cat = .lvalue ∧ g.symbol = s ∧ T.quals = g.type.quals) &&
                compatB C.env.target C.env.prog T.ty g.type.ty) loc
              (C.fnMsg s!"object '{s}': not an lvalue of a type compatible with its declared type (6.5.1, 6.2.7)")
          | some (.function f) =>
            req (decide (cat = .lvalue ∧ f.symbol = s ∧ T.quals = {}) &&
                compatB C.env.target C.env.prog T.ty (.function f.type)) loc
              (C.fnMsg s!"function designator '{s}' does not have a type compatible with the function's (6.5.1, 6.2.7)")
          | _ => failAt loc (C.fnMsg s!"reference to an unknown symbol '{s}'")
        | .global s (some n) => do
          common C T cat loc
          match C.shared[n]?, C.syms[s]? with
          | some (.global g), some (.global _) =>
            req (decide (cat = .lvalue ∧ g.name = n ∧ g.symbol = s ∧ T.quals = g.type.quals) &&
                compatB C.env.target C.env.prog T.ty g.type.ty) loc
              (C.fnMsg s!"object '{n}' (symbol '{s}'): not an lvalue of a type compatible with that name's (6.5.1, 6.2.7)")
          | some (.function f), some (.function _) =>
            req (decide (cat = .lvalue ∧ f.name = n ∧ f.symbol = s ∧ T.quals = {}) &&
                compatB C.env.target C.env.prog T.ty (.function f.type)) loc
              (C.fnMsg s!"function designator '{n}' (symbol '{s}') does not have a type compatible with that name's (6.5.1, 6.2.7)")
          | _, _ => failAt loc (C.fnMsg s!"reference to '{n}', not another name of an entity of symbol '{s}'")
      )
    (fun v => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (IntConstOK C.env v T cat)) loc
          (C.fnMsg s!"integer constant {v} is not a representable rvalue of its type (6.4.4.1)")
      )
    (fun bits => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (FloatConstOK C.env bits T cat)) loc (C.fnMsg "malformed floating constant (6.4.4.2)")
      )
    (fun re im => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (ComplexConstOK re im T cat)) loc (C.fnMsg "malformed complex constant")
      )
    (fun s => fun C asArg T cat loc => do
        common C T cat loc
        match C.syms[s]? with
        | some (.string sd) =>
          req (decide (cat = .lvalue ∧ sd.symbol = s ∧ sd.TypeOK T)) loc
            (C.fnMsg s!"string literal '{s}' does not have its array type (6.4.5)")
        | _ => failAt loc (C.fnMsg s!"unknown string literal '{s}'")
      )
    (fun A v _erasedVM => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (SizeofOK C.env A v T cat)) loc
          (C.fnMsg s!"sizeof: {v} is not the size of its operand type, or the result is not a size_t rvalue (6.5.3.4)")
      )
    (fun A v _erasedVM => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AlignofOK C.env A v T cat)) loc
          (C.fnMsg s!"_Alignof: {v} is not the alignment of its operand type, or the result is not a size_t rvalue (6.5.3.4)")
      )
    (fun A sz sz_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (VlaSizeofOK C.env A sz T cat)) loc
          (C.fnMsg "sizeof of a variable length array type: not its canonical size expression (6.5.3.4)")
        sz_ih C false
      )
    (fun b e rest e_ih rest_ih => fun C asArg T cat loc => do
        common C T cat loc
        match C.vars[b]? with
        | some v => do
          req (C.scope.contains b && decide (VlaBoundExprOK C.env v b e rest T cat)) loc
            (C.fnMsg s!"bound '{b}' of a type name: not a size_t object in scope, the size is not a promoted integer, or the operand is not an rvalue of the type (6.7.6.2)")
          e_ih C false
          rest_ih C false
        | none => failAt loc (C.fnMsg s!"bound of an unknown object '{b}'")
      )
    (fun k x fc _fenvAccess rp x_ih => fun C asArg T cat loc => cond (asArg && isTUnion k) (x_ih C false) <| do
        common C T cat loc
        req (decide (cat = .rvalue ∧ ConvOK C.env k x T)) loc
          (C.fnMsg s!"conversion {repr k}: the source and target types are not an allowed pair (6.3)")
        req (decide (CastFlagOK C.env k fc x T)) loc
          (C.fnMsg (if fc then s!"conversion {repr k}: not one a cast performs (6.5.4)"
            else "an identity conversion that is not a cast expression (6.5.4)"))
        req (decide (ReplacedOK C.env k rp)) loc
          (C.fnMsg s!"conversion {repr k}: replaces the source conversions {repr rp}, which only a pointer conversion folded in a static initialiser may (docs/AST.md)")
        x_ih C false
      )
    (fun op k x x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (UnaryOK C.env op k x T cat)) loc
          (C.fnMsg "unary operator: operand, result type and arithmetic disagree (6.5.3.3)")
        x_ih C false
      )
    (fun x x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (LogNotOK C.env x T cat)) loc (C.fnMsg "'!' needs a scalar rvalue (6.5.3.3)")
        x_ih C false
      )
    (fun op k l r _fenvAccess l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (ArithOK C.env op k l r T cat)) loc
          (C.fnMsg s!"arithmetic {repr op} at {repr k}: operand types do not match (6.5.5-6.5.12)")
        l_ih C false
        r_ih C false
      )
    (fun op k l r _fenvAccess l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (CmpOK C.env op k l r T cat)) loc
          (C.fnMsg s!"comparison at {repr k}: operand types do not match (6.5.8, 6.5.9)")
        l_ih C false
        r_ih C false
      )
    (fun ptr idx sz _subtract ptr_ih idx_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (PtrAddOK C.env ptr idx sz T cat)) loc
          (C.fnMsg "pointer arithmetic: operand types or element size wrong (6.5.6)")
        ptr_ih C false
        idx_ih C false
      )
    (fun l r sz l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧
            T.ty = .int C.env.target.ptrdiffT ∧ ptrElemSize C.env.target C.env.prog l.ty.ty = some sz ∧
            ptrElemSize C.env.target C.env.prog r.ty.ty = some sz ∧ sz > 0) &&
          ptrPairCompat C.env.target C.env.prog l.ty.ty r.ty.ty) loc
          (C.fnMsg "pointer subtraction: incompatible pointers or wrong element size (6.5.6)")
        l_ih C false
        r_ih C false
      )
    (fun ptr idx sz _subtract ptr_ih idx_ih sz_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (vmPtrAddB C.env ptr idx sz T cat) loc
          (C.fnMsg "pointer arithmetic on a variable length array pointee: operand types or size expression wrong (6.5.6)")
        ptr_ih C false
        idx_ih C false
        sz_ih C false
      )
    (fun l r sz l_ih r_ih sz_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.ty = .int C.env.target.ptrdiffT) &&
            sizedPointeeB C.env l.ty.ty && sizedPointeeB C.env r.ty.ty &&
            ptrPairCompat C.env.target C.env.prog l.ty.ty r.ty.ty &&
            (pointeeSizeB C.env sz l.ty.ty || pointeeSizeB C.env sz r.ty.ty)) loc
          (C.fnMsg "pointer subtraction on a variable length array pointee: incompatible pointers or wrong size expression (6.5.6)")
        l_ih C false
        r_ih C false
        sz_ih C false
      )
    (fun l r l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'&&' needs scalar rvalues (6.5.13)")
        l_ih C false
        r_ih C false
      )
    (fun l r l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'||' needs scalar rvalues (6.5.14)")
        l_ih C false
        r_ih C false
      )
    (fun c a b c_ih a_ih b_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (CondOK C.env c a b T cat)) loc
          (C.fnMsg "conditional: arms do not have the result type (6.5.15)")
        c_ih C false
        a_ih C false
        b_ih C false
      )
    (fun l r l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (CommaOK l r T cat)) loc
          (C.fnMsg "comma: an operand is not an rvalue, or the result type is not the right operand's (6.5.17)")
        l_ih C false
        r_ih C false
      )
    (fun x sub x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (DerefOK x sub T cat)) loc
          (C.fnMsg "'*' needs a pointer rvalue, gives its pointee lvalue (6.5.3.2); a subscript, of a pointer plus an index (6.5.2.1)")
        x_ih C false
      )
    (fun x x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AddrOfOK x T cat) && !isRegVarExpr C.env x) loc
          (C.fnMsg "'&' needs a non-bit-field lvalue that is not a register variable, gives a pointer to its type (6.5.3.2)")
        x_ih C false
      )
    (fun f l => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (LabelAddrOK C.env f l T cat)) loc
          (C.fnMsg s!"'&&{l}': not a label of the function '{f}' outside its statement expressions, or not of type void * (GCC manual, Labels as Values)")
      )
    (fun x c i x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (MemberOK C.env false x c i T cat)) loc
          (C.fnMsg s!"member {i} of composite {c}: out of range, a bit-field, or wrong type (6.5.2.3)")
        x_ih C false
      )
    (fun x c i x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (MemberOK C.env true x c i T cat)) loc
          (C.fnMsg s!"bit-field {i} of composite {c}: out of range, not a bit-field, or wrong type (6.5.2.3)")
        x_ih C false
      )
    (fun _imag x x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (ComplexPartOK x T cat)) loc
          (C.fnMsg "__real__/__imag__: the operand is not complex, or the result is not its part")
        x_ih C false
      )
    (fun l r l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AssignOK C.env l r T cat) && !constTyB C.consts l.ty)
          loc (C.fnMsg "assignment: not a modifiable lvalue, or operand types differ (6.5.16.1)")
        l_ih C false
        r_ih C false
      )
    (fun op k l r ct toC fromC _fenvAccess l_ih r_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (CompoundAssignOK C.env op k l r ct toC fromC T cat) &&
            !constTyB C.consts l.ty)
          loc (C.fnMsg "compound assignment: operands, computation type or conversions wrong (6.5.16.2)")
        l_ih C false
        r_ih C false
      )
    (fun l idx sz _subtract l_ih idx_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (PtrCompoundAssignOK C.env l idx sz T cat) &&
            !constTyB C.consts l.ty)
          loc (C.fnMsg "pointer compound assignment: operands or element size wrong (6.5.16.2)")
        l_ih C false
        idx_ih C false
      )
    (fun l q sz fromC l_ih q_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (IntPtrAddAssignOK C.env l q sz fromC T cat) &&
            !constTyB C.consts l.ty)
          loc (C.fnMsg "integer += pointer: operands, element size or conversion wrong")
        l_ih C false
        q_ih C false
      )
    (fun _pre _inc l k ct _fenvAccess l_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (IncDecOK C.env l k ct T cat) &&
            !constTyB C.consts l.ty)
          loc (C.fnMsg "increment/decrement: not a modifiable arithmetic lvalue, or wrong arithmetic (6.5.2.4)")
        l_ih C false
      )
    (fun _pre _inc l sz l_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (PtrIncDecOK C.env l sz T cat) &&
            !constTyB C.consts l.ty)
          loc (C.fnMsg "pointer increment/decrement: not a modifiable lvalue or wrong element size (6.5.2.4)")
        l_ih C false
      )
    (fun l idx sz _subtract l_ih idx_ih sz_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (cat = .rvalue ∧ LvalueShapeOK C.env l ∧ idx.cat = .rvalue ∧
              NoPendingPromotion C.env idx ∧ isIntegerTy C.env.prog idx.ty.ty ∧
              isPromotedArith C.env.target idx.ty.ty ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase) &&
            vmPointeeSizeB C.env sz l.ty.ty && !constTyB C.consts l.ty)
          loc (C.fnMsg "pointer compound assignment on a variable length array pointee: operands or size expression wrong (6.5.16.2)")
        l_ih C false
        idx_ih C false
        sz_ih C false
      )
    (fun _pre _inc l sz l_ih sz_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (cat = .rvalue ∧ LvalueShapeOK C.env l ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase) &&
            vmPointeeSizeB C.env sz l.ty.ty && !constTyB C.consts l.ty)
          loc (C.fnMsg "pointer increment/decrement on a variable length array pointee: not a modifiable lvalue or wrong size expression (6.5.2.4)")
        l_ih C false
        sz_ih C false
      )
    (fun fn args ft g fn_ih args_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (CallOK C.env fn args ft T cat)) loc
          (C.fnMsg "call: callee type, argument count or argument types wrong (6.5.2.2)")
        req (decide (GeneratedCallOK C.env fn ft g)) loc
          (C.fnMsg "generated call: not a direct call of a generic libatomic helper of its type")
        fn_ih C false
        args_ih C true
      )
    (fun b args name _fenvAccess args_ih => fun C asArg T cat loc => cond (asArg && isVaArgPackB b) (pure ()) <| do
        common C T cat loc
        req (decide (BuiltinOK C.env b args name T cat)) loc
          (C.fnMsg s!"builtin {name}: wrong operands or result type")
        args_ih C false
      )
    (fun ap ap_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (VaArgOK C.env ap T cat)) loc (C.fnMsg "va_arg: wrong operand or type (7.16.1.1)")
        ap_ih C false
      )
    (fun n init init_ih => fun C asArg T cat loc => do
        common C T cat loc
        match C.vars[n]? with
        | some v => do
          req (decide (cat = .lvalue ∧ v.name = n ∧ T.erase = v.type.erase) && C.scope.contains n) loc
            (C.fnMsg s!"compound literal '{n}': not in scope or wrong type (6.5.2.5)")
          init_ih C v.type.ty loc
        | none => failAt loc (C.fnMsg s!"compound literal '{n}' is not an object of the function")
      )
    (fun locals body value body_ih value_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (StmtExprValueOK value T cat)) loc
          (C.fnMsg "statement expression: result type is not the value's")
        match localsFresh C locals with
        | some sc =>
          let newLabels := labelsOf C.env.vmLive body.toList
          match insertFresh C.labels (newLabels.map Prod.fst) with
          | some ls =>
            let ll := newLabels.foldl (fun m x => m.insert x.1 x.2) C.labelLive
            let C' : Ctx := { C with env := C.env.enterStmtExpr locals body, scope := sc, blockSet := .ofList locals.toList, labels := ls, labelLive := ll }
            body_ih C' loc
            value_ih C' false
          | none => failAt loc (C.fnMsg "statement expression: duplicate label (6.8.1)")
        | none => failAt loc (C.fnMsg "statement expression: its locals are unknown, repeated or already in scope")
      )
    (fun x o _buffer x_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AtomicLoadOK C.env x o T cat)) loc
          (C.fnMsg s!"atomic load ({o.name}): not a lock-free object, a load order, or its value type (7.17.7.2)")
        x_ih C false
      )
    (fun x v o b x_ih v_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AtomicStoreOK C.env x v o b T cat) && !constTyB C.consts x.ty) loc
          (C.fnMsg s!"atomic store ({o.name}): not a modifiable lock-free object, a store order, or the value type (7.17.7.1)")
        x_ih C false
        v_ih C false
      )
    (fun x v _order b x_ih v_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AtomicExchangeOK C.env x v b T cat) && !constTyB C.consts x.ty) loc
          (C.fnMsg "atomic exchange: not a modifiable lock-free object, or the value type (7.17.7.3)")
        x_ih C false
        v_ih C false
      )
    (fun op x v _fetchOld _order x_ih v_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AtomicRMWOK C.env op x v T cat) && !constTyB C.consts x.ty) loc
          (C.fnMsg "atomic read-modify-write: not a modifiable lock-free object, or the operation, operand or computation type is wrong (7.17.7.5)")
        x_ih C false
        v_ih C false
      )
    (fun x e d _weak s f b wb x_ih e_ih d_ih => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (AtomicCmpxchgOK C.env x e d s f b wb T cat) && !constTyB C.consts x.ty &&
            !constTyB C.consts e.ty) loc
          (C.fnMsg s!"atomic compare-exchange ({s.name}, {f.name}): the objects, value types or orders are wrong (7.17.7.4)")
        x_ih C false
        e_ih C false
        d_ih C false
      )
    (fun _order => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_thread_fence is a void rvalue (7.17.4)")
      )
    (fun _order => fun C asArg T cat loc => do
        common C T cat loc
        req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_signal_fence is a void rvalue (7.17.4)")
      )
    (fun path v v_ih => fun C O loc => do
        req (decide (StoreOK C.env O path v)) v.loc
          (C.fnMsg "initialisation: the path does not resolve, or the value has the wrong type (6.7.9)")
        v_ih C false
      )
    (fun path => fun C O loc =>
        req (pathType C.env.prog O path.toList).isSome loc
          (C.fnMsg "zero initialisation: the path does not resolve (6.7.9)")
      )
    (fun path units count => fun C O loc =>
        req (decide (StringStepOK C.env O path units count)) loc
          (C.fnMsg "string initialisation: not a character array, or too many units (6.7.9p14)")
      )
    (fun e e_ih => fun C _asItem loc => do
        req (decide (e.cat = .rvalue)) e.loc
          (C.fnMsg "expression statement: the expression is not an rvalue (6.8.3, 6.3.2.1p2)")
        e_ih C false
      )
    (fun n steps steps_ih => fun C _asItem loc =>
        match C.vars[n]? with
        | some v => do
          req (decide (v.name = n) && C.scope.contains n && C.blockSet.contains n) loc
            (C.fnMsg s!"initialisation of '{n}', which is not in scope or not a local of its block")
          steps_ih C v.type.ty loc
        | none => failAt loc (C.fnMsg s!"initialisation of an unknown object '{n}'")
      )
    (fun locals body body_ih => fun C _asItem loc =>
        match localsFresh C locals with
        | some sc => body_ih { C with env := C.env.enterBlock locals, scope := sc, blockSet := .ofList locals.toList } loc
        | none => failAt loc (C.fnMsg "block: its locals are unknown, repeated or already in scope")
      )
    (fun c a b c_ih a_ih b_ih => fun C _asItem _loc => do
        req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "if: the condition is not a scalar rvalue (6.8.4.1)")
        c_ih C false
        a_ih C false c.loc
        b_ih C false c.loc
      )
    (fun c s c_ih s_ih => fun C _asItem _loc => do
        req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "while: the condition is not a scalar rvalue (6.8.5)")
        c_ih C false
        s_ih { C with env := C.env.enterLoop } false c.loc
      )
    (fun s c s_ih c_ih => fun C _asItem _loc => do
        req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "do: the condition is not a scalar rvalue (6.8.5)")
        c_ih C false
        s_ih { C with env := C.env.enterLoop } false c.loc
      )
    (fun cnd step s _init cnd_ih step_ih s_ih => fun C _asItem loc => do
        cnd_ih C true
        step_ih C false
        s_ih { C with env := C.env.enterLoop } false loc
      )
    (fun e s e_ih s_ih => fun C _asItem _loc =>
        match switchKindOf C.env.target e.ty.ty with
        | some k => do
          req (decide (e.cat = .rvalue)) e.loc (C.fnMsg "switch: the controlling expression is not an rvalue")
          e_ih C false
          let cs := casesAcc C.env.vmLive [] s
          req (rangesDisjointB (cs.filterMap (·.1.range?)) &&
              decide ((cs.filter (·.1 = .dflt)).length ≤ 1)) e.loc
            (C.fnMsg "switch: duplicate case value or default label (6.8.4.2p3)")
          req (cs.all fun c => decide (c.2 = C.env.vmLive)) e.loc
            (C.fnMsg "switch: a case label in the scope of a variably modified declaration (6.8.4.2p2)")
          s_ih { C with env := C.env.enterSwitch k } false e.loc
        | none => failAt e.loc (C.fnMsg "switch: the controlling expression is not of a promoted integer type (6.8.4.2)")
      )
    (fun lo hi s s_ih => fun C _asItem loc =>
        match C.env.switchKind with
        | some k => do
          req (decide (Representable C.env.target k lo ∧ Representable C.env.target k hi ∧ lo ≤ hi)) loc
            (C.fnMsg s!"case {lo}: not a value of the controlling type (6.8.4.2p5)")
          s_ih C false loc
        | none => failAt loc (C.fnMsg "case label outside a switch (6.8.1p2)")
      )
    (fun s s_ih => fun C _asItem loc => do
        req C.env.switchKind.isSome loc (C.fnMsg "default label outside a switch (6.8.1p2)")
        s_ih C false loc
      )
    (fun _name s s_ih => fun C _asItem loc => s_ih C false loc)
    (fun n => fun C _asItem loc =>
        match C.labelLive[n]? with
        | some T => req (leavesB C.env.vmLive T C.env.frees) loc
            (C.fnMsg s!"goto '{n}' enters the scope of a variably modified declaration, or frees the wrong arrays (6.8.6.1)")
        | none => failAt loc (C.fnMsg s!"goto to an undefined label '{n}' (6.8.6.1)")
      )
    (fun e e_ih => fun C _asItem _loc => do
        req (decide (ComputedGotoOK C.env e)) e.loc
          (C.fnMsg "goto *: the target is not a void * rvalue, or a variably modified declaration is in scope at it or at a label (GCC manual, Labels as Values)")
        e_ih C false
      )
    (fun C _asItem loc => do
        req C.env.canBreak loc (C.fnMsg "break outside a loop or switch (6.8.6.3)")
        req (leavesB C.env.vmLive C.env.breakLive C.env.frees) loc (C.fnMsg vlaJumpMsg)
      )
    (fun C _asItem loc => do
        req C.env.canContinue loc (C.fnMsg "continue outside a loop (6.8.6.2)")
        req (leavesB C.env.vmLive C.env.continueLive C.env.frees) loc (C.fnMsg vlaJumpMsg)
      )
    (fun e e_ih => fun C _asItem loc =>
        match e with
        | none => do
          req (decide (C.env.ret.ty = .void)) loc
            (C.fnMsg "return without a value in a function not returning void (6.8.6.4)")
          req (leavesB C.env.vmLive [] C.env.frees) loc (C.fnMsg vlaJumpMsg)
        | some e => do
          req (decide (e.cat = .rvalue ∧ e.ty.ty.erase = C.env.ret.ty.nonAtomic.erase ∧ C.env.ret.ty ≠ .void)) e.loc
            (C.fnMsg "return: the value does not have the return type, or the function returns void (6.8.6.4)")
          req (leavesB C.env.vmLive [] C.env.frees) loc (C.fnMsg vlaJumpMsg)
          e_ih C false
      )
    (fun _C _asItem _loc => .ok ())
    (fun b e e_ih => fun C asItem loc => cond asItem
        (match C.vars[b]? with
          | some v => do
            req (C.scope.contains b && decide (v.name = b ∧ v.type.ty = .int C.env.target.sizeT ∧
                v.type.quals = {} ∧ BoundSizeOK C.env e)) loc
              (C.fnMsg s!"bound '{b}': not a size_t object in scope, or the size is not a promoted integer (6.7.6.2)")
            e_ih C false
          | none => failAt loc (C.fnMsg s!"bound of an unknown object '{b}'"))
        (failAt loc (C.fnMsg "a variably modified declaration that is not a statement of a body"))
      )
    (fun x size align size_ih => fun C asItem loc => cond asItem
        (match C.vars[x]? with
          | some v => do
            req (!C.scope.contains x && isVLATy v.type.ty &&
                vlaSizeB C.env.target C.env.prog v.type.ty size && decide (v.name = x ∧ v.align = align) &&
                decide (∀ b ∈ typeBounds v.type.ty, (b, false) ∈ C.env.vmLive) &&
                (match alignOfTy C.env.target C.env.prog v.type.ty with
                 | some a => align % a == 0
                 | none => false)) loc
              (C.fnMsg s!"variable length array '{x}': bound by a block, not of a variable length array type, with bounds not set, or the wrong size or alignment (6.7.6.2)")
            size_ih C false
          | none => failAt loc (C.fnMsg s!"allocation of an unknown object '{x}'"))
        (failAt loc (C.fnMsg "a variably modified declaration that is not a statement of a body"))
      )
    (fun _names => fun C _asItem loc => failAt loc (C.fnMsg "vlaFree that does not end a block"))
    (fun fs j j_ih => fun C _asItem loc => do
        req (!fs.toList.isEmpty && C.env.frees.isEmpty && j.isJump) loc
          (C.fnMsg "vlaExit: no arrays, nested, or not around a jump")
        j_ih { C with env := { C.env with frees := fs.toList } } false loc
      )
    (fun x => fun C asItem loc => cond asItem
        (match C.vars[x]? with
          | some v =>
            req (C.scope.contains x && isVMTy v.type.ty && !isVLATy v.type.ty && decide (v.name = x)) loc
              (C.fnMsg s!"variably modified declaration of '{x}': not an object in scope of such a type (6.7.6)")
          | none => failAt loc (C.fnMsg s!"declaration of an unknown object '{x}'"))
        (failAt loc (C.fnMsg "a variably modified declaration that is not a statement of a body"))
      )
    (fun x T => fun C asItem loc => cond asItem
        (match C.syms[x]? with
          | some (.global g) =>
            req (decide (g.symbol = x ∧ g.linkage = .none) && isVMTy T.ty && !isVLATy T.ty &&
                decide (∀ b ∈ typeBounds T.ty, (b, false) ∈ C.env.vmLive) &&
                compatB C.env.target C.env.prog T.ty g.type.ty) loc
              (C.fnMsg s!"static variably modified declaration of '{x}': not a lifted object, not of such a type, with bounds not set, or of a type incompatible with the object's (6.7.6.2)")
          | _ => failAt loc (C.fnMsg s!"declaration of an unknown static object '{x}'"))
        (failAt loc (C.fnMsg "a variably modified declaration that is not a statement of a body"))
      )
    (fun a outs ins outs_ih ins_ih => fun C _asItem _loc => do
        req (decide (AsmOK C.env a outs ins) && outs.toList.all (fun x => !constTyB C.consts x.ty)) a.loc
          (C.fnMsg "asm: an operand or clobber does not fit its constraint, or an output is not modifiable (GCC manual, Extended Asm)")
        outs_ih C false
        ins_ih C false
      )
    (fun _d => fun _C _asItem _loc => .ok ())
    (fun _l l_ih => l_ih)
    (fun _l l_ih => l_ih)
    (fun _l l_ih => l_ih)
    (fun _C _asCond => .ok ())
    (fun c c_ih => fun C asCond => cond asCond
        (do
          req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "for: the condition is not a scalar rvalue (6.8.5)")
          c_ih C false)
        (c_ih C false)
      )
    (fun _C _asArg => .ok ())
    (fun _h _t h_ih t_ih => fun C asArg => do
        h_ih C asArg
        t_ih C asArg
      )
    (fun _C _O _loc => .ok ())
    (fun _h _t h_ih t_ih => fun C O loc => do
        h_ih C O loc
        t_ih C O loc
      )
    (fun C loc => req (leavesB C.env.vmLive C.env.blockLive []) loc (C.fnMsg vlaEndMsg))
    (fun s ss s_ih ss_ih => fun C loc =>
        match lastFree? s ss with
        | some fs => req (!fs.toList.isEmpty && leavesB C.env.vmLive C.env.blockLive fs.toList) loc
            (C.fnMsg vlaEndMsg)
        | none => bind (s_ih C true loc) fun _ => ss_ih (C.after s) loc
      ))

noncomputable def checkKE : Expr → Ctx → Bool → Check := checkKRec% Expr.rec
noncomputable def checkKN : ExprNode → Ctx → Bool → QualType → ValueCat → SrcPos → Check := checkKRec% ExprNode.rec
noncomputable def checkKI : InitStep → Ctx → CType → SrcPos → Check := checkKRec% InitStep.rec
noncomputable def checkKS : Stmt → Ctx → Bool → SrcPos → Check := checkKRec% Stmt.rec
noncomputable def checkKEa : Array Expr → Ctx → Bool → Check := checkKRec% Expr.rec_1
noncomputable def checkKIa : Array InitStep → Ctx → CType → SrcPos → Check := checkKRec% Expr.rec_2
noncomputable def checkKSa : Array Stmt → Ctx → SrcPos → Check := checkKRec% Expr.rec_3
noncomputable def checkKO : Option Expr → Ctx → Bool → Check := checkKRec% Expr.rec_4
noncomputable def checkKEs : List Expr → Ctx → Bool → Check := checkKRec% Expr.rec_5
noncomputable def checkKIs : List InitStep → Ctx → CType → SrcPos → Check := checkKRec% Expr.rec_6
noncomputable def checkKSs : List Stmt → Ctx → SrcPos → Check := checkKRec% Expr.rec_7

theorem checkArgs_cons (C : Ctx) (e : Expr) (es : List Expr) :
    checkArgs C (e :: es) = (do argCheck C e; checkArgs C es) := by
  rcases e with ⟨n, T, cat, loc⟩
  cases n <;> first | rfl | (simp only [checkArgs, argCheck]; split <;> rfl)

theorem checkStmts_cons (C : Ctx) (loc : SrcPos) (s : Stmt) (ss : List Stmt) :
    checkStmts C loc (s :: ss) =
      match lastFree? s ss with
      | some fs => req (!fs.toList.isEmpty && leavesB C.env.vmLive C.env.blockLive fs.toList) loc
          (C.fnMsg vlaEndMsg)
      | none => bind (itemCheck C loc s) fun _ => checkStmts (C.after s) loc ss := by
  cases s <;> first | rfl | (cases ss <;> rfl) | (simp only [checkStmts, itemCheck]; split <;> rfl)

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
theorem checkStmtK_spec : ∀ s : Stmt,
    (∀ C loc, checkStmt C loc s = checkKS s C false loc) ∧ (∀ C loc, itemCheck C loc s = checkKS s C true loc) :=
  @Stmt.rec
    (fun x => (∀ C, checkExpr C x = checkKE x C false) ∧ (∀ C, argCheck C x = checkKE x C true))
    (fun x => ∀ T cat loc, (∀ C, checkExpr C (.mk x T cat loc) = checkKN x C false T cat loc) ∧
      (∀ C, argCheck C (.mk x T cat loc) = checkKN x C true T cat loc))
    (fun x => ∀ C O loc, checkStep C O loc x = checkKI x C O loc)
    (fun x => (∀ C loc, checkStmt C loc x = checkKS x C false loc) ∧ (∀ C loc, itemCheck C loc x = checkKS x C true loc))
    (fun x => (∀ C, checkExprs C x.toList = checkKEa x C false) ∧ (∀ C, checkArgs C x.toList = checkKEa x C true))
    (fun x => ∀ C O loc, checkSteps C O loc x.toList = checkKIa x C O loc)
    (fun x => ∀ C loc, checkStmts C loc x.toList = checkKSa x C loc)
    (fun x => (∀ C, checkOptExpr C x = checkKO x C false) ∧ (∀ C, checkOptCond C x = checkKO x C true))
    (fun x => (∀ C, checkExprs C x = checkKEs x C false) ∧ (∀ C, checkArgs C x = checkKEs x C true))
    (fun x => ∀ C O loc, checkSteps C O loc x = checkKIs x C O loc)
    (fun x => ∀ C loc, checkStmts C loc x = checkKSs x C loc)
    (fun a_node a_ty a_cat a_loc a_node_ih => a_node_ih a_ty a_cat a_loc)
    (fun a_v => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.var a_v) T cat loc) = checkKN (.var a_v) C false T cat loc := by
        intro C; rcases a_v with n | ⟨s, _ | n⟩ <;> (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_value => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.intConst a_value) T cat loc) = checkKN (.intConst a_value) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_v => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.floatConst a_v) T cat loc) = checkKN (.floatConst a_v) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_re a_im => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.complexConst a_re a_im) T cat loc) = checkKN (.complexConst a_re a_im) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_symbol => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.stringLit a_symbol) T cat loc) = checkKN (.stringLit a_symbol) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_operand a_value a_erasedVM => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.sizeofType a_operand a_value a_erasedVM) T cat loc) = checkKN (.sizeofType a_operand a_value a_erasedVM) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_operand a_value a_erasedVM => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.alignofType a_operand a_value a_erasedVM) T cat loc) = checkKN (.alignofType a_operand a_value a_erasedVM) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_operand a_size a_size_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vlaSizeof a_operand a_size) T cat loc) = checkKN (.vlaSizeof a_operand a_size) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_bound a_size a_rest a_size_ih a_rest_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vlaBoundExpr a_bound a_size a_rest) T cat loc) = checkKN (.vlaBoundExpr a_bound a_size a_rest) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_kind a_e a_fromCast a_fenvAccess a_replaced a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.conv a_kind a_e a_fromCast a_fenvAccess a_replaced) T cat loc) = checkKN (.conv a_kind a_e a_fromCast a_fenvAccess a_replaced) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C => by cases a_kind <;> first | exact h1 C | exact a_e_ih.1 C⟩)
    (fun a_op a_kind a_e a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.unary a_op a_kind a_e) T cat loc) = checkKN (.unary a_op a_kind a_e) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.logNot a_e) T cat loc) = checkKN (.logNot a_e) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.arith a_op a_kind a_lhs a_rhs a_fenvAccess) T cat loc) = checkKN (.arith a_op a_kind a_lhs a_rhs a_fenvAccess) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_op a_kind a_lhs a_rhs a_fenvAccess a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.cmp a_op a_kind a_lhs a_rhs a_fenvAccess) T cat loc) = checkKN (.cmp a_op a_kind a_lhs a_rhs a_fenvAccess) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.ptrAdd a_ptr a_idx a_elemSize a_subtract) T cat loc) = checkKN (.ptrAdd a_ptr a_idx a_elemSize a_subtract) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.ptrDiff a_lhs a_rhs a_elemSize) T cat loc) = checkKN (.ptrDiff a_lhs a_rhs a_elemSize) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_ptr a_idx a_elemSize a_subtract a_ptr_ih a_idx_ih a_elemSize_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vmPtrAdd a_ptr a_idx a_elemSize a_subtract) T cat loc) = checkKN (.vmPtrAdd a_ptr a_idx a_elemSize a_subtract) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_elemSize a_lhs_ih a_rhs_ih a_elemSize_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vmPtrDiff a_lhs a_rhs a_elemSize) T cat loc) = checkKN (.vmPtrDiff a_lhs a_rhs a_elemSize) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.logAnd a_lhs a_rhs) T cat loc) = checkKN (.logAnd a_lhs a_rhs) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.logOr a_lhs a_rhs) T cat loc) = checkKN (.logOr a_lhs a_rhs) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.cond a_c a_t a_e) T cat loc) = checkKN (.cond a_c a_t a_e) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.comma a_lhs a_rhs) T cat loc) = checkKN (.comma a_lhs a_rhs) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_subscript a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.deref a_e a_subscript) T cat loc) = checkKN (.deref a_e a_subscript) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.addrOf a_e) T cat loc) = checkKN (.addrOf a_e) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_function a_label => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.labelAddr a_function a_label) T cat loc) = checkKN (.labelAddr a_function a_label) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_composite a_index a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.member a_e a_composite a_index) T cat loc) = checkKN (.member a_e a_composite a_index) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_composite a_index a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.bitField a_e a_composite a_index) T cat loc) = checkKN (.bitField a_e a_composite a_index) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_imag a_e a_e_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.complexPart a_imag a_e) T cat loc) = checkKN (.complexPart a_imag a_e) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_rhs a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.assign a_lhs a_rhs) T cat loc) = checkKN (.assign a_lhs a_rhs) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess a_lhs_ih a_rhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.compoundAssign a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess) T cat loc) = checkKN (.compoundAssign a_op a_kind a_lhs a_rhs a_computeType a_toCompute a_fromCompute a_fenvAccess) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.ptrCompoundAssign a_lhs a_idx a_elemSize a_subtract) T cat loc) = checkKN (.ptrCompoundAssign a_lhs a_idx a_elemSize a_subtract) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_ptr a_elemSize a_fromCompute a_lhs_ih a_ptr_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.intPtrAddAssign a_lhs a_ptr a_elemSize a_fromCompute) T cat loc) = checkKN (.intPtrAddAssign a_lhs a_ptr a_elemSize a_fromCompute) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess a_lhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.incDec a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess) T cat loc) = checkKN (.incDec a_pre a_inc a_lhs a_kind a_computeType a_fenvAccess) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.ptrIncDec a_pre a_inc a_lhs a_elemSize) T cat loc) = checkKN (.ptrIncDec a_pre a_inc a_lhs a_elemSize) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lhs a_idx a_elemSize a_subtract a_lhs_ih a_idx_ih a_elemSize_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vmPtrCompoundAssign a_lhs a_idx a_elemSize a_subtract) T cat loc) = checkKN (.vmPtrCompoundAssign a_lhs a_idx a_elemSize a_subtract) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_pre a_inc a_lhs a_elemSize a_lhs_ih a_elemSize_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vmPtrIncDec a_pre a_inc a_lhs a_elemSize) T cat loc) = checkKN (.vmPtrIncDec a_pre a_inc a_lhs a_elemSize) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_fn a_args a_fnType a_generated a_fn_ih a_args_ih => by
      obtain ⟨a_args⟩ := a_args; intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.call a_fn ⟨a_args⟩ a_fnType a_generated) T cat loc) = checkKN (.call a_fn ⟨a_args⟩ a_fnType a_generated) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_b a_args a_name a_fenvAccess a_args_ih => by
      obtain ⟨a_args⟩ := a_args; intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.builtin a_b ⟨a_args⟩ a_name a_fenvAccess) T cat loc) = checkKN (.builtin a_b ⟨a_args⟩ a_name a_fenvAccess) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C => by cases a_b <;> first | exact h1 C | rfl⟩)
    (fun a_ap a_ap_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.vaArg a_ap) T cat loc) = checkKN (.vaArg a_ap) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_name a_init a_init_ih => by
      obtain ⟨a_init⟩ := a_init; intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.compoundLit a_name ⟨a_init⟩) T cat loc) = checkKN (.compoundLit a_name ⟨a_init⟩) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_locals a_body a_value a_body_ih a_value_ih => by
      obtain ⟨a_body⟩ := a_body; intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.stmtExpr a_locals ⟨a_body⟩ a_value) T cat loc) = checkKN (.stmtExpr a_locals ⟨a_body⟩ a_value) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_obj a_order a_buffer a_obj_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicLoad a_obj a_order a_buffer) T cat loc) = checkKN (.atomicLoad a_obj a_order a_buffer) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicStore a_obj a_val a_order a_buffer) T cat loc) = checkKN (.atomicStore a_obj a_val a_order a_buffer) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_obj a_val a_order a_buffer a_obj_ih a_val_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicExchange a_obj a_val a_order a_buffer) T cat loc) = checkKN (.atomicExchange a_obj a_val a_order a_buffer) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_op a_obj a_val a_fetchOld a_order a_obj_ih a_val_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicRMW a_op a_obj a_val a_fetchOld a_order) T cat loc) = checkKN (.atomicRMW a_op a_obj a_val a_fetchOld a_order) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack a_obj_ih a_expected_ih a_desired_ih => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicCompareExchange a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack) T cat loc) = checkKN (.atomicCompareExchange a_obj a_expected a_desired a_weak a_success a_failure a_buffer a_writeBack) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_order => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicFence a_order) T cat loc) = checkKN (.atomicFence a_order) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_order => by
      intro T cat loc
      have h1 : ∀ C, checkExpr C (.mk (.atomicSignalFence a_order) T cat loc) = checkKN (.atomicSignalFence a_order) C false T cat loc := by
        intro C; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_path a_value a_value_ih => by intro C O loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_path => by intro C O loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_path a_units a_count => by intro C O loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl)
    (fun a_e a_e_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.expr a_e) = checkKS (.expr a_e) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_name a_steps a_steps_ih => by
      obtain ⟨a_steps⟩ := a_steps; have h1 : ∀ C loc, checkStmt C loc (.init a_name ⟨a_steps⟩) = checkKS (.init a_name ⟨a_steps⟩) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_locals a_body a_body_ih => by
      obtain ⟨a_body⟩ := a_body; have h1 : ∀ C loc, checkStmt C loc (.block a_locals ⟨a_body⟩) = checkKS (.block a_locals ⟨a_body⟩) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_c a_t a_e a_c_ih a_t_ih a_e_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.ite a_c a_t a_e) = checkKS (.ite a_c a_t a_e) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_c a_body a_c_ih a_body_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.while a_c a_body) = checkKS (.while a_c a_body) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_body a_c a_body_ih a_c_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.doWhile a_body a_c) = checkKS (.doWhile a_body a_c) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_cond a_step a_body a_init a_cond_ih a_step_ih a_body_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.for a_cond a_step a_body a_init) = checkKS (.for a_cond a_step a_body a_init) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_body a_e_ih a_body_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.switch a_e a_body) = checkKS (.switch a_e a_body) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_lo a_hi a_s a_s_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.case a_lo a_hi a_s) = checkKS (.case a_lo a_hi a_s) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_s a_s_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.default a_s) = checkKS (.default a_s) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_name a_s a_s_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.label a_name a_s) = checkKS (.label a_name a_s) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_name => by
      have h1 : ∀ C loc, checkStmt C loc (.goto a_name) = checkKS (.goto a_name) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_target a_target_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.computedGoto a_target) = checkKS (.computedGoto a_target) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (by
      have h1 : ∀ C loc, checkStmt C loc .break = checkKS .break C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (by
      have h1 : ∀ C loc, checkStmt C loc .continue = checkKS .continue C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_e a_e_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.ret a_e) = checkKS (.ret a_e) C false loc := by
        intro C loc; cases a_e <;> (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (by
      have h1 : ∀ C loc, checkStmt C loc .null = checkKS .null C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_bound a_size a_size_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.vlaBound a_bound a_size) = checkKS (.vlaBound a_bound a_size) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    (fun a_name a_size a_align a_size_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.vlaAlloc a_name a_size a_align) = checkKS (.vlaAlloc a_name a_size a_align) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    (fun a_names => by
      have h1 : ∀ C loc, checkStmt C loc (.vlaFree a_names) = checkKS (.vlaFree a_names) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_names a_jump a_jump_ih => by
      have h1 : ∀ C loc, checkStmt C loc (.vlaExit a_names a_jump) = checkKS (.vlaExit a_names a_jump) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_name => by
      have h1 : ∀ C loc, checkStmt C loc (.vmDecl a_name) = checkKS (.vmDecl a_name) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    (fun a_symbol a_type => by
      have h1 : ∀ C loc, checkStmt C loc (.vmStatic a_symbol a_type) = checkKS (.vmStatic a_symbol a_type) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, fun C loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    (fun a_info a_outputs a_inputs a_outputs_ih a_inputs_ih => by
      obtain ⟨a_outputs⟩ := a_outputs; obtain ⟨a_inputs⟩ := a_inputs; have h1 : ∀ C loc, checkStmt C loc (.asm a_info ⟨a_outputs⟩ ⟨a_inputs⟩) = checkKS (.asm a_info ⟨a_outputs⟩ ⟨a_inputs⟩) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun a_directive => by
      have h1 : ∀ C loc, checkStmt C loc (.pragma a_directive) = checkKS (.pragma a_directive) C false loc := by
        intro C loc; (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl
      exact ⟨h1, h1⟩)
    (fun _ ih => ih)
    (fun _ ih => ih)
    (fun _ ih => ih)
    ⟨fun _ => rfl, fun _ => rfl⟩
    (fun a_val a_val_ih => ⟨fun C => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl, fun C => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    ⟨fun _ => rfl, fun _ => rfl⟩
    (fun a_head a_tail a_head_ih a_tail_ih => ⟨fun C => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl, fun C => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl⟩)
    (fun _ _ _ => rfl)
    (fun a_head a_tail a_head_ih a_tail_ih => fun C O loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl)
    (fun _ _ => rfl)
    (fun a_head a_tail a_head_ih a_tail_ih => fun C loc => by (try simp only [checkExpr, checkExprs, checkOptExpr, checkOptCond, checkStep, checkSteps, checkStmt, checkArgs_cons, checkStmts_cons, itemCheck] at *) <;> (try simp only [*]) <;> rfl)


/-- `checkStmt`, with the recursors (`checkStmtK_eq`). -/
noncomputable def checkStmtK (C : Ctx) (loc : SrcPos) (s : Stmt) : Check := checkKS s C false loc

theorem checkStmtK_eq (C : Ctx) (loc : SrcPos) (s : Stmt) : checkStmtK C loc s = checkStmt C loc s :=
  ((checkStmtK_spec s).1 C loc).symm

@[csimp] theorem checkStmtK_eq_spec : @checkStmtK = @checkStmt := by
  funext C loc s; exact checkStmtK_eq C loc s

/-! ## Declarations and programs -/

mutual
/-- Check the scalar expressions of a typed static initialiser, iterating
over its arrays in place (sound: `checkInit_sound`, for `scalarExprs`). -/
def checkInit (C : Ctx) : StaticInit → Check
  | .scalar e => checkExpr C e
  | .array xs => checkInits C xs 0
  | .struct xs => checkInits C xs 0
  | .union _ x => checkInit C x
  | _ => .ok ()
termination_by x => sizeOf x
decreasing_by init_decreasing
def checkInits (C : Ctx) (xs : Array StaticInit) (i : Nat) : Check :=
  if h : i < xs.size then do checkInit C xs[i]; checkInits C xs (i + 1) else .ok ()
termination_by sizeOf (xs.toList.drop i)
decreasing_by init_decreasing
end

mutual
/-- Whether `f` holds of every scalar expression of a typed static
initialiser, iterating over its arrays in place, as `checkInit` does
(sound: `allScalars_sound`, for `scalarExprs`), not building the list of
them: a sparse initialiser of a large array has an element for every
element of the array. -/
def allScalars (f : Expr → Bool) : StaticInit → Bool
  | .scalar e => f e
  | .array xs => allScalarsA f xs 0
  | .struct xs => allScalarsA f xs 0
  | .union _ x => allScalars f x
  | _ => true
termination_by x => sizeOf x
decreasing_by init_decreasing
def allScalarsA (f : Expr → Bool) (xs : Array StaticInit) (i : Nat) : Bool :=
  if h : i < xs.size then allScalars f xs[i] && allScalarsA f xs (i + 1) else true
termination_by sizeOf (xs.toList.drop i)
decreasing_by init_decreasing
end

mutual
/-- `checkInit`, and whether `f` holds of every scalar expression
(`allScalars`), in one walk over the initialiser (`checkInitW_eq`): a
sparse initialiser of a large array has an element for every element of
the array. -/
def checkInitW (C : Ctx) (f : Expr → Bool) : StaticInit → Except CheckError Bool
  | .scalar e => do checkExpr C e; pure (f e)
  | .array xs => checkInitsW C f xs 0 true
  | .struct xs => checkInitsW C f xs 0 true
  | .union _ x => checkInitW C f x
  | _ => pure true
termination_by x => sizeOf x
decreasing_by init_decreasing
/-- `checkInitW` of the elements of `xs` from `i`, `acc` and'ed with
whether `f` holds of their scalars (a loop). -/
def checkInitsW (C : Ctx) (f : Expr → Bool) (xs : Array StaticInit) (i : Nat) (acc : Bool) :
    Except CheckError Bool :=
  if h : i < xs.size then do
    let a ← checkInitW C f xs[i]
    checkInitsW C f xs (i + 1) (acc && a)
  else pure acc
termination_by sizeOf (xs.toList.drop i)
decreasing_by init_decreasing
end

theorem checkInitW_eq (C : Ctx) (f : Expr → Bool) :
    (∀ x, checkInitW C f x = (checkInit C x).map fun _ => allScalars f x) ∧
    (∀ xs i acc, checkInitsW C f xs i acc =
      (checkInits C xs i).map fun _ => acc && allScalarsA f xs i) := by
  apply checkInitW.mutual_induct
    (fun x => checkInitW C f x = (checkInit C x).map fun _ => allScalars f x)
    (fun xs i acc => checkInitsW C f xs i acc =
      (checkInits C xs i).map fun _ => acc && allScalarsA f xs i)
  · intro e
    rw [checkInitW, checkInit, allScalars]
    cases checkExpr C e <;> rfl
  · intro xs ih
    rw [checkInitW, checkInit, allScalars, ih, Bool.true_and]
  · intro xs ih
    rw [checkInitW, checkInit, allScalars, ih, Bool.true_and]
  · intro i x ih
    rw [checkInitW, checkInit, allScalars, ih]
  · intro x h1 h2 h3 h4
    cases x <;> first
      | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)
      | exact absurd rfl (h4 _ _)
      | (rw [checkInitW, checkInit, allScalars] <;> first | rfl | (intros; contradiction))
  · intro xs i acc hi ih1 ih2
    rw [checkInitsW, checkInits, allScalarsA]
    simp only [hi, ↓reduceDIte, ih1]
    cases checkInit C xs[i] with
    | error => rfl
    | ok u =>
      show checkInitsW C f xs (i + 1) (acc && allScalars f xs[i]) = _
      rw [ih2]
      cases checkInits C xs (i + 1) <;> simp [Except.map, bind, Except.bind, Bool.and_assoc]
  · intro xs i acc hi
    rw [checkInitsW, checkInits, allScalarsA]
    simp [hi, Except.map, pure, Except.pure]

/-- `scalarAddrsOK`, with `weak` in place of `weakUndefined p` in the
pointer constant's evaluation too (`ptrValW`, `scalarAddrsOKW_eq`). -/
def scalarAddrsOKW (t : Target) (p : Program) (tls weak : String → Bool) (e : Expr) : Bool :=
  !(e.namesGlobal tls) &&
  match e.node with
  | .conv .toBool a _ _ _ =>
    match ptrValW t p weak true addrFuel a with
    | some (.addr s _) => !(weak s)
    | _ => true
  | _ => true

theorem scalarAddrsOKW_eq (t : Target) (p : Program) (tls : String → Bool) (e : Expr) :
    scalarAddrsOKW t p tls (weakUndefined p) e = scalarAddrsOK t p tls (weakUndefined p) e := by
  simp only [scalarAddrsOKW, scalarAddrsOK, (ptrValW_weakUndefined t p).2]
  rfl

/-- `addrNotThreadLocal`, given the thread-local symbols (computed once per
program). -/
def addrOK (tls : List String) : DataItem → Bool
  | .addr s _ => !(tls.contains s)
  | _ => true

def checkGlobal (C : Ctx) (tls : List String) (tlsSet weak : KSet) (tys : TypeMemo.Cache (tyDag C.env.target C.env.prog))
    (vms : TypeMemo.Cache TypeMemo.vmDag) (g : GlobalVar) : Check := do
  let t := C.env.target
  let p := C.env.prog
  req (tyOKQ tys g.type) g.loc s!"object '{g.name}': its type refers to a missing composite or enum, or has a malformed atomic type"
  req (!g.init.isSome || decide (g.status = .definition)) g.loc
    s!"object '{g.name}': an initialiser on a non-definition"
  req (decide (g.status = .declaration) || isCompleteObj t p g.type.ty) g.loc
    s!"object '{g.name}': a definition of incomplete type (6.7p7)"
  req (!g.tlsModel.isSome || g.threadLocal) g.loc
    s!"object '{g.name}': a TLS model on an object that is not thread-local"
  req (!g.common || (decide (g.status = .tentative) && decide (g.linkage = .external) &&
      !g.threadLocal && !g.attrs.weak && g.attrs.sectionName.isNone)) g.loc
    s!"object '{g.name}': a common symbol that is not an external tentative definition, or is thread-local, weak or in a named section"
  req (!g.nocommon || (!g.common && decide (g.status = .tentative) && decide (g.linkage = .external) &&
      !g.threadLocal && !g.attrs.weak && g.attrs.sectionName.isNone)) g.loc
    s!"object '{g.name}': nocommon on a common symbol, or on an object that is not an external tentative definition, or is thread-local, weak or in a named section"
  req (!isVMTyQ vms g.type || (decide (g.linkage = .none) && !isVLATy g.type.ty &&
      (typeBounds g.type.ty).isEmpty)) g.loc
    s!"object '{g.name}': a variably modified type with static storage or linkage (6.7.6.2p2)"
  match g.init with
  | some gi => do
    req (globalInitAgreesB t p weak.contains g.type gi) g.loc
      s!"object '{g.name}': the flattened initialiser does not cover the object or disagrees with the typed one"
    let addrsOK ← checkInitW C (fun e => scalarAddrsOKW t p tlsSet.contains weak.contains e && staticLabelsOK p g e)
      gi.typed
    req (gi.flat.toList.all (addrOK tls)) g.loc
      s!"object '{g.name}': the initialiser takes the address of a thread-local object, which is not an address constant (6.6p9)"
    req addrsOK g.loc
      s!"object '{g.name}': the initialiser names a thread-local object (6.6p9), converts the address of an undefined weak symbol to _Bool, or takes the address of a label other than one of the function definition that declares it"
  | none => .ok ()

/-- Whether a parameter has a variable outermost bound, which
`outerBoundOK` looks up in the bounds the entry sets. -/
def hasVarOuter (pa : Param) : Bool :=
  match pa.outerBound with
  | some { len := .variable _, .. } => true
  | _ => false

/-- The bounds the entry of a definition sets (`bodyEntryBounds`) when a
parameter has a variable outermost bound, and none otherwise, where no
parameter looks them up: so a definition without one does not scan its
body (the review of the fix for issue #151). -/
def entryBoundsIf (b : FunctionBody) : List String :=
  if b.params.any hasVarOuter then bodyEntryBounds (b.params.toList.map (·.var.name)) b.body else []

theorem outerBoundOK_entryBoundsIf (t : Target) (p : Program) (b : FunctionBody) {pa : Param}
    (hm : pa ∈ b.params.toList) :
    outerBoundOK t p (entryBoundsIf b) pa =
      outerBoundOK t p (bodyEntryBounds (b.params.toList.map (·.var.name)) b.body) pa := by
  unfold entryBoundsIf
  split
  · rfl
  · next h =>
    have hpa : hasVarOuter pa = false := by
      cases e : hasVarOuter pa
      · rfl
      · exact absurd (Array.any_eq_true'.2 ⟨pa, by simpa using hm, e⟩) h
    unfold hasVarOuter at hpa
    rcases ho : pa.outerBound with _ | ⟨len, _⟩
    · simp [outerBoundOK, ho]
    · rw [ho] at hpa
      cases len <;> simp_all [outerBoundOK]

/-- Decide `ParamsOK` (sound: `paramsOKB_sound`), deciding `tyOK` through
the function's memo `S` (`Ctx.tys`, without adding to it), and computing
the bounds the entry sets once, not once per parameter (both made it
quadratic in the parameters, issue #151), and only when a parameter looks
them up (`entryBoundsIf`). -/
def paramsOKB (t : Target) (p : Program) (S : TypeMemo.Cache (tyDag t p)) (f : FunctionDecl)
    (b : FunctionBody) : Bool :=
  let entry := entryBoundsIf b
  (!f.type.prototyped || (b.params.size == f.type.params.length &&
    (b.params.toList.zip f.type.params).all fun pq => compatB t p pq.1.incoming.ty pq.2.ty)) &&
  b.params.toList.all fun pa =>
    tyOKE S S pa.incoming &&
    decide (pa.incoming.ty.erase =
      (if b.knr then knrPromote t p pa.var.type.ty else pa.var.type.ty).erase) &&
    outerBoundOK t p entry pa

/-- The memo of `tyOK` (`Ctx.tys`) of a function: the nodes of its type and
of its objects' types, from the memo `S` of its type. -/
def localTypes {t : Target} {p : Program} (S : TypeMemo.Cache (tyDag t p)) (vars : List LocalVar) :
    TypeMemo.Cache (tyDag t p) :=
  vars.foldl (fun S v =>
    -- (A short chain is decided directly, `tyOKE`: not added.)
    if tyOKChain t p 16 v.type.ty != .out then S
    else (TypeMemo.askWith (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S v.type.ty).1.2) S

/-- The memo of `isVMTy` (`Ctx.vms`) of a function: the nodes of its
objects' types. -/
def localVMTypes (vars : List LocalVar) : TypeMemo.Cache TypeMemo.vmDag :=
  vars.foldl (fun S v =>
    if isVMChain 16 v.type.ty != .out then S
    else (TypeMemo.askWith TypeMemo.vmDag vmDagSlow vmDagSlow_eq S v.type.ty).1.2) (TypeMemo.Cache.empty _)

/-- `tyOK t p c`, and the memo `S` with the nodes of `c` added in the
compiled code (`TypeMemo.ask`, through `@[csimp]`); the kernel, which
cannot reduce the memo, decides `tyOK` (issue #253). Any two results are
equal, the memo being a `Squash`. -/
def askTy (t : Target) (p : Program) (S : TypeMemo.Cache (tyDag t p)) (c : CType) :
    TypeMemo.Res (tyDag t p) c :=
  ⟨(tyOK t p c, S), (tyDag_holds t p c).symm⟩

/-- `askTy`, through the memo. -/
def askTyFast (t : Target) (p : Program) (S : TypeMemo.Cache (tyDag t p)) (c : CType) :
    TypeMemo.Res (tyDag t p) c :=
  TypeMemo.askWith (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S c

instance (D : TypeMemo.DagProp) (c : CType) : Subsingleton (TypeMemo.Res D c) :=
  ⟨fun ⟨⟨_, S⟩, h⟩ ⟨⟨_, S'⟩, h'⟩ => by
    simp only at h h'
    subst h; subst h'
    rw [Subsingleton.elim S S']⟩

@[simp] theorem askTy_eq (t : Target) (p : Program) (S : TypeMemo.Cache (tyDag t p)) (c : CType) :
    (askTy t p S c).1.1 = tyOK t p c := rfl

@[csimp] theorem askTy_eq_askTyFast : @askTy = @askTyFast := by
  funext t p S c
  exact Subsingleton.elim _ _

/-- `askTy`, with the nodes the memo `G` has (the program's, `Ctx.gtys`)
not walked and not added to `S` in the compiled code (`TypeMemo.ask2`): a
typedef of a type with many components, used by many functions' types, is
decided once, not once per function (issue #245). -/
def askTy2 (t : Target) (p : Program) (S _G : TypeMemo.Cache (tyDag t p)) (c : CType) :
    TypeMemo.Res (tyDag t p) c :=
  ⟨(tyOK t p c, S), (tyDag_holds t p c).symm⟩

/-- `askTy2`, through the memos. -/
def askTy2Fast (t : Target) (p : Program) (S G : TypeMemo.Cache (tyDag t p)) (c : CType) :
    TypeMemo.Res (tyDag t p) c :=
  TypeMemo.ask2With (tyDag t p) (tyDagSlow t p) (tyDagSlow_eq t p) S G c

@[simp] theorem askTy2_eq (t : Target) (p : Program) (S G : TypeMemo.Cache (tyDag t p)) (c : CType) :
    (askTy2 t p S G c).1.1 = tyOK t p c := rfl

@[csimp] theorem askTy2_eq_askTy2Fast : @askTy2 = @askTy2Fast := by
  funext t p S G c
  exact Subsingleton.elim _ _

def checkFunction (C0 : Ctx) (f : FunctionDecl) : Check := do
  let t := C0.env.target
  let p := C0.env.prog
  -- (Through a memo, `Ctx.tys`: a type shared by many parameters is
  -- decided once; and over the program's, `Ctx.gtys`: a typedef shared by
  -- many functions' types is decided once, issue #245.)
  let fty := askTy2 t p (TypeMemo.Cache.empty _) C0.gtys (.function f.type)
  req fty.1.1 f.loc
    s!"function '{f.name}': its type refers to a missing composite or enum, or has a malformed atomic type"
  req (!f.body.isSome || decide (f.definition ≠ .none)) f.loc
    s!"function '{f.name}': a body without a definition"
  match f.body with
  | none => .ok ()
  | some b => do
    let Γ := Env.ofFunction t p f b
    req ((insertFresh {} (Γ.vars.map (·.name))).isSome) f.loc
      s!"function '{f.name}': two automatic objects with the same name"
    let tys := localTypes fty.1.2 Γ.vars
    req (Γ.vars.all fun v => tyOKE tys tys v.type && (isCompleteObj t p v.type.ty || isVLATy v.type.ty)) f.loc
      s!"function '{f.name}': an automatic object of incomplete type or with a dangling type reference"
    req (b.params.toList.all (·.var.asmRegister.isNone) && b.locals.toList.all (regVarOKB t p)) f.loc
      s!"function '{f.name}': a parameter with an asm register, or an explicit register variable of a type or register the target does not allow"
    req (paramsOKB t p tys f b) f.loc
      s!"function '{f.name}': the parameters do not agree with the function type (6.9.1)"
    req (isBlockStmt b.body) f.loc s!"function '{f.name}': the body is not a block"
    req (forInitsK b.body) f.loc
      s!"function '{f.name}': a for statement with a first clause that does not end its block, or a malformed first clause"
    req (bufferFormsK b.body) f.loc
      s!"function '{f.name}': a buffer form of an atomic operation whose result is used other than as a copy to its buffer"
    let bb := bodyBindersK b.body
    req (insertFresh {} bb.1).isSome f.loc
      s!"function '{f.name}': a local bound by two blocks or statement expressions"
    req (insertFresh {} bb.2).isSome f.loc
      s!"function '{f.name}': duplicate label (6.8.1p3)"
    match insertFresh KSet.emptyTree Γ.scope, insertFresh {} (Γ.labels.map Prod.fst) with
    | some sc, some ls =>
      checkStmtK { env := Γ, syms := C0.syms, shared := C0.shared, consts := C0.consts, vars := buildVars Γ.vars, scope := sc, labels := ls,
                   labelLive := Γ.labels.foldl (fun m x => m.insert x.1 x.2) {},
                   fnName := f.name, tys, vms := localVMTypes Γ.vars, gtys := C0.gtys, gvms := C0.gvms }
        f.loc b.body
    | some _, none => failAt f.loc s!"function '{f.name}': duplicate label (6.8.1p3)"
    | none, _ => failAt f.loc s!"function '{f.name}': duplicate parameter name"

/-- Decide `CompositeWF` over the members in place (`compositeWFB_sound`). -/
def compositeWFB (t : Target) (p : Program) (C : Composite) : Bool :=
  C.members.all (fun m => decide (tyOK t p m.type.ty = true ∧ (C.complete = true → MemberWF t p C m))) &&
    decide (TransparentWF t p C)

/-- Decide `EnumWF` over the enumerators in place. -/
def enumWFB (t : Target) (e : EnumInfo) : Bool :=
  e.enumerators.all fun ev => decide (Representable t e.compatible ev.2)

/-- Decide `StringWF` over the code units in place, with the bound computed
once. -/
def stringWFB (t : Target) (s : StringData) : Bool :=
  let b := 2 ^ t.intWidth s.elem
  -- (Over the list: the kernel reduces `Array.all` by indexing, in time
  -- quadratic in the length. The compiled code walks the array, without
  -- copying it: `stringWFBFast`.)
  s.units.toList.all fun u => decide (u < b)

/-- `stringWFB`, for the compiled code: over the array itself. -/
def stringWFBFast (t : Target) (s : StringData) : Bool :=
  let b := 2 ^ t.intWidth s.elem
  s.units.all fun u => decide (u < b)

@[csimp] theorem stringWFB_eq_fast : @stringWFB = @stringWFBFast := by
  funext t s; simp only [stringWFB, stringWFBFast, Array.all_toList]

/-- Decide `WellTyped.vmStatics`, collecting the `vmStatic` statements only
when there is an object of variably modified type. -/
def vmStaticsOK (p : Program) (vms : TypeMemo.Cache TypeMemo.vmDag) : Bool :=
  !p.globals.any (fun g => isVMTyQ vms g.type) ||
  let vs := programVMStatics p
  p.globals.all fun g => !isVMTyQ vms g.type || vs.count g.symbol == 1

/-! ## Programs

`checkWellTyped` is the facts about the program as a whole
(`checkProgramPre`, `checkSharedNames`, `checkProgramPost`) and the check
of each object and function, in `programCtx`; `LeanCFrontend.Check.Parts`
decides each part on its own, for proofs by reduction in many small steps
(issue #269). -/

/-- The facts checked before the objects and functions: the target, the
symbols, the composites, enums and strings. -/
def checkProgramPre (t : Target) (p : Program) : Check := do
  req (decide (p.target = t.name)) none s!"the program is for target '{p.target}', not '{t.name}'"
  reqL (insertFresh {} (allSymbols p)).isSome none fun _ =>
    s!"two entities with the same symbol '{(firstDup {} (allSymbols p)).getD ""}'"
  forAllL (fun c => req (compositeWFB t p c) none
    s!"composite '{c.tag.getD "<anonymous>"}': a member does not agree with the layout table") p.composites.toList
  req (acyclicB p (compositeRanks p).rank) none
    "a composite contains itself by value (6.7.2.1p3)"
  forAllL (fun e => req (enumWFB t e) none
    s!"enum '{e.tag.getD "<anonymous>"}': an enumerator is not representable in the compatible type") p.enums.toList
  forAllL (fun s => req (stringWFB t s) none
    s!"string literal '{s.symbol}': a code unit does not fit the element type") p.strings.toList

/-- The other names of the symbols (`Program.sharedGlobals`,
`Program.sharedFunctions`) are distinct. -/
def checkSharedNames (p : Program) : Check :=
  let names := p.sharedGlobals.toList.map (·.name) ++ p.sharedFunctions.toList.map (·.name)
  reqL (insertFresh {} names).isSome none fun _ =>
    s!"two other names of symbols are both '{(firstDup {} names).getD ""}'"

/-- The facts checked after the objects and functions, given the memos of
the program's types (`globalTypes`, `nonVMTypes`, which any memo may
stand for). -/
def checkProgramPost (t : Target) (p : Program) (tys : TypeMemo.Cache (tyDag t p))
    (vms : TypeMemo.Cache TypeMemo.vmDag) : Check := do
  forAllL (fun g => req (sharedGlobalOK p g) g.loc
    s!"'{g.name}' (another name of the symbol '{g.symbol}'): no object has the symbol, it is not a declaration only, or its name is an entry's") p.sharedGlobals.toList
  forAllL (fun f => req (sharedFunctionOK p f) f.loc
    s!"'{f.name}' (another name of the symbol '{f.symbol}'): no function has the symbol, it defines the symbol, or its name is an entry's") p.sharedFunctions.toList
  forAllL (fun td => req (tyOKQ tys td.2) none
    s!"typedef '{td.1}': its type refers to a missing composite or enum") p.typedefs.toList
  req (vmStaticsOK p vms) none
    "an object of variably modified type is not declared by exactly one vmStatic statement"
  forAllL (fun a => req (asmBytesOK a.template a.bytes) a.loc
    "file-scope asm: templateHex is UTF-8 or does not decode to the template") p.fileAsms.toList

/-- The context the program's objects and functions are checked in. -/
def programCtx (t : Target) (p : Program) (tys : TypeMemo.Cache (tyDag t p))
    (vms : TypeMemo.Cache TypeMemo.vmDag) : Ctx :=
  { env := Env.global t p, syms := buildSyms p, shared := buildShared p, consts := constTable p,
    gtys := tys, gvms := vms }

/-- Decide `WellTyped t p`. -/
def checkWellTyped (t : Target) (p : Program) : Except CheckError Unit := do
  checkProgramPre t p
  let tys := globalTypes t p
  let vms := nonVMTypes p
  let C0 := programCtx t p tys vms
  let tls := threadLocalSymbols p
  -- (Sets, so that each initialiser's check takes constant time per
  -- symbol, whatever the number of thread-local and weak symbols.)
  let tlsSet := KSet.ofList tls
  let weak := KSet.ofList (weakUndefinedSymbols p)
  forAllL (checkGlobal C0 tls tlsSet weak tys vms) p.globals.toList
  forAllL (checkFunction C0) p.functions.toList
  -- The other names of the symbols: distinct, and their types, and the
  -- bodies of inline definitions, are checked as the entries' are.
  checkSharedNames p
  forAllL (checkGlobal C0 tls tlsSet weak tys vms) p.sharedGlobals.toList
  forAllL (checkFunction C0) p.sharedFunctions.toList
  checkProgramPost t p tys vms

end LeanCFrontend.Check
