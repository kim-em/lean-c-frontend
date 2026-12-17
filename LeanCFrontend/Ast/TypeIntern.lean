/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Types
import Std.Data.HashMap

/-!
# Interning types

The elaborator shares the components of types: a typedef used twice in the
type it names is the same value twice. Such a type can be exponentially
larger as a tree than in memory (`typedef T0 (*T1)(T0); typedef T1
(*T2)(T1); ...`), so the derived `BEq` and `Hashable` of `QualType`, which
walk the tree, take exponential time on it. `TypeKey` is a key for hash
maps of types that takes linear time on shared types: its hash looks at
the first levels of the type only, and its equality takes a shortcut where
the two types are the same value in memory (`withPtrEq`), at every level
down to a bound (and is ordinary structural equality below it).
-/

namespace LeanCFrontend.Ast.TypeIntern

open LeanCFrontend.Ast

/-- Pointwise `f` on two lists of the same length. -/
def listEq (f : QualType → QualType → Bool) : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEq f as bs
  | _, _ => false

/-- Equality of two unqualified types, with `f` deciding the component types. -/
def shallowC (f : QualType → QualType → Bool) : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => decide (a = b)
  | .enum a, .enum b => decide (a = b)
  | .float a, .float b => decide (a = b)
  | .complex a, .complex b => decide (a = b)
  | .pointer a, .pointer b => f a b
  | .array a n, .array b m => f a b && decide (n = m)
  | .function (.mk r ps v p), .function (.mk r' ps' v' p') =>
    f r r' && listEq f ps ps' && decide (v = v') && decide (p = p')
  | .composite a, .composite b => decide (a = b)
  | .nullptr, .nullptr => true
  | .atomic a s x, .atomic b s' y => f (.ofType a) (.ofType b) && decide (s = s') && decide (x = y)
  | _, _ => false

/-- Equality of two types, with `f` deciding the component types. -/
def shallowQ (f : QualType → QualType → Bool) : QualType → QualType → Bool
  | .mk t q w, .mk t' q' w' => shallowC f t t' && decide (q = q') && decide (w = w')

theorem listEq_refl (f : QualType → QualType → Bool) (hf : ∀ a, f a a = true) :
    ∀ l, listEq f l l = true
  | [] => rfl
  | a :: as => by simp [listEq, hf, listEq_refl f hf as]

theorem shallowQ_refl (f : QualType → QualType → Bool) (hf : ∀ a, f a a = true) (a : QualType) :
    shallowQ f a a = true := by
  obtain ⟨t, q, w⟩ := a
  cases t <;> simp [shallowQ, shallowC, hf]
  case function fn => obtain ⟨r, ps, v, p⟩ := fn; simp [hf, listEq_refl f hf]

mutual
def eqC : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => decide (a = b)
  | .enum a, .enum b => decide (a = b)
  | .float a, .float b => decide (a = b)
  | .complex a, .complex b => decide (a = b)
  | .pointer a, .pointer b => eqQ a b
  | .array a n, .array b m => eqQ a b && decide (n = m)
  | .function f, .function g => eqF f g
  | .composite a, .composite b => decide (a = b)
  | .nullptr, .nullptr => true
  | .atomic a s x, .atomic b s' y => eqC a b && decide (s = s') && decide (x = y)
  | _, _ => false
termination_by structural t => t
def eqQ : QualType → QualType → Bool
  | .mk t q w, .mk t' q' w' => eqC t t' && decide (q = q') && decide (w = w')
termination_by structural a => a
def eqF : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' => eqQ r r' && eqL ps ps' && decide (v = v') && decide (p = p')
termination_by structural f => f
def eqL : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => eqQ a b && eqL as bs
  | _, _ => false
termination_by structural l => l
end

mutual
theorem eqC_refl : ∀ t : CType, eqC t t = true
  | .void => by simp [eqC]
  | .int _ => by simp [eqC]
  | .enum _ => by simp [eqC]
  | .float _ => by simp [eqC]
  | .complex _ => by simp [eqC]
  | .pointer a => by simp [eqC, eqQ_refl a]
  | .array a _ => by simp [eqC, eqQ_refl a]
  | .function f => by simp [eqC, eqF_refl f]
  | .composite _ => by simp [eqC]
  | .nullptr => by simp [eqC]
  | .atomic a _ _ => by simp [eqC, eqC_refl a]
theorem eqQ_refl : ∀ a : QualType, eqQ a a = true
  | .mk t _ _ => by simp [eqQ, eqC_refl t]
theorem eqF_refl : ∀ f : FunType, eqF f f = true
  | .mk r ps _ _ => by simp [eqF, eqQ_refl r, eqL_refl ps]
theorem eqL_refl : ∀ l : List QualType, eqL l l = true
  | [] => by simp [eqL]
  | a :: as => by simp [eqL, eqQ_refl a, eqL_refl as]
end

/-- One level of `eqPtr`: the pointer-equality shortcut, and otherwise
`shallowQ f`. -/
def ptrStep (f : QualType → QualType → Bool) (hf : ∀ a, f a a = true) (a b : QualType) : Bool :=
  withPtrEq a b (fun _ => shallowQ f a b) (fun h => h ▸ shallowQ_refl f hf a)

theorem ptrStep_refl (f : QualType → QualType → Bool) (hf : ∀ a, f a a = true) (a : QualType) :
    ptrStep f hf a a = true := by
  simp only [ptrStep, withPtrEq]; exact shallowQ_refl f hf a

/-- Type equality that takes a pointer-equality shortcut at the first `n`
levels of types, and is `eqQ` below them. Each level is built once, from
the one below. -/
def eqPtr : (n : Nat) → { f : QualType → QualType → Bool // ∀ a, f a a = true }
  | 0 => ⟨eqQ, eqQ_refl⟩
  | n + 1 =>
    let f := eqPtr n
    ⟨ptrStep f.1 f.2, ptrStep_refl f.1 f.2⟩

/-- The depth to which `typeEq` takes the pointer-equality shortcut. -/
def ptrDepth : Nat := 4096

/-- Type equality (including the typedef names types were written with),
with the pointer-equality shortcut (`eqPtr`). It is structural equality:
`typeEq_refl`, and `shallowQ` at every level. -/
def typeEqFn : { f : QualType → QualType → Bool // ∀ a, f a a = true } := eqPtr ptrDepth

def typeEq (a b : QualType) : Bool := typeEqFn.1 a b

theorem typeEq_refl (a : QualType) : typeEq a a = true := typeEqFn.2 a

theorem shallowC_refl (f : QualType → QualType → Bool) (hf : ∀ a, f a a = true) (t : CType) :
    shallowC f t t = true := by
  have := shallowQ_refl f hf (.mk t {} none)
  simp only [shallowQ, Bool.and_eq_true] at this
  exact this.1.1

/-- `typeEq` on unqualified types, with the pointer-equality shortcut at the
type itself too. -/
def typeEqC (a b : CType) : Bool :=
  withPtrEq a b (fun _ => shallowC typeEq a b) (fun h => h ▸ shallowC_refl typeEq typeEq_refl a)

theorem typeEqC_refl (a : CType) : typeEqC a a = true := by
  simp only [typeEqC, withPtrEq]; exact shallowC_refl typeEq typeEq_refl a

/-- How many parameters of a function type `hashQ` looks at. -/
def hashParams : Nat := 8

/-- The length of a list, or `n` when it has at least `n` elements: a
bounded amount of work. -/
def lengthUpTo {α : Type} : Nat → List α → Nat
  | 0, _ | _, [] => 0
  | n + 1, _ :: l => lengthUpTo n l + 1

/-- A hash of the first `d` levels of a type. -/
def hashQ : Nat → QualType → UInt64
  | 0, _ => 7
  | d + 1, .mk t q w =>
    let ht : UInt64 := match t with
      | .void => 11
      | .int k => mixHash 13 (hash k)
      | .enum i => mixHash 17 (hash i)
      | .float k => mixHash 19 (hash k)
      | .complex k => mixHash 47 (hash k)
      | .pointer a => mixHash 23 (hashQ d a)
      | .array a n => mixHash 29 (mixHash (hashQ d a) (hash n))
      | .function (.mk r ps v p) =>
        -- The first `hashParams` parameters, and their number up to one
        -- more, so that the cost stays bounded (not the whole length: a
        -- typedef of a function type with many parameters, used by many
        -- types, issue #245).
        let hp := (ps.take hashParams).foldl (fun h a => mixHash h (hashQ d a))
          (hash (lengthUpTo (hashParams + 1) ps))
        mixHash 31 (mixHash (hashQ d r) (mixHash hp (mixHash (hash v) (hash p))))
      | .composite i => mixHash 37 (hash i)
      | .nullptr => 41
      | .atomic b s a => mixHash 43 (mixHash (hashQ d (.ofType b)) (mixHash (hash s) (hash a)))
    mixHash ht (mixHash (hash q) (hash w))

/-! ### `typeEq` is equality

Besides being reflexive, `typeEq` holds only of equal types, so that a hash
set of `TypeKey`s is a set of types (`TypeKey`'s `LawfulBEq`). -/

theorem listEq_eq {f : QualType → QualType → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {l l' : List QualType}, listEq f l l' = true → l = l'
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listEq, Bool.and_eq_true] at h
    rw [hf a b h.1, listEq_eq hf h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listEq] at h

theorem shallowQ_eq {f : QualType → QualType → Bool} (hf : ∀ a b, f a b = true → a = b)
    {a b : QualType} (h : shallowQ f a b = true) : a = b := by
  obtain ⟨t, q, w⟩ := a
  obtain ⟨t', q', w'⟩ := b
  simp only [shallowQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h, rfl⟩, rfl⟩ := h
  congr 1
  cases t <;> cases t' <;> simp only [shallowC, Bool.and_eq_true, decide_eq_true_eq,
    reduceCtorEq] at h ⊢ <;> try simp_all
  case pointer.pointer => exact hf _ _ h
  case array.array => exact hf _ _ h.1
  case function.function f g =>
    obtain ⟨r, ps, v, pr⟩ := f
    obtain ⟨r', ps', v', pr'⟩ := g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩ := h
    rw [hf _ _ h1, listEq_eq hf h2]
  case atomic.atomic =>
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    have := hf _ _ h1
    simp only [QualType.ofType, QualType.mk.injEq] at this
    rw [this.1]

mutual
theorem eqC_eq : ∀ (a b : CType), eqC a b = true → a = b
  | .void, b, h | .nullptr, b, h => by cases b <;> simp_all [eqC]
  | .int _, b, h | .enum _, b, h | .float _, b, h | .complex _, b, h | .composite _, b, h => by
    cases b <;> simp_all [eqC]
  | .pointer x, b, h => by
    cases b <;> simp only [eqC, reduceCtorEq] at h ⊢
    rw [eqQ_eq _ _ h]
  | .array x _, b, h => by
    cases b <;> simp only [eqC, reduceCtorEq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [eqQ_eq _ _ h.1, h.2]
  | .function f, b, h => by
    cases b <;> simp only [eqC, reduceCtorEq] at h ⊢
    rw [eqF_eq _ _ h]
  | .atomic x _ _, b, h => by
    cases b <;> simp only [eqC, reduceCtorEq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [eqC_eq _ _ h.1.1, h.1.2, h.2]
termination_by structural a => a
theorem eqQ_eq : ∀ (a b : QualType), eqQ a b = true → a = b
  | .mk t q w, .mk t' q' w', h => by
    simp only [eqQ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eqC_eq _ _ h.1.1, h.1.2, h.2]
termination_by structural a => a
theorem eqF_eq : ∀ (a b : FunType), eqF a b = true → a = b
  | .mk r ps v p, .mk r' ps' v' p', h => by
    simp only [eqF, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eqQ_eq _ _ h.1.1.1, eqL_eq _ _ h.1.1.2, h.1.2, h.2]
termination_by structural a => a
theorem eqL_eq : ∀ (a b : List QualType), eqL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [eqQ_eq _ _ h.1, eqL_eq _ _ h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqL] at h
termination_by structural a => a
end

theorem eqPtr_eq : ∀ (n : Nat) (a b : QualType), (eqPtr n).1 a b = true → a = b
  | 0, a, b, h => eqQ_eq a b h
  | n + 1, a, b, h => by
    simp only [eqPtr, ptrStep, withPtrEq] at h
    exact shallowQ_eq (eqPtr_eq n) h

theorem typeEq_eq {a b : QualType} (h : typeEq a b = true) : a = b :=
  eqPtr_eq ptrDepth a b h

theorem typeEq_iff {a b : QualType} : typeEq a b = true ↔ a = b :=
  ⟨typeEq_eq, fun h => h ▸ typeEq_refl a⟩

theorem typeEqC_iff {a b : CType} : typeEqC a b = true ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ typeEqC_refl a⟩
  simp only [typeEqC, withPtrEq] at h
  have : shallowQ typeEq (.mk a {} none) (.mk b {} none) = true := by simp [shallowQ, h]
  have := shallowQ_eq (fun _ _ => typeEq_eq) this
  simpa using this

/-- A type as a hash map key: `typeEq` and `hashQ 3`. -/
structure TypeKey where
  q : QualType

instance : BEq TypeKey := ⟨fun a b => typeEq a.q b.q⟩
instance : Hashable TypeKey := ⟨fun a => hashQ 3 a.q⟩

instance : LawfulBEq TypeKey where
  eq_of_beq {a b} h := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    exact congrArg TypeKey.mk (typeEq_eq h)
  rfl {a} := typeEq_refl a.q

end LeanCFrontend.Ast.TypeIntern
