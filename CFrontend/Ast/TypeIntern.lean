/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Ast.Types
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

namespace CFrontend.Ast.TypeIntern

open CFrontend.Ast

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

/-- How many parameters of a function type `hashQ` looks at. -/
def hashParams : Nat := 8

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
        -- The first `hashParams` parameters, so that the cost stays bounded.
        let hp := (ps.take hashParams).foldl (fun h a => mixHash h (hashQ d a)) (hash ps.length)
        mixHash 31 (mixHash (hashQ d r) (mixHash hp (mixHash (hash v) (hash p))))
      | .composite i => mixHash 37 (hash i)
      | .nullptr => 41
      | .atomic b s a => mixHash 43 (mixHash (hashQ d (.ofType b)) (mixHash (hash s) (hash a)))
    mixHash ht (mixHash (hash q) (hash w))

/-- A type as a hash map key: `typeEq` and `hashQ 3`. -/
structure TypeKey where
  q : QualType

instance : BEq TypeKey := ⟨fun a b => typeEq a.q b.q⟩
instance : Hashable TypeKey := ⟨fun a => hashQ 3 a.q⟩

end CFrontend.Ast.TypeIntern
