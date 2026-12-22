/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Basic
import LeanCFrontend.Elab.StaticInit

/-!
# The bytes a flattened initialiser denotes

A flattened static initialiser (`GlobalInit.flat`, `docs/AST.md`) is a list
of `DataItem`s. `denote` gives the bytes it stands for: the interpreter
lays out every object with static storage duration from exactly these bytes
(`Interp.setup`). An address item stands for the eight fragments of a
pointer, given by `addr` (the interpreter resolves each symbol to its
allocation), and a label address item for those of the label's, given by
`label`.

PLAN.md, *Proofs: Initialiser coverage*: merging zero runs preserves the
bytes that the flattened initialiser denotes and its total size. The
elaborator merges a zero run into a preceding one with
`Elab.pushZeros`; `denote_pushZeros` and `flatSize_pushZeros` show that the
result denotes the same bytes, and has the same size, as appending the run
unmerged, namely the bytes before followed by `n` zero bytes.
`length_denote` shows that the size counts the bytes denoted.
-/

namespace LeanCFrontend.Interp

open Ast
open Elab (pushZeros)

/-- The bytes of one item. -/
def itemBytes (addr : String → Int → List MByte) (label : String → String → List MByte) :
    DataItem → List MByte
  | .zeros n => List.replicate n (.lit 0)
  | .int w v => leBytesL v w
  | .float32 b => leBytesL b.toNat 4
  | .float64 b => leBytesL b.toNat 8
  | .float80 b => leBytesL b.toNat 16
  | .float128 b => leBytesL b.toNat 16
  | .addr sym off => addr sym off
  | .labelAddr f l => label f l

/-- The bytes a flattened initialiser denotes. -/
def denote (addr : String → Int → List MByte) (label : String → String → List MByte)
    (items : List DataItem) : List MByte :=
  items.flatMap (itemBytes addr label)

/-- The size of one item, in bytes (an address is a pointer of 8 bytes). -/
def itemSize : DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ => 16
  | .float128 _ => 16
  | .addr .. | .labelAddr .. => 8

/-- The total size of a flattened initialiser. -/
def flatSize (items : List DataItem) : Nat := (items.map itemSize).sum

theorem denote_append (addr : String → Int → List MByte) (label : String → String → List MByte)
    (a b : List DataItem) : denote addr label (a ++ b) = denote addr label a ++ denote addr label b := by
  simp [denote, List.flatMap_append]

theorem flatSize_append (a b : List DataItem) : flatSize (a ++ b) = flatSize a + flatSize b := by
  simp [flatSize, List.sum_append]

/-- An array whose last element is `x` is its `pop` followed by `x`. -/
theorem toList_of_back? {α} {xs : Array α} {x : α} (h : xs.back? = some x) :
    xs.toList = xs.pop.toList ++ [x] := by
  obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp h
  simp

/-- `pushZeros` appends the run unmerged or merges it into the last item. -/
theorem pushZeros_cases (out : Array DataItem) (n : Nat) :
    (pushZeros out n).toList = out.toList ++ [.zeros n] ∨
    (n = 0 ∧ (pushZeros out n).toList = out.toList) ∨
    ∃ m, out.toList = out.pop.toList ++ [.zeros m] ∧
      (pushZeros out n).toList = out.pop.toList ++ [.zeros (m + n)] := by
  unfold pushZeros
  by_cases hn : n = 0
  · subst hn; exact .inr (.inl ⟨rfl, by simp⟩)
  · simp only [beq_iff_eq, hn, ite_false]
    split
    · next m h => exact .inr (.inr ⟨m, toList_of_back? h, by simp⟩)
    · exact .inl (by simp)

/-- Merging a zero run preserves the bytes denoted: the result denotes the
bytes before followed by `n` zero bytes, as appending the run unmerged
does. -/
theorem denote_pushZeros (addr : String → Int → List MByte) (label : String → String → List MByte)
    (out : Array DataItem) (n : Nat) :
    denote addr label (pushZeros out n).toList = denote addr label out.toList ++ List.replicate n (.lit 0) := by
  rcases pushZeros_cases out n with h | ⟨h0, h⟩ | ⟨m, hout, h⟩
  · rw [h, denote_append]; simp [denote, itemBytes]
  · rw [h, h0]; simp
  · rw [h, hout, denote_append, denote_append, List.append_assoc]
    simp [denote, itemBytes, List.replicate_append_replicate]

/-- Merging a zero run preserves the total size. -/
theorem flatSize_pushZeros (out : Array DataItem) (n : Nat) :
    flatSize (pushZeros out n).toList = flatSize out.toList + n := by
  rcases pushZeros_cases out n with h | ⟨h0, h⟩ | ⟨m, hout, h⟩
  · rw [h, flatSize_append]; simp [flatSize, itemSize]
  · rw [h, h0]; simp
  · rw [h, hout, flatSize_append, flatSize_append]
    simp [flatSize, itemSize]; omega

/-- The same, stated against appending the run unmerged. -/
theorem pushZeros_preserves (addr : String → Int → List MByte) (label : String → String → List MByte)
    (out : Array DataItem) (n : Nat) :
    denote addr label (pushZeros out n).toList = denote addr label (out.push (.zeros n)).toList ∧
    flatSize (pushZeros out n).toList = flatSize (out.push (.zeros n)).toList := by
  refine ⟨?_, ?_⟩
  · rw [denote_pushZeros, Array.toList_push, denote_append]; simp [denote, itemBytes]
  · rw [flatSize_pushZeros, Array.toList_push, flatSize_append]; simp [flatSize, itemSize]

theorem length_leBytesL (v n : Nat) : (leBytesL v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytesL, ih]

/-- The size counts the bytes denoted, when each address stands for eight
bytes. -/
theorem length_denote (addr : String → Int → List MByte) (label : String → String → List MByte)
    (h : ∀ s o, (addr s o).length = 8) (hl : ∀ f l, (label f l).length = 8)
    (items : List DataItem) : (denote addr label items).length = flatSize items := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have : (itemBytes addr label it).length = itemSize it := by
      cases it <;> simp [itemBytes, itemSize, length_leBytesL, h, hl]
    simp only [denote, List.flatMap_cons, List.length_append] at ih ⊢
    rw [this, ih]; simp [flatSize, itemSize]

end LeanCFrontend.Interp
