/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# String operations that the kernel computes quickly

The kernel evaluates `String.toByteArray` of a string literal, and
`ByteArray.size` and `ByteArray.getAsNat!` of the byte array literal that
gives, natively; the `Nat` operations on the bytes are GMP's. The
`DecidableEq` and `Ord` of `String` instead unfold to lists of `UInt8`
(about a millisecond to compare two names of 25 bytes, and `Std.TreeSet`
of 2000 names exhausts 32 GB). So the checker's string comparisons in the
kernel go through the bytes by index, as one number per string (`strKey`,
which the kernel computes once per string literal; `strEqK`; and a hash
of a few of its bytes, `strHashK`),
and the compiled code uses the native ones through `@[csimp]` (issue
#269).
-/

namespace LeanCFrontend

theorem byteArray_eq_of_getAsNat! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ j, j < a.size → a.getAsNat! j = b.getAsNat! j) : a = b := by
  obtain ⟨⟨la⟩⟩ := a
  obtain ⟨⟨lb⟩⟩ := b
  simp only [ByteArray.size, Array.size] at hs
  congr
  apply List.ext_getElem hs
  intro j h1 h2
  have := h j (by simpa [ByteArray.size] using h1)
  rw [ByteArray.getAsNat!_eq_getElem (by simpa [ByteArray.size] using h1),
    ByteArray.getAsNat!_eq_getElem (by simpa [ByteArray.size, hs] using h1)] at this
  exact UInt8.toNat_inj.1 (by simpa [ByteArray.getElem_eq_getElem_data] using this)

/-- The bytes `i, i+1, ..., i+n-1` of `a` as a number in base 256, the
first lowest, above a leading 1 (so that it determines them,
`keyFrom_eq`). -/
def keyFrom (a : ByteArray) (n i : Nat) : Nat :=
  -- (`Nat.rec` itself: the kernel reduces it in a fifth of the time of
  -- the structural recursion the equation compiler gives; and `Nat.add`
  -- and `Nat.mul` themselves, which the kernel computes, rather than `+`
  -- and `*`, which it first unfolds through their instances: half the
  -- work per byte, issue #424.)
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun _ ih i => Nat.add (Nat.mul (ih (Nat.add i 1)) 256) (a.getAsNat! i)) n i

/-- A list of numbers in base 256, the first lowest, above a leading 1. -/
def keyL : List Nat → Nat
  | [] => 1
  | x :: l => keyL l * 256 + x

theorem keyFrom_eq (a : ByteArray) : ∀ n i, keyFrom a n i = keyL ((List.range' i n).map a.getAsNat!)
  | 0, _ => rfl
  | n + 1, i => by
    show keyFrom a n (i + 1) * 256 + a.getAsNat! i = _
    rw [keyFrom_eq a n (i + 1)]; rfl

theorem keyL_pos : ∀ l, 0 < keyL l
  | [] => by decide
  | x :: l => by have := keyL_pos l; simp only [keyL]; omega

theorem keyL_inj : ∀ (l l' : List Nat), (∀ x ∈ l, x < 256) → (∀ x ∈ l', x < 256) →
    keyL l = keyL l' → l = l'
  | [], [], _, _, _ => rfl
  | [], x :: l', _, _, h => by have := keyL_pos l'; simp only [keyL] at h; omega
  | x :: l, [], _, _, h => by have := keyL_pos l; simp only [keyL] at h; omega
  | x :: l, x' :: l', h1, h2, h => by
    simp only [keyL] at h
    have hx := h1 x (List.mem_cons_self ..)
    have hx' := h2 x' (List.mem_cons_self ..)
    have e1 : x = x' := by omega
    have e2 : keyL l = keyL l' := by omega
    rw [e1, keyL_inj l l' (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) e2]

theorem getAsNat!_lt (a : ByteArray) (i : Nat) : a.getAsNat! i < 256 := by
  rw [ByteArray.getAsNat!_eq]
  split
  · exact UInt8.toNat_lt _
  · decide

/-- The UTF-8 bytes of `s` as one number (`keyFrom`), which determines `s`
(`strKey_inj`). The kernel computes it once for each string literal (its
cache of reductions keeps it), and compares two of them in constant time
(GMP), where `String.decEq` walks lists of `UInt8`. -/
def strKey (s : String) : Nat :=
  let a := s.toByteArray
  keyFrom a a.size 0

theorem strKey_inj {s t : String} (h : strKey s = strKey t) : s = t := by
  simp only [strKey, keyFrom_eq] at h
  have h' := keyL_inj _ _ (by simp [getAsNat!_lt]) (by simp [getAsNat!_lt]) h
  have hs : s.toByteArray.size = t.toByteArray.size := by
    simpa using congrArg List.length h'
  apply String.toByteArray_inj.1
  apply byteArray_eq_of_getAsNat! hs
  intro j hj
  have := congrArg (fun l => l[j]?) h'
  have hj1 : j < s.utf8ByteSize := by simpa using hj
  have hj2 : j < t.utf8ByteSize := by simpa [hs] using hj
  simpa [List.getElem?_range', hj1, hj2] using this

/-- String equality through `strKey`, which the kernel computes quickly
(`strEqK_iff`). -/
def strEqK (s t : String) : Bool := Nat.beq (strKey s) (strKey t)

theorem strEqK_iff (s t : String) : strEqK s t = true ↔ s = t := by
  rw [strEqK, Nat.beq_eq]
  exact ⟨strKey_inj, fun h => h ▸ rfl⟩

theorem strEqK_eq (s t : String) : strEqK s t = (s == t) := by
  apply Bool.eq_iff_iff.2
  rw [strEqK_iff, beq_iff_eq]

/-- `strEqK` in the compiled code: the native comparison. -/
def strEqKFast (s t : String) : Bool := s == t

@[csimp] theorem strEqK_eq_fast : @strEqK = @strEqKFast := by
  funext s t; exact strEqK_eq s t

/-- `decide (s = t)` through `strEqK`. -/
@[inline] def decEqK (s t : String) : Decidable (s = t) := decidable_of_iff _ (strEqK_iff s t)

/-- The prime below 2^32 that `strHashK` reduces by. -/
def hashPrime : Nat := 4294967291

/-- A hash of `s` for the kernel's maps (`KMap`): its length in bytes and
seven of its bytes (the last four, and those a third, a half and two thirds
of the way along), modulo a prime near 2^32. The kernel computes it in a
fixed number of steps whatever the length, each a `Nat` operation it
computes natively (`ByteArray.size` and `ByteArray.getAsNat!` of the byte
array literal of a string literal, `Nat.add`, `Nat.mul`, `Nat.mod`), where
a hash of every byte costs a step per byte (issue #424: a symbol table of
1800 names cost the kernel 0.6 s, mostly in hashing). Two names with the
same hash share a bucket, which `strEqK` tells apart: the maps are right
whatever the hash. The empty name hashes to 0, without reading a byte
(the indices are within a name of one byte or more). -/
def strHashK (s : String) : Nat :=
  let a := s.toByteArray
  let n := a.size
  let m (h x : Nat) : Nat := Nat.add (Nat.mul h 257) x
  cond (Nat.beq n 0) 0 <|
  Nat.mod (m (m (m (m (m (m (m n (a.getAsNat! (Nat.sub n 1))) (a.getAsNat! (Nat.sub n 2)))
    (a.getAsNat! (Nat.sub n 3))) (a.getAsNat! (Nat.sub n 4))) (a.getAsNat! (Nat.div n 3)))
    (a.getAsNat! (Nat.div n 2))) (a.getAsNat! (Nat.div (Nat.mul n 2) 3))) hashPrime

end LeanCFrontend
