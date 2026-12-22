/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Std.Data.TreeMap.Lemmas
import LeanCFrontend.Util.KString

/-!
# Maps and sets of strings that the kernel reduces

`KMap β` and `KSet` are maps and sets of strings with three
representations (`KRep`): a binary search tree of buckets on a hash that
the kernel computes (`HTree`, `khash`), a `Std.HashMap` and a
`Std.TreeMap`. The kernel cannot
compute `String.hash` (opaque) or index a `Std.HashMap` (which depends on
the platform's word size, also opaque), so the maps it builds are trees;
the compiled code builds hash maps only (`KMap.empty` is `emptyFast`
there, through `@[csimp]`, and inserting keeps the representation). A
`KMap` is a quotient of the representations by their lookups, so the two
empty maps are equal. So `decide +kernel` can run the checker on a frozen
program (issue #253), the kernel comparing a key with the few keys of its
bucket rather than with every key, through `strEqK` (issue #269: the
kernel's `String.decEq` costs it up to a millisecond), and the compiled
checker's tables are the hash maps it had before.
-/

namespace LeanCFrontend

/-- The hash the kernel's maps find their buckets by (`strHashK`). -/
def khash (s : String) : Nat := strHashK s

/-- A digital search tree of buckets, by a hash (`khash`, below 2^32): a
node holds the bucket of one hash, and a search for another hash goes
down by its bits, the lowest first (`lo` for a 0, `hi` for a 1). The
entries of a bucket are newest first. A node `d` levels down has a hash
that agrees with the hashes of the path to it in their `d` lowest bits,
so the tree is at most 33 levels deep whatever the order of insertion,
about the logarithm of its size for hashes that look random, and a map of
a few names (the locals of a function) is a few nodes deep. -/
inductive HTree (β : Type) where
  | nil
  | node (h : Nat) (here : List (String × β)) (lo hi : HTree β)

namespace HTree

variable {β : Type}

/-- `List.lookup`, comparing the keys through `strEqK`, which the kernel
computes quickly. -/
def lookupK (k : String) : List (String × β) → Option β
  | [] => none
  | (a, v) :: l => if strEqK k a then some v else lookupK k l

/-- The newest value of `k`, whose hash is `h`; `r` is the bits of `h`
not yet used for the path. -/
def findAt (h r : Nat) (k : String) : HTree β → Option β
  | nil => none
  | node h' b lo hi =>
    if Nat.beq h h' then lookupK k b
    else if Nat.beq (r % 2) 0 then findAt h (r / 2) k lo else findAt h (r / 2) k hi

/-- Add `(k, v)`, where `h` is the hash of `k` and `r` the bits of `h` not
yet used for the path. -/
def insertAt (h r : Nat) (k : String) (v : β) : HTree β → HTree β
  | nil => node h [(k, v)] nil nil
  | node h' b lo hi =>
    if Nat.beq h h' then node h' ((k, v) :: b) lo hi
    else if Nat.beq (r % 2) 0 then node h' b (insertAt h (r / 2) k v lo) hi
    else node h' b lo (insertAt h (r / 2) k v hi)

theorem lookupK_cons (k a : String) (v : β) (l : List (String × β)) :
    lookupK a ((k, v) :: l) = if (k == a) = true then some v else lookupK a l := by
  simp only [lookupK]
  by_cases e : a = k
  · subst e; simp [strEqK_iff]
  · have h1 : strEqK a k = false := by
      cases h : strEqK a k
      · rfl
      · exact absurd ((strEqK_iff a k).1 h) e
    have h2 : (k == a) = false := by simp; exact fun e' => e e'.symm
    simp [h1, h2]

theorem findAt_insertAt (h h' : Nat) (a k : String) (v : β) (hh : a = k → h = h') :
    ∀ (t : HTree β) (r r' : Nat), (a = k → r = r') →
      findAt h r a (insertAt h' r' k v t) = if (k == a) = true then some v else findAt h r a t
  | nil, r, r', hr => by
    simp only [insertAt, findAt]
    by_cases e : a = k
    · subst e; have := hh rfl; subst this; simp [lookupK, strEqK_iff]
    · have hk : (k == a) = false := by simp; exact fun e' => e e'.symm
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [lookupK, strEqK_iff, e]
      · split <;> rfl
  | node g b lo hi, r, r', hr => by
    have ihl := findAt_insertAt h h' a k v hh lo (r / 2) (r' / 2) (fun e => by rw [hr e])
    have ihr := findAt_insertAt h h' a k v hh hi (r / 2) (r' / 2) (fun e => by rw [hr e])
    by_cases e : a = k
    · subst e
      have := hh rfl; subst this
      have := hr rfl; subst this
      simp only [insertAt]
      by_cases p1 : Nat.beq h g = true
      · simp only [p1, ↓reduceIte, findAt, lookupK_cons]
      · by_cases p2 : Nat.beq (r % 2) 0 = true
        · simp only [p1, p2, ↓reduceIte, findAt, Bool.false_eq_true]; simpa using ihl
        · simp only [p1, p2, ↓reduceIte, findAt, Bool.false_eq_true]; simpa using ihr
    · have hk : (k == a) = false := by simp; exact fun e' => e e'.symm
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at ihl ihr ⊢
      simp only [insertAt]
      by_cases q1 : Nat.beq h' g = true <;> by_cases q2 : Nat.beq (r' % 2) 0 = true <;>
        by_cases p1 : Nat.beq h g = true <;> by_cases p2 : Nat.beq (r % 2) 0 = true <;>
        simp only [q1, q2, p1, p2, ↓reduceIte, findAt, Bool.false_eq_true, lookupK_cons, hk, ihl, ihr]

/-! The kernel's forms of `lookupK`, `findAt` and `insertAt`, by the
recursors themselves, which the kernel reduces several times faster than
the structural recursion the equation compiler gives (issue #269); the
compiled code uses the structural forms (`@[csimp]`). -/

noncomputable def lookupKR (k : String) (l : List (String × β)) : Option β :=
  List.rec (motive := fun _ => Option β) none (fun e _ r => cond (strEqK k e.1) (some e.2) r) l

noncomputable def findAtR (h r : Nat) (k : String) (t : HTree β) : Option β :=
  HTree.rec (motive := fun _ => Nat → Option β) (fun _ => none)
    (fun h' b _ _ rlo rhi r =>
      cond (Nat.beq h h') (lookupKR k b)
        (cond (Nat.beq (Nat.mod r 2) 0) (rlo (Nat.div r 2)) (rhi (Nat.div r 2)))) t r

noncomputable def insertAtR (h r : Nat) (k : String) (v : β) (t : HTree β) : HTree β :=
  HTree.rec (motive := fun _ => Nat → HTree β) (fun _ => node h [(k, v)] nil nil)
    (fun h' b lo hi rlo rhi r =>
      cond (Nat.beq h h') (node h' ((k, v) :: b) lo hi)
        (cond (Nat.beq (Nat.mod r 2) 0) (node h' b (rlo (Nat.div r 2)) hi)
          (node h' b lo (rhi (Nat.div r 2))))) t r

@[csimp] theorem lookupKR_eq : @lookupKR = @lookupK := by
  funext β k l
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, v⟩ := e
    show cond (strEqK k a) (some v) (lookupKR k l) = _
    rw [ih, lookupK]; cases strEqK k a <;> rfl

@[csimp] theorem findAtR_eq : @findAtR = @findAt := by
  funext β h r k t
  induction t generalizing r with
  | nil => rfl
  | node h' b lo hi ihl ihr =>
    show cond (Nat.beq h h') (lookupKR k b)
      (cond (Nat.beq (r % 2) 0) (findAtR h (r / 2) k lo) (findAtR h (r / 2) k hi)) = _
    rw [ihl, ihr, lookupKR_eq, findAt]
    cases Nat.beq h h' <;> cases Nat.beq (r % 2) 0 <;> rfl

@[csimp] theorem insertAtR_eq : @insertAtR = @insertAt := by
  funext β h r k v t
  induction t generalizing r with
  | nil => rfl
  | node h' b lo hi ihl ihr =>
    show cond (Nat.beq h h') (node h' ((k, v) :: b) lo hi)
      (cond (Nat.beq (r % 2) 0) (node h' b (insertAtR h (r / 2) k v lo) hi)
        (node h' b lo (insertAtR h (r / 2) k v hi))) = _
    rw [ihl, ihr, insertAt]
    cases Nat.beq h h' <;> cases Nat.beq (r % 2) 0 <;> rfl

/-- The value of `k`. (Irreducible for the elaborator, which would
otherwise compute hashes when it unifies two lookups; the kernel unfolds
it.) -/
@[irreducible] def find (t : HTree β) (k : String) : Option β := findAtR (khash k) (khash k) k t

/-- Add `(k, v)`. -/
@[irreducible] def ins (t : HTree β) (k : String) (v : β) : HTree β := insertAtR (khash k) (khash k) k v t

theorem find_ins (t : HTree β) (k a : String) (v : β) :
    (t.ins k v).find a = if (k == a) = true then some v else t.find a := by
  unfold find ins
  rw [findAtR_eq, insertAtR_eq]
  exact findAt_insertAt _ _ a k v (fun e => by rw [e]) t _ _ (fun e => by rw [e])

@[simp] theorem find_nil (k : String) : (nil : HTree β).find k = none := by
  unfold find; rw [findAtR_eq]; rfl

end HTree

/-- A representation of a map from strings: a search tree, which the kernel
reduces, or a hash map or a persistent tree map, which the compiled code
uses (the tree for the sets of names in scope, which blocks extend without
copying the enclosing block's: `KSet.emptyTree`). -/
inductive KRep (β : Type) where
  | search (t : HTree β)
  | hash (m : Std.HashMap String β)
  | tree (m : Std.TreeMap String β compare)

namespace KRep

variable {β : Type}

def get? : KRep β → String → Option β
  | search t, k => t.find k
  | hash m, k => m[k]?
  | tree m, k => m[k]?

def contains : KRep β → String → Bool
  | search t, k => (t.find k).isSome
  | hash m, k => m.contains k
  | tree m, k => m.contains k

theorem contains_eq (r : KRep β) (k : String) : r.contains k = (r.get? k).isSome := by
  cases r
  · rfl
  · exact Std.HashMap.contains_eq_isSome_getElem?
  · exact Std.TreeMap.contains_eq_isSome_getElem?

def insert : KRep β → String → β → KRep β
  | search t, k, v => search (t.ins k v)
  | hash m, k, v => hash (m.insert k v)
  | tree m, k, v => tree (m.insert k v)

theorem get?_insert (r : KRep β) (k a : String) (v : β) :
    (r.insert k v).get? a = if (k == a) = true then some v else r.get? a := by
  cases r
  · exact HTree.find_ins _ k a v
  · exact Std.HashMap.getElem?_insert
  · next m =>
    show (m.insert k v)[a]? = _
    rw [Std.TreeMap.getElem?_insert]
    have : (compare k a = .eq) ↔ ((k == a) = true) := by
      rw [beq_iff_eq]; exact ⟨Std.LawfulEqCmp.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩
    by_cases h : compare k a = .eq
    · simp only [h, this.1 h]; rfl
    · have h' : ¬ (k == a) = true := fun h' => h (this.2 h')
      simp only [h, h']; rfl

/-- Two representations of the same map. -/
def Same (r s : KRep β) : Prop := ∀ k, r.get? k = s.get? k

end KRep

/-- A map from strings: its representations, up to their lookups. The
kernel builds search trees (`empty` and `insert` start from and keep one), and the
compiled code hash maps only (`emptyFast`, through `@[csimp]`): it never
builds a search tree. Lookups are on either. So `decide +kernel` can run the
checker on a frozen program (issue #253), and the compiled checker's
tables are hash maps, as before. -/
def KMap (β : Type) := Quot (@KRep.Same β)

namespace KMap

variable {β : Type}

/-- The empty map, as a search tree. -/
def empty : KMap β := Quot.mk _ (.search .nil)

/-- The empty map, as a hash map: the compiled `empty`. -/
def emptyFast : KMap β := Quot.mk _ (.hash {})

@[csimp] theorem empty_eq_emptyFast : @empty = @emptyFast := by
  funext β
  exact Quot.sound fun k => by simp [KRep.get?]

/-- The empty map, as a search tree, which the compiled code builds as a tree map
(`emptyTreeFast`): for maps that are extended persistently. -/
def emptyTree : KMap β := Quot.mk _ (.search .nil)

/-- The empty map, as a tree map: the compiled `emptyTree`. -/
def emptyTreeFast : KMap β := Quot.mk _ (.tree ∅)

@[csimp] theorem emptyTree_eq_emptyTreeFast : @emptyTree = @emptyTreeFast := by
  funext β
  exact Quot.sound fun k => by simp [KRep.get?]

theorem emptyTree_eq_empty : (emptyTree : KMap β) = empty := rfl

instance : EmptyCollection (KMap β) := ⟨empty⟩
instance : Inhabited (KMap β) := ⟨empty⟩

/-- The value of `k`: the newest entry for it. -/
def get? (m : KMap β) (k : String) : Option β :=
  Quot.lift (fun r => r.get? k) (fun _ _ h => h k) m

def insert (m : KMap β) (k : String) (v : β) : KMap β :=
  Quot.lift (fun r => Quot.mk _ (r.insert k v))
    (fun r s h => Quot.sound fun a => by rw [KRep.get?_insert, KRep.get?_insert, h a]) m

instance : GetElem? (KMap β) String β (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

theorem getElem?_eq (m : KMap β) (k : String) : m[k]? = m.get? k := rfl

/-- The map of the search tree `t` (one frozen with a program, for
instance `Check.HeaderSummary.syms`). -/
def ofTree (t : HTree β) : KMap β := Quot.mk _ (.search t)

@[simp] theorem getElem?_ofTree (t : HTree β) (k : String) : (ofTree t)[k]? = t.find k := rfl

@[simp] theorem get?_empty (k : String) : (∅ : KMap β).get? k = none := HTree.find_nil k

@[simp] theorem getElem?_empty (k : String) : (∅ : KMap β)[k]? = none := HTree.find_nil k

theorem getElem?_insert (m : KMap β) (k a : String) (v : β) :
    (m.insert k v)[a]? = if (k == a) = true then some v else m[a]? := by
  induction m using Quot.ind with
  | mk r => exact KRep.get?_insert r k a v

end KMap

/-- A set of strings: a `KMap` to `Unit`. -/
structure KSet where
  m : KMap Unit

namespace KSet

def empty : KSet := ⟨∅⟩

/-- The empty set, which the compiled code builds as a persistent tree
(`KMap.emptyTree`). -/
def emptyTree : KSet := ⟨KMap.emptyTree⟩

theorem emptyTree_eq_empty : emptyTree = empty := rfl

instance : EmptyCollection KSet := ⟨empty⟩
instance : Inhabited KSet := ⟨empty⟩

/-- Membership (on a hash map, `Std.HashMap.contains`, which allocates
nothing). -/
def contains (s : KSet) (k : String) : Bool :=
  Quot.lift (fun r => r.contains k) (fun r t h => by rw [KRep.contains_eq, KRep.contains_eq, h k]) s.m

theorem contains_eq (s : KSet) (k : String) : s.contains k = (s.m.get? k).isSome := by
  obtain ⟨m⟩ := s
  induction m using Quot.ind with
  | mk r => exact KRep.contains_eq r k

def insert (s : KSet) (k : String) : KSet := ⟨s.m.insert k ()⟩

def ofList (l : List String) : KSet := l.foldl insert empty

@[simp] theorem contains_empty (k : String) : (∅ : KSet).contains k = false := by
  rw [contains_eq]
  show ((∅ : KMap Unit).get? k).isSome = false
  rw [KMap.get?_empty]; rfl

@[simp] theorem contains_emptyTree (k : String) : emptyTree.contains k = false := by
  rw [emptyTree_eq_empty]; exact contains_empty k

@[simp] theorem contains_insert (s : KSet) (k a : String) :
    (s.insert k).contains a = (k == a || s.contains a) := by
  rw [contains_eq, contains_eq]
  simp only [insert]
  rw [← KMap.getElem?_eq, KMap.getElem?_insert, KMap.getElem?_eq]
  cases (k == a) <;> simp

theorem contains_foldl (l : List String) (s : KSet) (k : String) :
    (l.foldl insert s).contains k = (l.contains k || s.contains k) := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, contains_insert, List.contains_cons, Bool.beq_comm (a := k)]
    cases (x == k) <;> cases xs.contains k <;> simp

@[simp] theorem contains_ofList (l : List String) (k : String) :
    (ofList l).contains k = l.contains k := by
  rw [ofList, contains_foldl]
  show (l.contains k || (∅ : KSet).contains k) = _
  simp

end KSet

end LeanCFrontend
