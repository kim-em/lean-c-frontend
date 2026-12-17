/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Maps and sets of strings that the kernel reduces

`KMap β` and `KSet` are maps and sets of strings with two
representations (`KRep`): a trie of buckets on a hash that the kernel
computes (`HTrie`, `khash`), and a `Std.HashMap`. The kernel cannot
compute `String.hash` (opaque) or index a `Std.HashMap` (which depends on
the platform's word size, also opaque), so the maps it builds are tries;
the compiled code builds hash maps only (`KMap.empty` is `emptyFast`
there, through `@[csimp]`, and inserting keeps the representation). A
`KMap` is a quotient of the representations by their lookups, so the two
empty maps are equal. So `decide +kernel` can run the checker on a frozen
program (issue #253), the kernel comparing a key with the few keys of its
bucket rather than with every key (a string comparison costs the kernel
tens of microseconds), and the compiled checker's tables are the hash maps
it had before.
-/

namespace LeanCFrontend

/-- The 32-bit FNV-1a hash of the UTF-8 bytes of `s`, as the kernel
computes it (`Nat` arithmetic, which it does in GMP). -/
def fnv1a32 (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun h b => ((h ^^^ b.toNat) * 16777619) % 4294967296) 2166136261

/-- The number of levels of `HTrie`: up to 2^10 buckets. -/
def HTrie.depth : Nat := 10

/-- The trie's path for `s`: the top `HTrie.depth` bits of its hash (the
low bits of FNV-1a are poorly mixed). -/
def khash (s : String) : Nat := fnv1a32 s / 2 ^ (32 - HTrie.depth)

/-- A binary trie of buckets, by the bits of a hash, the lowest first; the
entries of a bucket are newest first. -/
inductive HTrie (β : Type) where
  | nil
  | node (here : List (String × β)) (zero one : HTrie β)

namespace HTrie

variable {β : Type}

def here : HTrie β → List (String × β)
  | nil => []
  | node h _ _ => h

def zero : HTrie β → HTrie β
  | nil => nil
  | node _ z _ => z

def one : HTrie β → HTrie β
  | nil => nil
  | node _ _ o => o

/-- Add `(k, v)` to the bucket at the path `h`, `n` levels down. -/
def insertAt : Nat → Nat → String → β → HTrie β → HTrie β
  | 0, _, k, v, t => node ((k, v) :: t.here) t.zero t.one
  | n + 1, h, k, v, t =>
    if h % 2 = 0 then node t.here (insertAt n (h / 2) k v t.zero) t.one
    else node t.here t.zero (insertAt n (h / 2) k v t.one)

/-- The newest value of `k` in the bucket at the path `h`, `n` levels
down. -/
def findAt : Nat → Nat → String → HTrie β → Option β
  | 0, _, k, t => t.here.lookup k
  | n + 1, h, k, t => if h % 2 = 0 then findAt n (h / 2) k t.zero else findAt n (h / 2) k t.one

theorem findAt_nil : ∀ (n h : Nat) (k : String), findAt n h k (nil : HTrie β) = none
  | 0, _, _ => rfl
  | n + 1, h, k => by
    simp only [findAt]
    split <;> exact findAt_nil n _ k

theorem findAt_insertAt : ∀ (n h h' : Nat) (a k : String) (v : β) (t : HTrie β), (a = k → h = h') →
    findAt n h a (insertAt n h' k v t) = if (k == a) = true then some v else findAt n h a t
  | 0, _, _, a, k, v, t, _ => by
    simp only [findAt, insertAt, here, List.lookup_cons]
    by_cases e : a = k
    · subst e; simp
    · have h1 : (k == a) = false := by simp; exact fun e' => e e'.symm
      have h2 : (a == k) = false := by simp; exact e
      simp [h1, h2]
  | n + 1, h, h', a, k, v, t, hh => by
    have ih := findAt_insertAt n (h / 2) (h' / 2) a k v
    by_cases e : a = k
    · subst e
      have := hh rfl; subst this
      simp only [findAt, insertAt]
      split <;> simp_all [zero, one]
    · have hk : (k == a) = false := by simp; exact fun e' => e e'.symm
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      simp only [findAt, insertAt]
      by_cases p : h % 2 = 0 <;> by_cases p' : h' % 2 = 0 <;>
        simp_all [zero, one]

/-- The trie's value of `k`. (Irreducible for the elaborator, which would
otherwise compute hashes when it unifies two lookups; the kernel unfolds
it.) -/
@[irreducible] def find (t : HTrie β) (k : String) : Option β := findAt depth (khash k) k t

/-- Add `(k, v)`. -/
@[irreducible] def ins (t : HTrie β) (k : String) (v : β) : HTrie β := insertAt depth (khash k) k v t

theorem find_ins (t : HTrie β) (k a : String) (v : β) :
    (t.ins k v).find a = if (k == a) = true then some v else t.find a := by
  unfold find ins
  exact findAt_insertAt _ _ _ a k v t fun e => by rw [e]

@[simp] theorem find_nil (k : String) : (nil : HTrie β).find k = none := by
  unfold find
  exact findAt_nil _ _ _

end HTrie

/-- A representation of a map from strings: a trie, which the kernel
reduces, or a hash map, which the compiled code uses. -/
inductive KRep (β : Type) where
  | trie (t : HTrie β)
  | hash (m : Std.HashMap String β)

namespace KRep

variable {β : Type}

def get? : KRep β → String → Option β
  | trie t, k => t.find k
  | hash m, k => m[k]?

def contains : KRep β → String → Bool
  | trie t, k => (t.find k).isSome
  | hash m, k => m.contains k

theorem contains_eq (r : KRep β) (k : String) : r.contains k = (r.get? k).isSome := by
  cases r
  · rfl
  · exact Std.HashMap.contains_eq_isSome_getElem?

def insert : KRep β → String → β → KRep β
  | trie t, k, v => trie (t.ins k v)
  | hash m, k, v => hash (m.insert k v)

theorem get?_insert (r : KRep β) (k a : String) (v : β) :
    (r.insert k v).get? a = if (k == a) = true then some v else r.get? a := by
  cases r
  · exact HTrie.find_ins _ k a v
  · exact Std.HashMap.getElem?_insert

/-- Two representations of the same map. -/
def Same (r s : KRep β) : Prop := ∀ k, r.get? k = s.get? k

end KRep

/-- A map from strings: its representations, up to their lookups. The
kernel builds tries (`empty` and `insert` start from and keep one), and the
compiled code hash maps only (`emptyFast`, through `@[csimp]`): it never
builds a trie. Lookups are on either. So `decide +kernel` can run the
checker on a frozen program (issue #253), and the compiled checker's
tables are hash maps, as before. -/
def KMap (β : Type) := Quot (@KRep.Same β)

namespace KMap

variable {β : Type}

/-- The empty map, as a trie. -/
def empty : KMap β := Quot.mk _ (.trie .nil)

/-- The empty map, as a hash map: the compiled `empty`. -/
def emptyFast : KMap β := Quot.mk _ (.hash {})

@[csimp] theorem empty_eq_emptyFast : @empty = @emptyFast := by
  funext β
  exact Quot.sound fun k => by simp [KRep.get?]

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

@[simp] theorem get?_empty (k : String) : (∅ : KMap β).get? k = none := HTrie.find_nil k

@[simp] theorem getElem?_empty (k : String) : (∅ : KMap β)[k]? = none := HTrie.find_nil k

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
