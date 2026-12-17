/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Maps and sets of strings that the kernel reduces

`KMap β` and `KSet` are a hash map and a hash set of strings, each kept with
a second copy of its entries that the kernel can reduce (`HTrie`, a trie of
buckets on a hash that the kernel computes, `khash`), built lazily (a
`Thunk`, which the compiled code never forces). Lookups are defined on the
trie, so that the kernel, which cannot compute `String.hash` (opaque) or
index a `Std.HashMap` (which depends on the platform's word size, also
opaque), reduces them; the compiled code looks them up in the hash map
instead (`@[csimp]`), which agrees with the trie (the invariant `spec`). So
`decide +kernel` can run the checker on a frozen program (issue #253), the
kernel comparing a key with the few keys of its bucket rather than with
every key (a string comparison costs the kernel tens of microseconds),
and the compiled checker is as fast as with the hash maps alone.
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

/-- A map from strings: a hash map, and a trie (`HTrie`, built lazily) that
agrees with it. -/
structure KMap (β : Type) where
  tree : Thunk (HTrie β)
  map : Std.HashMap String β
  spec : ∀ k, map[k]? = tree.get.find k

namespace KMap

variable {β : Type}

def empty : KMap β := ⟨Thunk.mk fun _ => .nil, {}, fun k => by simp [Thunk.get]⟩

instance : EmptyCollection (KMap β) := ⟨empty⟩
instance : Inhabited (KMap β) := ⟨empty⟩

/-- The value of `k`: the newest entry for it, in the trie. -/
def get? (m : KMap β) (k : String) : Option β := m.tree.get.find k

/-- `get?`, through the hash map. -/
def getFast? (m : KMap β) (k : String) : Option β := m.map[k]?

@[csimp] theorem get?_eq_getFast? : @get? = @getFast? := by
  funext β m k
  exact (m.spec k).symm

def insert (m : KMap β) (k : String) (v : β) : KMap β where
  tree := Thunk.mk fun _ => m.tree.get.ins k v
  map := m.map.insert k v
  spec a := by
    rw [Std.HashMap.getElem?_insert, m.spec]
    show _ = (m.tree.get.ins k v).find a
    rw [HTrie.find_ins]

instance : GetElem? (KMap β) String β (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

theorem getElem?_eq (m : KMap β) (k : String) : m[k]? = m.get? k := rfl

@[simp] theorem getElem?_empty (k : String) : (∅ : KMap β)[k]? = none := HTrie.find_nil k

@[simp] theorem get?_empty (k : String) : (∅ : KMap β).get? k = none := HTrie.find_nil k

theorem getElem?_insert (m : KMap β) (k a : String) (v : β) :
    (m.insert k v)[a]? = if (k == a) = true then some v else m[a]? :=
  HTrie.find_ins _ k a v

end KMap

/-- A set of strings: a `KMap` to `Unit`. -/
structure KSet where
  m : KMap Unit

namespace KSet

def empty : KSet := ⟨∅⟩

instance : EmptyCollection KSet := ⟨empty⟩
instance : Inhabited KSet := ⟨empty⟩

def contains (s : KSet) (k : String) : Bool := (s.m.get? k).isSome

/-- `contains`, through the hash map. -/
def containsFast (s : KSet) (k : String) : Bool := s.m.map.contains k

@[csimp] theorem contains_eq_containsFast : @contains = @containsFast := by
  funext s k
  simp only [contains, containsFast, Std.HashMap.contains_eq_isSome_getElem?, s.m.spec, KMap.get?]

def insert (s : KSet) (k : String) : KSet := ⟨s.m.insert k ()⟩

def ofList (l : List String) : KSet := l.foldl insert empty

@[simp] theorem contains_empty (k : String) : (∅ : KSet).contains k = false := by
  show ((∅ : KMap Unit).get? k).isSome = false
  rw [KMap.get?_empty]; rfl

@[simp] theorem contains_insert (s : KSet) (k a : String) :
    (s.insert k).contains a = (k == a || s.contains a) := by
  simp only [contains, insert]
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
