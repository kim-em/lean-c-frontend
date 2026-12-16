/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Ast.TypeIntern
import Std.Data.HashMap

/-!
# Properties of shared types, decided once per component

The elaborator shares the components of types (`TypeIntern`), so the types
of a program form a graph with linearly many nodes whose trees may be
exponentially larger (a chain of typedefs, each a function type taking and
returning the one before), and a chain of typedefs, each adding a level to
the one before, makes each type as deep as the chain. A property decided
by walking the type down its components (`DagProp.holds`) takes time
proportional to the tree at each type it is asked of: quadratic over a
chain, exponential over a chain of function types.

`query` decides such a property through a memo (`Cache`) of the nodes it
has decided, keyed by their address in memory (`withPtrAddr`): a node met
again, through another type or another path of the same one, is looked up
in constant time, and two nodes are never compared structurally. Two nodes
that are equal but built separately are decided separately, each once.

The memo is a `Squash` of a memo whose entries are correct (`Memo`), so
that what `query` returns does not depend on the addresses (`withPtrAddr`
asks this): its answer is the property (`query_eq`), and any two memos are
equal. The walk is iterative, with an explicit stack, so that a type as deep
as a long chain does not use the native stack.

A lookup finds an entry by pointer equality (`same`). Its fallback, the
structural comparison `TypeIntern.typeEqC`, which the proofs need, is never
taken: an entry is found under the key of its own address, and the memo
keeps its node alive, so no other node has that address.
-/

namespace CFrontend.Ast.TypeMemo

open CFrontend.Ast

/-- The sum of the sizes of a list of types. -/
noncomputable def sizeSum : List CType → Nat
  | [] => 0
  | c :: cs => sizeOf c + sizeSum cs

theorem le_sizeSum {d : CType} : ∀ {l : List CType}, d ∈ l → sizeOf d ≤ sizeSum l
  | _ :: _, .head _ => by simp only [sizeSum]; omega
  | _ :: _, .tail _ h => by simp only [sizeSum]; have := le_sizeSum h; omega

theorem sizeSum_append : ∀ (l l' : List CType), sizeSum (l ++ l') = sizeSum l + sizeSum l'
  | [], _ => by simp [sizeSum]
  | c :: cs, l' => by simp only [List.cons_append, sizeSum, sizeSum_append cs l']; omega

/-- A property of types decided node by node: `here` at each node, and
recursively at its `children`, which are smaller. -/
structure DagProp where
  here : CType → Bool
  children : CType → List CType
  children_lt : ∀ c, sizeSum (children c) < sizeOf c

namespace DagProp

variable (D : DagProp)

/-- The property: `here` at the type and at every node below it. -/
def holds (c : CType) : Bool :=
  D.here c && (D.children c).attach.all fun d => holds d.1
termination_by sizeOf c
decreasing_by exact Nat.lt_of_le_of_lt (le_sizeSum d.2) (D.children_lt c)

theorem holds_eq (c : CType) :
    D.holds c = (D.here c && (D.children c).all D.holds) := by
  rw [holds]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

end DagProp

/-- Equality of types by their address in memory, with structural equality
as the fallback the proofs need (never taken by `Raw.get`). -/
def same (e c : CType) : Bool :=
  withPtrEq e c (fun _ => TypeIntern.typeEqC e c) (fun h => h ▸ TypeIntern.typeEqC_refl e)

theorem same_eq {e c : CType} (h : same e c = true) : e = c := by
  simp only [same, withPtrEq] at h
  exact TypeIntern.typeEqC_iff.1 h

/-- Decided nodes and their results, by key (their address: one node per
key). -/
structure Raw where
  m : Std.HashMap UInt64 (CType × Bool) := {}

/-- The result recorded for `c` under key `k`. -/
def Raw.get (M : Raw) (k : UInt64) (c : CType) : Option Bool :=
  match M.m[k]? with
  | some e => if same e.1 c then some e.2 else none
  | none => none

/-- Record result `b` for `c` under key `k`. -/
def Raw.set (M : Raw) (k : UInt64) (c : CType) (b : Bool) : Raw :=
  ⟨M.m.insert k (c, b)⟩

/-- A memo whose results are correct. -/
def Memo (D : DagProp) :=
  { M : Raw // ∀ (k : UInt64) (e : CType × Bool), M.m[k]? = some e → e.2 = D.holds e.1 }

/-- The memo `query` uses: any two are equal, so that its result does not
depend on the addresses its keys are. -/
abbrev Cache (D : DagProp) := Squash (Memo D)

def Cache.empty (D : DagProp) : Cache D :=
  Squash.mk ⟨{}, fun k e he => by simp at he⟩

instance (D : DagProp) : Inhabited (Cache D) := ⟨Cache.empty D⟩

variable {D : DagProp}

theorem Memo.get_eq (M : Memo D) {k : UInt64} {c : CType} {b : Bool}
    (h : M.1.get k c = some b) : b = D.holds c := by
  simp only [Raw.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      rw [← h, M.2 k e he, same_eq hs]
    next => simp at h
  next => simp at h

/-- Record a correct result. -/
def Memo.set (M : Memo D) (k : UInt64) (c : CType) (b : Bool) (h : b = D.holds c) : Memo D :=
  ⟨M.1.set k c b, fun k' e he => by
    simp only [Raw.set, Std.HashMap.getElem?_insert] at he
    split at he
    next =>
      simp only [Option.some.injEq] at he
      rw [← he]; exact h
    next => exact M.2 k' e he⟩

/-- The key of a node at address `u`: the address without its alignment
bits. The hash map's index keeps the low bits of its key (with higher bits
folded in), so nodes allocated close together, as the nodes of a type
usually are, land in nearby buckets, which keeps lookups in a large memo
from missing the processor's caches at every node. -/
@[inline] def key (u : USize) : UInt64 := u.toUInt64 >>> 3

/-- `D.holds c`, through the memo where it has `c`. -/
def Memo.lookup (M : Memo D) (c : CType) : Bool :=
  withPtrAddr c (fun u => (M.1.get (key u) c).getD (D.holds c)) fun u₁ u₂ => by
    have hk : ∀ u : USize, (M.1.get (key u) c).getD (D.holds c) = D.holds c := fun u => by
      cases h : M.1.get (key u) c
      · rfl
      · exact M.get_eq h
    rw [hk, hk]

theorem Memo.lookup_eq (M : Memo D) (c : CType) : M.lookup c = D.holds c := by
  simp only [Memo.lookup, withPtrAddr]
  cases h : M.1.get (key 0) c
  · rfl
  · exact M.get_eq h

/-- A step of the walk: decide a node's children, then the node. -/
inductive Item where
  | enter (c : CType)
  | exit (c : CType)

noncomputable def Item.weight : Item → Nat
  | .enter c => 2 * sizeOf c
  | .exit _ => 1

noncomputable def weightSum : List Item → Nat
  | [] => 0
  | i :: is => i.weight + weightSum is

/-- `enter` each of `l` (the last on top), tail recursively. -/
def pushEnters : List CType → List Item → List Item
  | [], S => S
  | c :: cs, S => pushEnters cs (.enter c :: S)

theorem weightSum_pushEnters : ∀ (l : List CType) (S : List Item),
    weightSum (pushEnters l S) = 2 * sizeSum l + weightSum S
  | [], _ => by simp [sizeSum, pushEnters]
  | c :: cs, S => by
    simp only [pushEnters, weightSum_pushEnters cs, weightSum, Item.weight, sizeSum]
    omega

theorem sizeOf_pos (c : CType) : 0 < sizeOf c := by
  cases c <;> simp <;> omega

/-- What `query` returns: the property of `c`, and the memo. -/
abbrev Res (D : DagProp) (c : CType) := { r : Bool × Cache D // r.1 = D.holds c }

instance (c : CType) : Subsingleton (Res D c) :=
  ⟨fun ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩ => by
    have : a = b := ha.trans hb.symm
    subst this
    cases Subsingleton.elim x y
    rfl⟩

/-- The walk, with an explicit stack: at `enter d`, a node in the memo is
skipped, and otherwise its children are entered before its exit; at
`exit d`, its children are in the memo, and `d` is decided from them and
added. -/
def walk (D : DagProp) (c : CType) (M : Memo D) : List Item → Res D c
  | [] => ⟨(M.lookup c, Squash.mk M), M.lookup_eq c⟩
  | .enter d :: S =>
    withPtrAddr d (fun u =>
      if (M.1.get (key u) d).isSome then walk D c M S
      else walk D c M (pushEnters (D.children d) (.exit d :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d :: S =>
    let b := D.here d && (D.children d).all M.lookup
    have hb : b = D.holds d := by
      simp only [b, D.holds_eq d]
      congr 1
      exact List.all_congr rfl fun e => M.lookup_eq e
    withPtrAddr d (fun u => walk D c (M.set (key u) d b hb) S)
      (fun _ _ => Subsingleton.elim _ _)
termination_by S => weightSum S
decreasing_by
  all_goals simp only [weightSum, Item.weight]
  all_goals first
    | omega
    | (have := sizeOf_pos d; omega)
    | (rw [weightSum_pushEnters]; simp only [weightSum, Item.weight]; have := D.children_lt d; omega)

/-- `D.holds c`, and the memo with `c` and the nodes below it. -/
def query (D : DagProp) (q : Cache D) (c : CType) : Res D c :=
  Squash.lift q fun M => walk D c M [.enter c]

theorem query_eq (q : Cache D) (c : CType) : (query D q c).1.1 = D.holds c := (query D q c).2

/-- `D.holds` of every type of `S`, when decided within `n` nodes (counted
with repetition), without the memo. -/
def DagProp.shallow (D : DagProp) : Nat → List CType → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | n + 1, d :: S => if D.here d then D.shallow n (D.children d ++ S) else some false

theorem DagProp.shallow_eq (D : DagProp) :
    ∀ (n : Nat) (S : List CType) (b : Bool), D.shallow n S = some b → b = S.all D.holds
  | _, [], b, h => by simp only [shallow, Option.some.injEq] at h; simp [← h]
  | 0, _ :: _, _, h => by simp [shallow] at h
  | n + 1, d :: S, b, h => by
    simp only [shallow] at h
    rw [List.all_cons, D.holds_eq d]
    split at h
    next hd =>
      rw [D.shallow_eq n _ b h, List.all_append, hd, Bool.true_and]
    next hd =>
      simp only [Option.some.injEq] at h
      simp [← h, hd]

/-- `query`, deciding a type of at most 16 nodes (most types) directly,
without the memo. -/
def ask (D : DagProp) (q : Cache D) (c : CType) : Res D c :=
  match h : D.shallow 16 [c] with
  | some b => ⟨(b, q), by simpa using D.shallow_eq 16 [c] b h⟩
  | none => query D q c

theorem ask_eq (q : Cache D) (c : CType) : (ask D q c).1.1 = D.holds c := (ask D q c).2

/-! ### Variably modified types -/

/-- Variably modified types (C11 6.7.6p3): a variable length array type
(`[n]` or `[*]`) in the nested sequence of declarators (arrays, pointers,
function return types, and atomic types). `vmDag.holds` is "not variably
modified": at a node, `vmHere`. -/
def vmHere : CType → Bool
  | .array _ (.variable _) | .array _ .unspecified => false
  | _ => true

def vmChildren : CType → List CType
  | .array q _ | .pointer q => [q.ty]
  | .function f => [f.ret.ty]
  | .atomic b _ _ => [b]
  | _ => []

/-- Not variably modified, node by node (`vmHere`, `vmChildren`). -/
def vmDag : DagProp where
  here := vmHere
  children := vmChildren
  children_lt c := by
    rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, _, _, _⟩⟩ | _ | _ | _
    all_goals simp [vmChildren, sizeSum, QualType.ty, FunType.ret] <;> omega

theorem vmDag_here : vmDag.here = vmHere := rfl
theorem vmDag_children : vmDag.children = vmChildren := rfl

/-! ### Equality of shared types

`TypeIntern.typeEq` takes a pointer-equality shortcut at every level, so it
is fast on two types that share their components, but two equal types built
separately share nothing: on a chain of typedefs of function types, each
taking and returning the one before, it compares the same two nodes once
per path to them, exponentially many times. `typeEqDag` remembers, during
one comparison, the pairs of function types it has found equal, by their
addresses (`EqMemo`), so that each pair of nodes is compared once. Only
function types are remembered: they are the only types with more than one
component, so the only ones a type can reach along two paths. -/

/-- Pairs of unqualified types found equal, by the pair of their addresses
(`key`; one pair of nodes per key). -/
structure EqMemo where
  m : Std.HashMap (UInt64 × UInt64) (CType × CType)
  ok : ∀ (k : UInt64 × UInt64) (e : CType × CType), m[k]? = some e → e.1 = e.2

def EqMemo.empty : EqMemo := ⟨{}, fun k e he => by simp at he⟩

/-- Record that `a` and `b`, at addresses `k`, are equal. -/
def EqMemo.set (M : EqMemo) (k : UInt64 × UInt64) (a b : CType) (h : a = b) : EqMemo :=
  ⟨M.m.insert k (a, b), fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next => simp only [Option.some.injEq] at he; rw [← he]; exact h
    next => exact M.ok k' e he⟩

/-- Whether `M` records `a` and `b` as equal under key `k`. The entry
there is checked to be `a` and `b` with the pointer-equality shortcut,
which holds at once: an entry is recorded under the key of its own
addresses, and the memo keeps its nodes alive. -/
def EqMemo.has (M : EqMemo) (k : UInt64 × UInt64) (a b : CType) : Bool :=
  match M.m[k]? with
  | some e => TypeIntern.typeEqC e.1 a && TypeIntern.typeEqC e.2 b
  | none => false

theorem EqMemo.has_eq {M : EqMemo} {k : UInt64 × UInt64} {a b : CType}
    (h : M.has k a b = true) : a = b := by
  simp only [EqMemo.has] at h
  split at h
  next e he =>
    simp only [Bool.and_eq_true, TypeIntern.typeEqC_iff] at h
    rw [← h.1, ← h.2]; exact M.ok k e he
  next => simp at h

/-- What a comparison of `a` and `b` returns: whether they are equal, and
the memo. Any two are equal (`Subsingleton`), so that the result does not
depend on the addresses of the types. -/
abbrev EqRes {α : Type} (a b : α) := { r : Bool × Squash EqMemo // r.1 = true ↔ a = b }

instance {α : Type} (a b : α) : Subsingleton (EqRes a b) :=
  ⟨fun ⟨⟨x, m⟩, hx⟩ ⟨⟨y, m'⟩, hy⟩ => by
    have : x = y := by
      cases x <;> cases y <;> simp_all
    subst this
    cases Subsingleton.elim m m'
    rfl⟩

/-- A comparison that found `a` and `b` different. -/
@[inline] def EqRes.no {α : Type} {a b : α} (M : Squash EqMemo) (h : a ≠ b) : EqRes a b :=
  ⟨(false, M), by simp [h]⟩

/-- A comparison result, carried to `c` and `d` that are equal exactly when
`a` and `b` are. -/
@[inline] def EqRes.map {α β : Type} {a b : α} {c d : β} (r : EqRes a b) (h : a = b ↔ c = d) :
    EqRes c d :=
  ⟨r.1, r.2.trans h⟩

/-- Pointwise comparison of two lists of types, each pair by `f`. -/
def eqList (f : Squash EqMemo → (a b : QualType) → EqRes a b) (M : Squash EqMemo) :
    (l l' : List QualType) → EqRes l l'
  | [], [] => ⟨(true, M), by simp⟩
  | x :: xs, y :: ys =>
    let r := f M x y
    if h : r.1.1 = true then
      (eqList f r.1.2 xs ys).map (by rw [List.cons.injEq, r.2.1 h]; simp)
    else EqRes.no M (by intro he; simp only [List.cons.injEq] at he; exact h (r.2.2 he.1))
  | [], _ :: _ => EqRes.no M (by simp)
  | _ :: _, [] => EqRes.no M (by simp)

/-- Equality of two function types `c` and `d`: through the memo first (by
their addresses), otherwise component by component (`e`), and then
recorded when they are equal. -/
@[inline] def eqFun (e : Squash EqMemo → (a b : QualType) → EqRes a b) (M : Squash EqMemo)
    (c d : CType) : EqRes c d :=
  Squash.lift M fun Mm =>
    withPtrAddr c (fun uc => withPtrAddr d (fun ud =>
      let k := (key uc, key ud)
      if hm : Mm.has k c d = true then ⟨(true, Squash.mk Mm), by simp [EqMemo.has_eq hm]⟩
      else
        match (generalizing := false) hc : c, hd : d with
        | .function (.mk r ps v p), .function (.mk r' ps' v' p') =>
          if hvp : v = v' ∧ p = p' then
            let rr := e (Squash.mk Mm) r r'
            if hr : rr.1.1 = true then
              let rp := eqList e rr.1.2 ps ps'
              if hp : rp.1.1 = true then
                have h : c = d := by
                  rw [hc, hd, rr.2.1 hr, rp.2.1 hp, hvp.1, hvp.2]
                Squash.lift rp.1.2 fun Mp =>
                  ⟨(true, Squash.mk (Mp.set k c d h)), by rw [← hc, ← hd]; simp [h]⟩
              else EqRes.no rp.1.2 (by
                intro he; simp only [CType.function.injEq, FunType.mk.injEq] at he
                exact hp (rp.2.2 he.2.1))
            else EqRes.no rr.1.2 (by
              intro he; simp only [CType.function.injEq, FunType.mk.injEq] at he
              exact hr (rr.2.2 he.1))
          else EqRes.no (Squash.mk Mm) (by
            intro he; simp only [CType.function.injEq, FunType.mk.injEq] at he
            exact hvp ⟨he.2.2.1, he.2.2.2⟩)
        | _, _ => ⟨(TypeIntern.typeEqC c d, Squash.mk Mm), by rw [← hc, ← hd]; exact TypeIntern.typeEqC_iff⟩)
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- Equality of two types, at most `n` levels deep through the memo (and
`TypeIntern.typeEq` below them): at once when they are the same value in
memory (where `typeEq` returns at once), and otherwise level by level, the
function types through `eqFun`. -/
def eqDag : Nat → Squash EqMemo → (a b : QualType) → EqRes a b
  | 0, M, a, b => ⟨(TypeIntern.typeEq a b, M), TypeIntern.typeEq_iff⟩
  | n + 1, M, a, b =>
    withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
      if ua = ub then ⟨(TypeIntern.typeEq a b, M), TypeIntern.typeEq_iff⟩
      else
        match a, b with
        | .mk t q w, .mk t' q' w' =>
          if hqw : q = q' ∧ w = w' then
            (eqDagC n M t t').map (by rw [QualType.mk.injEq, hqw.1, hqw.2]; simp)
          else EqRes.no M (by
            intro he; simp only [QualType.mk.injEq] at he; exact hqw ⟨he.2.1, he.2.2⟩))
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
where
  /-- Equality of two unqualified types, their components by `eqDag n`. -/
  eqDagC (n : Nat) (M : Squash EqMemo) : (a b : CType) → EqRes a b
    | .pointer x, .pointer y => (eqDag n M x y).map (by simp)
    | .array x l, .array y l' =>
      if hl : l = l' then (eqDag n M x y).map (by simp [hl])
      else EqRes.no M (by simp [hl])
    | .atomic x s a, .atomic y s' a' =>
      if hs : s = s' ∧ a = a' then
        (eqDag n M (.ofType x) (.ofType y)).map (by obtain ⟨rfl, rfl⟩ := hs; simp [QualType.ofType])
      else EqRes.no M (by intro he; simp only [CType.atomic.injEq] at he; exact hs ⟨he.2.1, he.2.2⟩)
    -- Function types through the memo; the others are compared directly.
    | a, b => eqFun (eqDag n) M a b

/-- How many levels `typeEqDag` compares through its memo. -/
def eqDagDepth : Nat := 1 <<< 24

/-- Type equality (`typeEqDag_iff`), each pair of function types compared
at most once (`eqDag`): linear time on two equal types built separately
from shared components, whose trees may be exponentially larger. -/
def typeEqDag (a b : QualType) : Bool := (eqDag eqDagDepth (Squash.mk EqMemo.empty) a b).1.1

theorem typeEqDag_iff {a b : QualType} : typeEqDag a b = true ↔ a = b :=
  (eqDag eqDagDepth (Squash.mk EqMemo.empty) a b).2

theorem typeEqDag_refl (a : QualType) : typeEqDag a a = true := typeEqDag_iff.2 rfl

end CFrontend.Ast.TypeMemo
