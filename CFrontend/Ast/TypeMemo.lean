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

end CFrontend.Ast.TypeMemo
