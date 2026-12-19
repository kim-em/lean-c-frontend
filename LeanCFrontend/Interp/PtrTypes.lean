/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Basic
import LeanCFrontend.Ast.TypeMemo

/-!
# The pointer types within a type, once per node

The interpreter gives each object pointer type of a program its own
effective-type tag (`Run.pointerTags`), from the pointer types within the
types of its objects, members and expressions: a type's own, and those of
its pointees, elements, members, and return and parameter types, in the
order a walk down the type meets them. The elaborator shares the
components of types, so a type may be exponentially larger as a tree than
in memory (a chain of typedefs, each a pointer to a function taking and
returning the one before, issue #298), and a walk down its tree takes time
exponential in its depth.

What the walk meets in a type, without what it meets again, is `evC`: the
keys (`typeKey`) of its pointer types and the composites it names, by
structural recursion (exponential on such types). The members of a
composite are not walked here: `Run.pointerTags` walks those of each
composite once, where it first meets it. `query` computes `evC` through a
memo of the nodes it has met, keyed by their address in memory
(`withPtrAddr`), with an explicit stack, as `TypeMemo.walk` and
`Emit.TypeNames.query` do. The memo is a `Squash` of a memo whose entries
are correct, so that `query`'s result does not depend on the addresses
(`query_eq`).
-/

namespace LeanCFrontend.Interp.PtrTypes

open LeanCFrontend.Ast

/-- What the walk meets: a pointer type, by its key (`typeKey`), or a
composite. -/
inductive Ev where
  | key (k : String)
  | comp (id : Nat)
  deriving BEq, Inhabited

/-- `e` after `acc`, unless `acc` has it. -/
def addEv (acc : Array Ev) (e : Ev) : Array Ev := if acc.contains e then acc else acc.push e

/-- Each of `xs` after `acc`, unless met before. -/
def merge (acc xs : Array Ev) : Array Ev := xs.foldl addEv acc

/-- The components of a node: its pointee, element, base, or return and
parameter types. -/
def kids : CType → List CType
  | .pointer q | .array q _ => [q.ty]
  | .atomic b _ _ => [b]
  | .function (.mk r ps _ _) => r.ty :: ps.map (·.ty)
  | _ => []

theorem kids_lt {c d : CType} (h : d ∈ kids c) : SizeOf.sizeOf d < SizeOf.sizeOf c := by
  rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, ps, _, _⟩⟩ | _ | _ | _
  all_goals simp [kids, QualType.ty] at h
  case function =>
    rcases h with h | ⟨⟨t', q', w'⟩, hm, h⟩
    · subst h; simp; omega
    · subst h
      have := List.sizeOf_lt_of_mem hm
      simp at this ⊢; omega
  all_goals subst h; simp; omega

/-- What a node meets itself, before its components. -/
def here (p : Program) : CType → Array Ev
  | .pointer q => #[.key (typeKey p (.pointer q))]
  | .composite id => #[.comp id]
  | _ => #[]

/-- A node's events from those of its components. -/
def node (p : Program) (c : CType) (ks : List (Array Ev)) : Array Ev := ks.foldl merge (here p c)

/-- The specification: what a walk down the tree of `c` meets, in order,
each once. -/
def evC (p : Program) (c : CType) : Array Ev :=
  node p c ((kids c).attach.map fun d => evC p d.1)
termination_by SizeOf.sizeOf c
decreasing_by exact kids_lt d.2

theorem evC_eq (p : Program) (c : CType) : evC p c = node p c ((kids c).map (evC p)) := by
  rw [evC]
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val (kids c), List.map_map]
  rfl

/-- Whether a node has no components (computed directly, not recorded). -/
@[inline] def leaf : CType → Bool := TypeMemo.isLeaf

theorem evC_leaf (p : Program) {c : CType} (h : leaf c = true) : evC p c = here p c := by
  rw [evC_eq]
  cases c <;> simp_all [leaf, TypeMemo.isLeaf, kids, node]

/-! ## The memo -/

instance (x : Array Ev) : Subsingleton { a : Array Ev // a = x } :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

instance (x : Array Ev) : Inhabited { a : Array Ev // a = x } := ⟨⟨x, rfl⟩⟩

/-- Nodes met and their events, by key (their address: one node per key). -/
structure Raw where
  m : Std.HashMap UInt64 (CType × Array Ev) := {}

def Raw.get (M : Raw) (k : UInt64) (c : CType) : Option (Array Ev) :=
  match M.m[k]? with
  | some e => if TypeMemo.same e.1 c then some e.2 else none
  | none => none

/-- A memo whose entries are correct. -/
def Memo (p : Program) :=
  { M : Raw // ∀ (k : UInt64) (e : CType × Array Ev), M.m[k]? = some e → e.2 = evC p e.1 }

def Memo.empty (p : Program) : Memo p := ⟨{}, fun k e he => by simp at he⟩

instance (p : Program) : Inhabited (Squash (Memo p)) := ⟨Squash.mk (Memo.empty p)⟩

theorem Memo.get_eq {p : Program} (M : Memo p) {k : UInt64} {c : CType} {a : Array Ev}
    (h : M.1.get k c = some a) : a = evC p c := by
  simp only [Raw.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      rw [← h, M.2 k e he, TypeMemo.same_eq hs]
    next => simp at h
  next => simp at h

def Memo.set {p : Program} (M : Memo p) (k : UInt64) (c : CType) (a : Array Ev)
    (h : a = evC p c) : Memo p :=
  ⟨⟨M.1.m.insert k (c, a)⟩, fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next =>
      simp only [Option.some.injEq] at he
      rw [← he]; exact h
    next => exact M.2 k' e he⟩

/-- `evC`, from the memo when it has the node (and otherwise computed
directly: for the nodes without components, and as the fallback the
proofs need for the others, which the walk does not take). -/
def Memo.lookup {p : Program} (M : Memo p) (c : CType) : { a : Array Ev // a = evC p c } :=
  if h : leaf c then ⟨here p c, (evC_leaf p h).symm⟩
  else withPtrAddr c (fun u =>
    match h : M.1.get (TypeMemo.key u) c with
    | some a => ⟨a, M.get_eq h⟩
    | none => ⟨_, rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-- What `query` returns. -/
abbrev Res (p : Program) (c : CType) := Squash (Memo p) × { a : Array Ev // a = evC p c }

/-- A step of the walk: compute a node's components, then the node. -/
inductive Item where
  | enter (c : CType)
  | exit (c : CType)

/-- `enter` each of `l` (the last on top). -/
def pushEnters : List CType → List Item → List Item
  | [], S => S
  | c :: cs, S => pushEnters cs (.enter c :: S)

/-- The walk, with an explicit stack: at `enter`, a node in the memo is
skipped, and otherwise its components are entered before its exit; at
`exit`, its components are in the memo (or are leaves), and the node is
computed from them and added. -/
partial def walk {p : Program} (c0 : CType) (M : Memo p) : List Item → Res p c0
  | [] => (Squash.mk M, M.lookup c0)
  | .enter d :: S =>
    if leaf d then walk c0 M S
    else withPtrAddr d (fun u =>
      if (M.1.get (TypeMemo.key u) d).isSome then walk c0 M S
      else walk c0 M (pushEnters (kids d) (.exit d :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d :: S =>
    let ks := (kids d).map fun x => (M.lookup x).1
    have hks : ks = (kids d).map (evC p) := List.map_congr_left fun x _ => (M.lookup x).2
    let a := node p d ks
    have ha : a = evC p d := by rw [evC_eq, ← hks]
    withPtrAddr d (fun u => walk c0 (M.set (TypeMemo.key u) d a ha) S)
      (fun _ _ => Subsingleton.elim _ _)

/-- `evC p c`, and the memo with `c` and the nodes below it. -/
def query {p : Program} (S : Squash (Memo p)) (c : CType) : Res p c :=
  if h : leaf c then (S, ⟨here p c, (evC_leaf p h).symm⟩)
  else Squash.lift S fun M => walk c M [.enter c]

theorem query_eq {p : Program} (S : Squash (Memo p)) (c : CType) :
    (query S c).2.1 = evC p c := (query S c).2.2

end LeanCFrontend.Interp.PtrTypes
