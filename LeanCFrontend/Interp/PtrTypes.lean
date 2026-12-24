/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Basic
import LeanCFrontend.Ast.TypeMemo
import LeanCFrontend.Emit.TypeNames

/-!
# The pointer types within the types of a program, once per node

The interpreter gives each object pointer type of a program its own
effective-type tag (`Run.pointerTags`), from the pointer types within the
types of its objects, members and expressions: a type's own, and those of
its pointees, elements, members, and return and parameter types, in the
order a walk down the type meets them, the members of a composite walked
where the walk first meets it, up to the number of tags there are.

The elaborator shares the components of types, so a type may be
exponentially larger as a tree than in memory (a chain of typedefs, each a
pointer to a function taking and returning the one before, issue #298),
and a walk down its tree takes time exponential in its depth. `walk` walks
the nodes in the order the walk down the tree first meets them, with an
explicit stack, and skips a node equal to one whose walk it has finished
(`State.done`): everything below that one is met already, so what the walk
down the tree meets there adds nothing. It stops as soon as every tag is
given.

A node is found among those finished by a hash of it, from the memo of
`Emit.TypeNames.query`, and then by equality (`TypeMemo.eqDag.eqDagC`,
through its memo of pairs of nodes), so that what the walk skips does not
depend on where the nodes are in memory, and no proof is needed of that.
-/

namespace LeanCFrontend.Interp.PtrTypes

open LeanCFrontend.Ast

/-- The components of a node: its pointee, element, base, or return and
parameter types, in the order the walk meets them. -/
def kids : CType → List CType
  | .pointer q | .array q _ => [q.ty]
  | .atomic b _ _ => [b]
  | .function (.mk r ps _ _) => r.ty :: ps.map (·.ty)
  | _ => []

/-- A step of the walk: meet a node, or finish one (with its hash). -/
inductive Item where
  | enter (c : CType)
  | exit (c : CType) (h : UInt64)

/-- What the walk has met. -/
structure State where
  /-- The memo of the hashes of nodes. -/
  names : Squash (Emit.TypeNames.Memo .c) := default
  /-- The memo of the comparisons of nodes. -/
  eq : Squash TypeMemo.EqMemo := Squash.mk TypeMemo.EqMemo.empty
  /-- The nodes with components whose walk is finished, by hash. -/
  done : Std.HashMap UInt64 (Array CType) := {}
  /-- The composites whose members are walked. -/
  comps : Std.HashSet Nat := {}
  /-- The keys (`typeKey`) of the pointer types met, in order. -/
  keys : Array String := #[]
  keySet : Std.HashSet String := {}
  /-- The first pointer type met of each key, in the order of `keys`. -/
  keyTypes : Array CType := #[]

instance : Inhabited State := ⟨{}⟩

/-- The hash of a node (`Emit.TypeNames.Info.h1`: equal nodes have the same). -/
def State.hashOf (st : State) (c : CType) : State × UInt64 :=
  let r := Emit.TypeNames.query st.names c {}
  ({ st with names := r.1 }, r.2.1.h1)

/-- Whether a node equal to `c`, whose hash is `h`, is finished. -/
def State.isDone (st : State) (c : CType) (h : UInt64) : State × Bool :=
  match st.done[h]? with
  | none => (st, false)
  | some ds => ds.foldl (init := (st, false)) fun (st, found) d =>
    if found then (st, true)
    else
      let r := TypeMemo.eqDag.eqDagC TypeMemo.eqDagDepth st.eq c d
      ({ st with eq := r.1.2 }, r.1.1)

/-- `c`'s key after those met, unless met before. -/
def State.addKey (p : Program) (st : State) (c : CType) : State :=
  let k := typeKey p c
  if st.keySet.contains k then st
  else { st with keys := st.keys.push k, keySet := st.keySet.insert k, keyTypes := st.keyTypes.push c }

/-- Meet each of `l` (the first on top). -/
def pushEnters (l : List CType) (S : List Item) : List Item := l.foldr (fun c S => .enter c :: S) S

/-- The walk, with an explicit stack, until it has met `limit` pointer
types: at `enter`, a pointer type's key is added, a composite's members
are met (the first time), and a node with components equal to one
finished is skipped, and otherwise its components are met before its
`exit`, which records it finished. -/
partial def walk (p : Program) (limit : Nat) (st : State) : List Item → State
  | [] => st
  | it :: S =>
    if st.keys.size ≥ limit then st
    else match it with
    | .exit c h =>
      walk p limit { st with done := st.done.insert h ((st.done.getD h #[]).push c) } S
    | .enter (.composite id) =>
      if st.comps.contains id then walk p limit st S
      else
        let ms := (p.composites[id]?.map (·.members)).getD #[]
        walk p limit { st with comps := st.comps.insert id }
          (ms.foldr (fun m S => .enter m.type.ty :: S) S)
    | .enter c =>
      if TypeMemo.isLeaf c then walk p limit st S
      else
        let (st, h) := st.hashOf c
        let (st, d) := st.isDone c h
        if d then walk p limit st S
        else
          let st := if c matches .pointer _ then st.addKey p c else st
          walk p limit st (pushEnters (kids c) (.exit c h :: S))

/-- The pointer types within `c`, after those of `st`. -/
def add (p : Program) (limit : Nat) (c : CType) (st : State) : State :=
  walk p limit st [.enter c]

end LeanCFrontend.Interp.PtrTypes
