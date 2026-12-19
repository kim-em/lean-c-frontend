/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic

/-!
# Resolving initialisers

The typed source tree keeps each initialiser as written (`Init`): its
braced lists, each item with its designators and the subobject typing
resolved it to (`InitItem.path`), the items later ones override included.
Lowering resolves it here into a tree that follows the object's type
(`Resolved`): the items are applied in list order, each replacing what an
earlier one gave the parts of the object it initialises (C11 6.7.9p19), as
typing resolved them (`Elab.ITree.setAt`, which reports the diagnostics:
an override of an initialiser with side effects, one this frontend does not
support). An overridden initialiser is not in the result, so lowering never
evaluates it.

From the resolved tree, lowering makes the steps of an automatic object or
compound literal (`TypedSource.ToAst`, in layout order, then in list
order), and the typed initialiser of an object with static storage
(`Init.resolveStatic`, then `StaticInit.dense` and `StaticInit.flatten`).
Everything here is total, so that a proof can unfold `lower`.
-/

namespace LeanCFrontend.TypedSource

open Ast (QualType CType Composite EnumInfo)

/-- What resolving an initialiser reads from the program: the composites
(the members of the structures and unions it initialises), the
enumerations and the target (the values of a character array's code
units, `InitCtx.unitValue`). -/
structure InitCtx where
  composites : Array Composite
  enums : Array EnumInfo
  target : Target

/-- An initialiser resolved (designators, brace elision and overrides
applied), whose leaves are `α`: the initialiser of a scalar, a whole
structure or union, a character array from a string literal, or empty
braces. It follows the object's type as typing's resolution does
(`Elab.ITree`). -/
inductive Resolved (α : Type) where
  /-- Not explicitly initialised. -/
  | none
  | leaf (x : α)
  /-- An array: the initialised elements, as disjoint inclusive ranges
  `(lo, hi, init)` in increasing order. -/
  | arr (entries : Array (Nat × Nat × Resolved α))
  /-- A structure: one initialiser per member, in member order. -/
  | struct (members : Array (Resolved α))
  /-- A union: the member initialised, by index, and its initialiser. -/
  | uni (index : Nat) (init : Resolved α)
  deriving Inhabited

/-- What resolution reads from the leaves `α`: whether a leaf is empty
braces (which a designator into them replaces by the object's parts, not
initialised), the code units and key of a string literal's (which a
designator into the array splits into its elements, C11 6.7.9p19), and
the leaf of one such element, of type `et` and value `v`, with the
literal's key. -/
structure LeafOps (α : Type) where
  isEmpty : α → Bool
  string? : α → Option (Array Nat × Nat)
  unit : QualType → Int → Nat → α

namespace InitCtx

/-- The element type and length of an array of known length. -/
def fixedArray (t : QualType) : Option (QualType × Nat) :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (e, n)
  | _ => Option.none

/-- The type of the subobject `i` of `t`: an element of an array of known
length, or a member of a structure or union. -/
def child (L : InitCtx) (t : QualType) (i : Nat) : Option QualType :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => if i < n then some e else Option.none
  | .composite c => (L.composites[c]?.bind (·.members[i]?)).map (·.type)
  | _ => Option.none

/-- The type of the subobject at `path` from its step `d` (a range step
by its first element). -/
def typeAt (L : InitCtx) (t : QualType) (path : Array (Nat × Nat)) (d : Nat := 0) : Option QualType :=
  if h : d < path.size then (L.child t path[d].1).bind fun c => L.typeAt c path (d + 1) else some t
termination_by path.size - d

/-- Whether `t` is a union. -/
def isUnion (L : InitCtx) (t : QualType) : Bool :=
  match t.ty.nonAtomic with
  | .composite c => (L.composites[c]?.map (·.isUnion)).getD false
  | _ => false

/-- An uninitialised tree of the shape of `t` (`Elab.emptyTree`). -/
def empty {α : Type} (L : InitCtx) (t : QualType) : Resolved α :=
  match t.ty.nonAtomic with
  | .array _ (.fixed _) => .arr #[]
  | .composite c =>
    match L.composites[c]? with
    | some C => if C.isUnion then .none else .struct (Array.replicate C.members.size .none)
    | Option.none => .none
  | _ => .none

/-- The value a code unit `u` of a string literal has in an element of
type `et` of the character array it initialises: the unit converted to the
type it represents (`"\xff"` is -1 in a signed `char`, #187). -/
def unitValue (L : InitCtx) (et : QualType) (u : Nat) : Int :=
  let kind : Option IntKind := match et.ty with
    | .int k => some k
    | .enum id => L.enums[id]?.map (·.compatible)
    | _ => Option.none
  kind.elim (u : Int) fun k => L.target.wrapInt k u

end InitCtx

/-- The index of the first entry whose range ends at or after `lo`
(`Elab.firstEntryFrom`): a binary search between `a` and `b`, which
`fuel` bounds. -/
def firstEntryFromR {β : Type} (es : Array (Nat × Nat × β)) (lo : Nat) : Nat :=
  -- (Past the last range, the common case, without the search.)
  match es.back? with
  | some (_, hi, _) => if hi < lo then es.size else go 0 es.size (es.size + 1)
  | Option.none => 0
where
  go (a b : Nat) : Nat → Nat
    | 0 => a
    | fuel + 1 =>
      if a < b then
        let m := (a + b) / 2
        if ((es[m]?.map (·.2.1)).getD 0) < lo then go (m + 1) b fuel else go a m fuel
      else a

/-- Apply `f` to the elements `lo..hi` of a sparse array: to the parts of
existing ranges that overlap, split at the boundaries, and to `none` (an
element not initialised) for the gaps (`Elab.updateRange`). -/
def updateRangeR {β : Type} (none : β) (es : Array (Nat × Nat × β)) (lo hi : Nat)
    (f : β → β) : Array (Nat × Nat × β) := Id.run do
  let i := firstEntryFromR es lo
  if i == es.size then
    -- Past every range: the common case of initialisers in order.
    return es.push (lo, hi, f none)
  let mut mid := #[]
  let mut cur := lo
  let mut j := i
  for k in [i:es.size] do
    let (a, b, x) := es[k]?.getD (0, 0, none)
    if a > hi then break
    let a' := max a lo
    if cur < a' then mid := mid.push (cur, a' - 1, f none)
    if a < lo then mid := mid.push (a, lo - 1, x)
    let b' := min b hi
    mid := mid.push (a', b', f x)
    if b > hi then mid := mid.push (hi + 1, b, x)
    cur := b' + 1
    j := k + 1
  if cur ≤ hi then mid := mid.push (cur, hi, f none)
  -- In place, as `Elab.updateRange`: the entries after `i` are removed and
  -- pushed back.
  let rest := es.extract j es.size
  return es.shrink i ++ mid ++ rest

/-- Set the subobject at `path`, from its step `d`, of the object of type
`t` initialised as `tree` to `v` (`Elab.ITree.setAt`, whose checks typing made): a step
`(lo, hi)` names the elements `lo..hi` of an array, or the member `lo` of
a structure or union. A designator into empty braces initialises the rest
of them implicitly, and one into an array initialised from a string
literal keeps the literal's other code units, each as the element it
initialises. -/
def Resolved.setAt {α : Type} (L : InitCtx) (ops : LeafOps α) (t : QualType) (tree : Resolved α)
    (path : Array (Nat × Nat)) (d : Nat) (v : Resolved α) : Resolved α :=
  if h : d < path.size then
    let (i, hi) := path[d]
    match L.child t i with
    | Option.none => tree
    | some ct =>
      let tree : Resolved α := match tree with
        | .none => L.empty t
        | .leaf x => if ops.isEmpty x then L.empty t else tree
        | x => x
      let tree : Resolved α := match tree, InitCtx.fixedArray t with
        | .leaf x, some (et, n) =>
          match ops.string? x with
          | some (units, key) =>
            .arr ((List.range (min n units.size)).toArray.map fun k =>
              (k, k, .leaf (ops.unit et (L.unitValue et (units[k]?.getD 0)) key)))
          | Option.none => tree
        | x, _ => x
      match tree with
      | .arr es => .arr (updateRangeR .none es i hi fun x => x.setAt L ops ct path (d + 1) v)
      | .struct es => .struct (es.modify i fun x => x.setAt L ops ct path (d + 1) v)
      | .uni j cur =>
        if j == i then .uni i (cur.setAt L ops ct path (d + 1) v)
        else .uni i ((Resolved.none).setAt L ops ct path (d + 1) v)
      | .none => if L.isUnion t then .uni i ((Resolved.none).setAt L ops ct path (d + 1) v) else .none
      | x@(.leaf _) => x
  else v
termination_by path.size - d

/-! ## Static initialisers -/

/-- The `LeafOps` of a static initialiser, whose leaves are those of the
initialiser as written (`Init.resolveStatic`): a code unit of a string
literal that a designator splits is the integer constant of its value in
the element type, as typing folds it (`Elab.staticScalar`). -/
def Init.staticOps : LeafOps Init where
  isEmpty := fun | .empty _ => true | _ => false
  string? := fun | .string us k => some (us, k) | _ => Option.none
  unit := fun et v k =>
    .scalar (.mk (.intConst v) et.unqual .rvalue default {})
      (.mk (.intConst v) et.unqualNonAtomic .rvalue default) Option.none k

/-- The type of the subobject at `path` of an object of type `t`, or why
`path` names none: each step names elements of an array within its bounds,
in order, or a member of a structure or union. -/
def InitCtx.pathType (L : InitCtx) (t : QualType) (path : Array (Nat × Nat)) (d : Nat := 0) :
    Except String QualType :=
  if h : d < path.size then
    let (lo, hi) := path[d]
    match t.ty.nonAtomic with
    | .array e (.fixed n) =>
      if lo ≤ hi && hi < n then L.pathType e path (d + 1)
      else throw s!"an item's path names the elements {lo}..{hi} of an array of {n}"
    | .composite c =>
      match L.composites[c]?.bind (·.members[lo]?) with
      | some m => if lo == hi then L.pathType m.type path (d + 1) else throw "an item's path names a range of members"
      | Option.none => throw s!"an item's path names member {lo} of a composite that has none"
    | _ => throw "an item's path names a part of an object that is not an aggregate"
  else pure t
termination_by path.size - d

/-- The initialiser `i` as written of an object (or subobject, `t`) with
static storage, resolved, or why its items do not name subobjects of it
(`InitCtx.pathType`): what lowering checks of a static initialiser, which
typing builds. At the outermost list of an object whose structure ends
with a flexible array member (its index, `flex`), empty braces for the
member give it no elements, and override nothing, as typing resolves them
(`Elab.placeItem`). -/
def Init.resolveStatic (L : InitCtx) (t : QualType) (flex : Option Nat) :
    Init → Except String (Resolved Init)
  | .none => pure .none
  | .list items =>
    items.attach.foldlM (init := L.empty t) fun tree ⟨it, h⟩ =>
      match it, h with
      | .mk _ path init _, h => do
        have : sizeOf init < sizeOf items := by
          have := Array.sizeOf_lt_of_mem h
          simp only [InitItem.mk.sizeOf_spec] at this
          omega
        let st ← L.pathType t path
        let skip : Bool := match init, flex with
          | .empty _, some m => path.size == 1 && path[0]!.1 == m
          | _, _ => false
        if skip then return tree
        return tree.setAt L Init.staticOps t path 0 (← Init.resolveStatic L st Option.none init)
  | i => pure (.leaf i)
termination_by i => sizeOf i

/-- Whether every leaf of `i`, the items later ones override included, is
one a resolved static initialiser holds (`StaticInit`): empty braces, a
folded scalar or a string literal, none an expression typing did not fold
(`Init.resolveStaticInit`). -/
def Init.allFolded : Init → Bool
  | .none | .empty _ | .scalar .. | .string .. => true
  | .list items => items.attach.all fun ⟨it, h⟩ =>
    match it, h with
    | .mk _ _ init _, h =>
      have : sizeOf init < sizeOf items := by
        have := Array.sizeOf_lt_of_mem h
        simp only [InitItem.mk.sizeOf_spec] at this
        omega
      init.allFolded
  | _ => false
termination_by i => sizeOf i

/-- An uninitialised `StaticInit` of the shape of `t` (`InitCtx.empty`). -/
def InitCtx.emptyStatic (L : InitCtx) (t : QualType) : StaticInit :=
  match t.ty.nonAtomic with
  | .array _ (.fixed _) => .array #[]
  | .composite c =>
    match L.composites[c]? with
    | some C => if C.isUnion then .zero else .struct (Array.replicate C.members.size .zero)
    | Option.none => .zero
  | _ => .zero

/-- `Resolved.setAt`, on a `StaticInit` (whose `zero` is both a part not
initialised and empty braces, which a designator into them treats alike):
the subobject at `path`, from its step `d`, of the object of type `t`
initialised as `tree` set to `v`. -/
def StaticInit.setAt (L : InitCtx) (t : QualType) (tree : StaticInit)
    (path : Array (Nat × Nat)) (d : Nat) (v : StaticInit) : StaticInit :=
  if h : d < path.size then
    let (i, hi) := path[d]
    match L.child t i with
    | Option.none => tree
    | some ct =>
      let tree : StaticInit := match tree with
        | .zero => L.emptyStatic t
        | x => x
      let tree : StaticInit := match tree, InitCtx.fixedArray t with
        | .string units, some (et, n) =>
          .array ((List.range (min n units.size)).toArray.map fun k =>
            let u := L.unitValue et (units[k]?.getD 0)
            (k, k, .scalar (.mk (.intConst u) et.unqual .rvalue default {})
              (.mk (.intConst u) et.unqualNonAtomic .rvalue default) Option.none))
        | x, _ => x
      match tree with
      | .array es => .array (updateRangeR .zero es i hi fun x => x.setAt L ct path (d + 1) v)
      | .struct es => .struct (es.modify i fun x => x.setAt L ct path (d + 1) v)
      | .union j cur =>
        if j == i then .union i (cur.setAt L ct path (d + 1) v)
        else .union i (StaticInit.zero.setAt L ct path (d + 1) v)
      | .zero => if L.isUnion t then .union i (StaticInit.zero.setAt L ct path (d + 1) v) else .zero
      | x => x
  else v
termination_by path.size - d

/-- `Init.resolveStatic` then `Resolved.toStatic`, for an initialiser all
of whose leaves are folded (`Init.allFolded`), without the intermediate
tree: the same result, or the same error. -/
def Init.resolveStaticInit (L : InitCtx) (t : QualType) (flex : Option Nat) :
    Init → Except String StaticInit
  | .list items =>
    items.attach.foldlM (init := L.emptyStatic t) fun tree ⟨it, h⟩ =>
      match it, h with
      | .mk _ path init _, h => do
        have : sizeOf init < sizeOf items := by
          have := Array.sizeOf_lt_of_mem h
          simp only [InitItem.mk.sizeOf_spec] at this
          omega
        let st ← L.pathType t path
        let skip : Bool := match init, flex with
          | .empty _, some m => path.size == 1 && path[0]!.1 == m
          | _, _ => false
        if skip then return tree
        return tree.setAt L t path 0 (← Init.resolveStaticInit L st Option.none init)
  | .scalar e v p _ => pure (.scalar e v p)
  | .string us _ => pure (.string us)
  | .none | .empty _ => pure .zero
  | _ => throw "a part of the object is initialised by an expression typing did not fold"
termination_by i => sizeOf i

/-- The typed initialiser (`StaticInit`) of a resolved static initialiser,
or why it is not one typing builds: a part initialised by an expression
typing did not fold. -/
def Resolved.toStatic : Resolved Init → Except String StaticInit
  | .none | .leaf (.empty _) => pure .zero
  | .leaf (.scalar e v p _) => pure (.scalar e v p)
  | .leaf (.string us _) => pure (.string us)
  | .leaf _ => throw "a part of the object is initialised by an expression typing did not fold"
  | .arr es => return .array (← es.attach.mapM fun ⟨(lo, hi, x), h⟩ => do
      have : sizeOf x < sizeOf es := by
        have := Array.sizeOf_lt_of_mem h
        simp only [Prod.mk.sizeOf_spec] at this
        omega
      return (lo, hi, ← x.toStatic))
  | .struct ms => return .struct (← ms.attach.mapM fun ⟨x, h⟩ => by
      have := Array.sizeOf_lt_of_mem h
      exact x.toStatic)
  | .uni i x => return .union i (← x.toStatic)
termination_by r => sizeOf r

/-- Whether the initialiser of a part of an object (an item's) has an
explicit initialiser whose key is in `live`, or steps (`Init.steps`),
with the items of its lists marked `overridden` when none of theirs is
(`InitItem.overridden`): typing marks the items of an initialiser it has
resolved, with the keys of the initialisers in the result. -/
partial def Init.markOverridden (live : Nat → Bool) : Init → Init × Bool
  | i@(.none) => (i, false)
  | i@(.empty k) | i@(.expr _ k) | i@(.scalar _ _ _ k) | i@(.rangeValue _ _ k) | i@(.string _ k) => (i, live k)
  | i@(.steps _) => (i, true)
  | .list items => Id.run do
    let mut out := Array.mkEmpty items.size
    let mut any := false
    for .mk ds p x _ in items do
      let (x, l) := x.markOverridden live
      out := out.push (.mk ds p x !l)
      any := any || l
    return (.list out, any)

/-- The functions, by symbol, whose labels the folded values of `i` take
the address of, onto `acc`, each once (`Ast.StaticInit.labelFunctions`). -/
def Init.labelFunctions (acc : Array String) (i : Init) : Array String :=
  Init.foldLive (fun acc i => match i with
    | .scalar _ v _ _ => Ast.StaticInit.labelFunctions acc (.scalar v)
    | _ => acc) acc i

/-- `f` over the folded value and pointer constant of each scalar of `i`
that lowering lowers, in list order. -/
def Init.foldScalars {α} (f : α → Ast.Expr → Option PtrConst → α) (acc : α) (i : Init) : α :=
  Init.foldLive (fun acc i => match i with
    | .scalar _ v p _ => f acc v p
    | _ => acc) acc i

end LeanCFrontend.TypedSource
