/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Lean.Elab.Command
import Lean.ToExpr
import Lean.Elab.Deriving.Meta.ToExpr
import LeanCFrontend.Ast.Json

/-!
# The freeze with shared types

The literal that `include_c` gives is a chain of `let`s, one per distinct
type of the value, each built from the earlier ones, around the value
itself, which refers to its types through them:

    let t0 : QualType := QualType.mk (CType.int IntKind.int) {...} none
    let t1 : QualType := QualType.mk (CType.pointer t0) {...} none
    ...
    Included.mk ...

The elaborator shares the components of types, so a type can be
exponentially larger as a tree than in memory (`Ast.TypeIntern`); a
structural `ToExpr` would expand it, and this freeze writes each distinct
type once. Distinct is exact: the types are those of the JSON encoder's type
table (`Ast.JsonCodec.typeIdx`, which finds equal types in linear time, its
typedef names and alignment included), in the order the encoder adds
them, which is the order the freeze meets them: a deterministic order, so
that equal values give equal literals. Evaluating the literal gives back an
equal value, in which equal types are shared.

`Freeze α` is that traversal for a type `α`: `freeze : α → FreezeM Expr`.
The types, `QualType`, `CType` and `FunType`, have it here; containers have
it through their elements; a type with a `ToExpr` instance and no types
inside has it through that (`instFreezeOfToExpr`); and `derive_freeze T…`
generates it for inductive types (a mutual group together), constructor by
constructor.
-/

namespace LeanCFrontend.Embed

open Lean Elab Command
open LeanCFrontend.Ast (QualType CType FunType)

deriving instance ToExpr for IntKind
deriving instance ToExpr for FloatKind
deriving instance ToExpr for Ast.Quals
deriving instance ToExpr for Ast.ArrayLen

/-- The state of a freeze: the encoder whose type table decides which types
are equal, and a `let` variable and value for each entry of the table. -/
structure FreezeState where
  enc : Ast.JsonCodec.EncState := { cold := { recordEntries := true } }
  /-- The free variable that stands for each type table entry, by index. -/
  vars : Array Lean.Expr := #[]
  /-- Its value, a `QualType.mk` of components that are earlier entries'
  variables. -/
  vals : Array Lean.Expr := #[]
  /-- The `CType` of each entry, in the same terms (for an atomic type's
  base, which the table keeps as `QualType.ofType`). -/
  ctys : Array Lean.Expr := #[]

instance : Inhabited FreezeState := ⟨{}⟩

abbrev FreezeM := StateM FreezeState

instance {α : Type} [Inhabited α] : Inhabited (FreezeM α) := ⟨fun s => (default, s)⟩

/-- The traversal that builds the literal of a value. -/
class Freeze (α : Type) where
  freeze : α → FreezeM Lean.Expr
  /-- The literal of the type `α`. -/
  type : Lean.Expr

export Freeze (freeze)

/-- A type without types inside: its `ToExpr` literal. -/
instance (priority := low) instFreezeOfToExpr {α : Type} [ToExpr α] : Freeze α where
  freeze a := pure (toExpr a)
  type := toTypeExpr α

/-- The literal of the array of literals `es` of type `ty`: `Array.mk` of a
balanced tree of `List.append`s of list literals of at most 32 elements, so
that its depth grows with the logarithm of its size (a single list literal
of a program's thousands of declarations is too deep for the compiler and
the kernel). The kernel reduces it in time linear in its size up to that
logarithm: an element, or the size, by unfolding the `List.append`s on the
way (issue #253). A tree of `Array.append`s of `List.toArray`s would take
quadratic time, since the kernel reduces each `Array.push` by copying the
array's list. -/
partial def arrayLit (ty : Lean.Expr) (es : Array Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Array.mk [Level.zero]) ty (go 0 es.size)
where
  go (lo hi : Nat) : Lean.Expr :=
    if hi - lo ≤ 32 then
      listLit ty (es.extract lo hi).toList
    else
      let mid := (lo + hi) / 2
      mkApp3 (mkConst ``List.append [Level.zero]) ty (go lo mid) (go mid hi)
  listLit (ty : Lean.Expr) : List Lean.Expr → Lean.Expr
    | [] => mkApp (mkConst ``List.nil [Level.zero]) ty
    | e :: es => mkApp3 (mkConst ``List.cons [Level.zero]) ty e (listLit ty es)

/-- `[e, ...]` of type `List ty`. -/
def listLit (ty : Lean.Expr) (es : List Lean.Expr) : Lean.Expr := arrayLit.listLit ty es

instance {α : Type} [Freeze α] : Freeze (Array α) where
  freeze a := do return arrayLit (Freeze.type α) (← a.mapM freeze)
  type := mkApp (mkConst ``Array [Level.zero]) (Freeze.type α)

instance {α : Type} [Freeze α] : Freeze (List α) where
  freeze l := do return listLit (Freeze.type α) (← l.mapM freeze)
  type := mkApp (mkConst ``List [Level.zero]) (Freeze.type α)

instance {α : Type} [Freeze α] : Freeze (Option α) where
  freeze
    | none => pure (mkApp (mkConst ``Option.none [Level.zero]) (Freeze.type α))
    | some a => do return mkApp2 (mkConst ``Option.some [Level.zero]) (Freeze.type α) (← freeze a)
  type := mkApp (mkConst ``Option [Level.zero]) (Freeze.type α)

instance {α β : Type} [Freeze α] [Freeze β] : Freeze (α × β) where
  freeze | (a, b) => do
    return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (Freeze.type α) (Freeze.type β)
      (← freeze a) (← freeze b)
  type := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (Freeze.type α) (Freeze.type β)

/-! ## Types -/

/-- The free variable of the type table entry `i`. -/
def entryVar (i : Nat) : Lean.Expr := .fvar ⟨.num `_cfrontend_type i⟩

/-- Give a `let` variable to each entry the encoder has added since the
last call (`EncState.entries`), in index order: its value is built from
its components' variables, which are earlier entries'. -/
def flush : FreezeM Unit := do
  -- Taken out of the state, so that they are updated in place.
  let (es, vars, vals, ctys) ← modifyGet fun st =>
    ((st.enc.entries, st.vars, st.vals, st.ctys),
     { st with enc.cold.entries := #[], vars := #[], vals := #[], ctys := #[] })
  if es.isEmpty then
    modify fun s => { s with vars, vals, ctys }
    return
  let mut vars := vars
  let mut vals := vals
  let mut ctys := ctys
  for (q, kids) in es do
    let kid (k : Nat) : Lean.Expr := vars[kids[k]!]!
    let cty : Lean.Expr := match q.ty with
      | .void => mkConst ``CType.void
      | .int k => mkApp (mkConst ``CType.int) (toExpr k)
      | .enum i => mkApp (mkConst ``CType.enum) (toExpr i)
      | .float k => mkApp (mkConst ``CType.float) (toExpr k)
      | .complex k => mkApp (mkConst ``CType.complex) (toExpr k)
      | .pointer _ => mkApp (mkConst ``CType.pointer) (kid 0)
      | .array _ n => mkApp2 (mkConst ``CType.array) (kid 0) (toExpr n)
      | .function (.mk _ ps v p) =>
        mkApp (mkConst ``CType.function) <|
          mkApp4 (mkConst ``FunType.mk) (kid 0)
            (listLit (mkConst ``QualType) ((List.range ps.length).map fun j => kid (j + 1)))
            (toExpr v) (toExpr p)
      | .composite i => mkApp (mkConst ``CType.composite) (toExpr i)
      | .nullptr => mkConst ``CType.nullptr
      -- The base is the entry of `QualType.ofType base`, whose `CType` is
      -- the base.
      | .atomic _ sz al => mkApp3 (mkConst ``CType.atomic) ctys[kids[0]!]! (toExpr sz) (toExpr al)
    vals := vals.push (mkApp3 (mkConst ``QualType.mk) cty (toExpr q.quals) (toExpr q.written))
    ctys := ctys.push cty
    vars := vars.push (entryVar vars.size)
  modify fun s => { s with vars, vals, ctys }

/-- The index of the type `q`'s entry, which is added (after its
components) when it is new. -/
def freezeIdx (q : QualType) : FreezeM Nat := do
  let enc ← modifyGet fun st => (st.enc, { st with enc := {} })
  let (i, enc) := (Ast.JsonCodec.typeIdx q).run enc
  modify fun st => { st with enc }
  flush
  return i

/-- The variable of the type `q`'s entry (`freezeIdx`). -/
def freezeQual (q : QualType) : FreezeM Lean.Expr := do
  let i ← freezeIdx q
  return (← get).vars[i]!

instance : Freeze QualType where
  freeze := freezeQual
  type := mkConst ``QualType

instance : Freeze FunType where
  freeze | .mk r ps v p => do
    return mkApp4 (mkConst ``FunType.mk) (← freezeQual r)
      (listLit (mkConst ``QualType) (← ps.mapM freezeQual)) (toExpr v) (toExpr p)
  type := mkConst ``FunType

/-- An unqualified type: the `CType` of its entry as `QualType.ofType`. -/
instance : Freeze CType where
  freeze t := do
    let i ← freezeIdx (.ofType t)
    return (← get).ctys[i]!
  type := mkConst ``CType

/-- The literal of `v`: a `let` for each type table entry, in index order,
around `v`'s literal, the entries' variables replaced by the `let`s'
bound variables. -/
def freezeLit {α : Type} [Freeze α] (v : α) : Lean.Expr :=
  let (body, st) := (freeze v).run {}
  let n := st.vars.size
  -- At depth `d` (inside the first `d` `let`s), the variable of entry
  -- `j < d` is the bound variable `d - 1 - j`. Neither the values nor the
  -- body have binders of their own.
  let close (d : Nat) (e : Lean.Expr) : Lean.Expr :=
    e.replace fun
      | .fvar ⟨.num `_cfrontend_type j⟩ => some (.bvar (d - 1 - j))
      | _ => none
  (List.range n).foldr (init := close n body) fun i acc =>
    .letE (.num `t i) (mkConst ``QualType) (close i st.vals[i]!) acc false

/-! ## Deriving -/

/-- The name of the generated traversal of `n`: `LeanCFrontend.Embed.freeze_A_B`
for `A.B`, a name in no namespace of `n`'s. -/
def implName (n : Name) : Name :=
  .str `LeanCFrontend.Embed ("freeze_" ++ "_".intercalate (n.components.map toString))

/-- `derive_freeze T₁ … Tₖ`: `Freeze` instances for the inductive types
`Tᵢ`, which are one mutual group (or a single type) without parameters:
each constructor `C x₁ … xₙ` is frozen as `C` applied to the literals of
its fields, which are frozen in order, each by its own type's instance (a
type of the group by the group's own). -/
syntax (name := deriveFreeze) "derive_freeze " ident+ : command

@[command_elab deriveFreeze] def elabDeriveFreeze : CommandElab := fun stx => do
  let names ← stx[1].getArgs.mapM fun id => liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let env ← getEnv
  let mut defs : Array (TSyntax `command) := #[]
  for n in names do
    let some (.inductInfo iv) := env.find? n | throwError "derive_freeze: '{n}' is not an inductive type"
    if iv.numParams != 0 || iv.numIndices != 0 || !iv.levelParams.isEmpty then
      throwError "derive_freeze: '{n}' has parameters, indices or universe parameters"
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for c in iv.ctors do
      let some (.ctorInfo cv) := env.find? c | throwError "derive_freeze: no constructor '{c}'"
      let xs := (Array.range cv.numFields).map fun i => mkIdent (Name.mkSimple s!"x{i}")
      let args ← xs.mapM fun x => `((← LeanCFrontend.Embed.freeze $x))
      let rhs ← if xs.isEmpty then `(pure (Lean.mkConst $(quote c)))
        else `(do return Lean.mkAppN (Lean.mkConst $(quote c)) #[$args,*])
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | @$(mkCIdent c):ident $xs:ident* => $rhs))
    let mut body ← `(match x with $alts:matchAlt*)
    for m in names do
      body ← `(let _ : LeanCFrontend.Embed.Freeze $(mkCIdent m) :=
          ⟨$(mkIdent (implName m)), Lean.mkConst $(quote m)⟩
        $body)
    defs := defs.push (← `(partial def $(mkIdent (`_root_ ++ implName n)):ident (x : $(mkCIdent n)) :
        LeanCFrontend.Embed.FreezeM Lean.Expr := $body))
  if defs.size == 1 then elabCommand defs[0]!
  else elabCommand (← `(mutual $defs* end))
  for n in names do
    elabCommand (← `(instance : LeanCFrontend.Embed.Freeze $(mkCIdent n) :=
      ⟨$(mkIdent (implName n)), Lean.mkConst $(quote n)⟩))

end LeanCFrontend.Embed
