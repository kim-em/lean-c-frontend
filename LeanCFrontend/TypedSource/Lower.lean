/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.ToAst
import LeanCFrontend.TypedSource.Temps
import LeanCFrontend.TypedSource.StaticData
import LeanCFrontend.Link

/-!
# Lowering

`lower` produces the elaborated AST from the typed source tree (PLAN.md,
*Staged elaboration*): the second stage of the elaborator, after typing.
It is a pure function of the tree: every diagnostic about the program has
been reported by typing, and a `LowerError` is a frontend bug (a tree that
typing does not build), which the elaboration entry points report as the
internal diagnostic `internal.lower`.

`docs/AST.md`, *The typed source tree*, lists what lowering does.
-/

namespace LeanCFrontend.TypedSource

/-- A typed source tree that lowering cannot lower: a frontend bug. -/
structure LowerError where
  msg : String
  loc : Option SrcPos := none
  deriving Repr, Inhabited, BEq

/-- The ASTs of the functions `fs`, with their temporaries named
(`nameTemps`, through the memo `c`), the memo, and whether one of them
has a hidden bound (or `b`). -/
def lowerFunctions (C : LowerCtx) (c : Ast.RenameBoundsMemo.Cache tempσ) (b : Bool)
    (fs : Array FunctionDecl) : Array Ast.FunctionDecl × Ast.RenameBoundsMemo.Cache tempσ × Bool := Id.run do
  let mut c := c
  let mut b := b
  let mut out := Array.mkEmpty fs.size
  for f in fs do
    let (a, c', b') := nameTemps c f (f.toAst C)
    c := c'
    b := b || b'
    out := out.push a
  return (out, c, b)

/-- The objects `gs` with the hidden bounds in their initialisers named
(`nameStaticTemps`, through the memo `c`). -/
def nameStatics (c : Ast.RenameBoundsMemo.Cache tempσ) (gs : Array Ast.GlobalVar) :
    Array Ast.GlobalVar × Ast.RenameBoundsMemo.Cache tempσ := Id.run do
  let mut c := c
  let mut out := Array.mkEmpty gs.size
  for g in gs do
    let (g, c') := nameStaticTemps c g
    c := c'
    out := out.push g
  return (out, c)

/-- The elaborated AST of a typed translation unit. -/
def lower (t : Program) : Except LowerError Ast.Program := do
  let C : LowerCtx := { composites := t.composites, target := t.target, enums := t.enums }
  -- The static initialisers (`StaticObjInit.lower`).
  let S : StaticCtx := { target := t.target, composites := t.composites, enums := t.enums }
  -- The tree's objects have no `init`: their initialisers are
  -- `globalInits` (`sharedGlobalInits`).
  let inits (gs : Array Ast.GlobalVar) (is : Array (Option StaticObjInit)) :
      Except LowerError (Array Ast.GlobalVar) :=
    gs.mapIdxM fun i g => do
      if g.init.isSome then
        throw { msg := s!"the object '{g.name}' of the tree has an initialiser", loc := some g.loc }
      match is[i]?.getD none with
      | none => pure g
      | some oi =>
        match oi.lower S g.type with
        | .ok gi => pure { g with init := some gi }
        | .error why => throw { msg := s!"the initialiser of '{g.name}': {why}", loc := some g.loc }
  let globals ← inits t.globals t.globalInits
  let sharedGlobals ← inits t.sharedGlobals t.sharedGlobalInits
  let (functions, c, b) := lowerFunctions C (Ast.RenameBoundsMemo.Cache.empty tempσ) false t.functions
  let (sharedFunctions, c, b) := lowerFunctions C c b t.sharedFunctions
  -- The hidden bounds in the types of static initialisers, in a program
  -- that has one (`nameStaticTemps`).
  let (globals, sharedGlobals) :=
    if !b then (globals, sharedGlobals) else
    let (globals, c) := nameStatics c globals
    (globals, (nameStatics c sharedGlobals).1)
  let p : Ast.Program :=
    { target := t.target.name, composites := t.composites, enums := t.enums,
      globals, functions, strings := t.strings, typedefs := t.typedefs, fileAsms := t.fileAsms,
      builtins := t.builtins, pragmas := t.pragmas, sharedGlobals, sharedFunctions,
      usedExternals := t.usedExternals, sections := t.sections }
  -- The atomic types formed while their bases were incomplete get their
  -- layouts (`Link.fixAtomics`).
  return if t.earlyAtomics then Link.fixAtomics p else p

/-- The internal diagnostic of a lowering failure. -/
def LowerError.toDiagnostic (e : LowerError) : Diagnostic :=
  Diagnostic.error "internal.lower"
    s!"internal error: the typed source tree cannot be lowered ({e.msg}); this is a bug in lean-cfront"
    (e.loc.map fun l => ⟨l, l⟩)

end LeanCFrontend.TypedSource
