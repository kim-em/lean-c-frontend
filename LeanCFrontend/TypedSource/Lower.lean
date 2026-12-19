/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.ToAst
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

/-- The elaborated AST of a typed translation unit. -/
def lower (t : Program) : Except LowerError Ast.Program :=
  let C : LowerCtx := { composites := t.composites, target := t.target }
  -- The static initialisers (`StaticObjInit.lower`).
  let S : StaticCtx := { target := t.target, composites := t.composites, enums := t.enums }
  let inits (gs : Array Ast.GlobalVar) (is : Array (Option StaticObjInit)) : Array Ast.GlobalVar :=
    gs.mapIdx fun i g => { g with init := (is[i]?.getD none).map (·.lower S g.type) }
  let p : Ast.Program :=
    { target := t.target.name, composites := t.composites, enums := t.enums,
      globals := inits t.globals t.globalInits, functions := t.functions.map (·.toAst C),
      strings := t.strings, typedefs := t.typedefs, fileAsms := t.fileAsms, builtins := t.builtins,
      pragmas := t.pragmas, sharedGlobals := inits t.sharedGlobals t.sharedGlobalInits,
      sharedFunctions := t.sharedFunctions.map (·.toAst C) }
  -- The atomic types formed while their bases were incomplete get their
  -- layouts (`Link.fixAtomics`).
  .ok (if t.earlyAtomics then Link.fixAtomics p else p)

/-- The internal diagnostic of a lowering failure. -/
def LowerError.toDiagnostic (e : LowerError) : Diagnostic :=
  Diagnostic.error "internal.lower"
    s!"internal error: the typed source tree cannot be lowered ({e.msg}); this is a bug in lean-cfront"
    (e.loc.map fun l => ⟨l, l⟩)

end LeanCFrontend.TypedSource
