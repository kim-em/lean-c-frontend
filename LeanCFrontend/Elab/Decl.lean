/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Body
import LeanCFrontend.Util.Str

/-!
# Declarations and translation units

Declarations are elaborated in order, with C11 6.2.2 linkage, the merging
of compatible redeclarations into composite types (6.2.7), tentative
definitions (6.9.2) and the inline rules of 6.7.4.

Function bodies and initialisers are elaborated from milestone 5. Until
then a function definition records the function as defined, and an
initialiser only completes an array type's length.
-/

namespace LeanCFrontend.Elab

open Syntax
open LeanCFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  CompositeId Linkage DefStatus GlobalVar FunctionDecl SymbolAttrs Program)

def elabExternal (x : ExternalDecl) : ElabM Unit := do
  match x with
  | .decl d => recovering (do let _ ← elabDeclaration d) (pure ())
  | .func f => recovering (elabFunctionDef f) (pure ())
  | .asm l _ =>
    error l.pos "unsupported.asm" "file-scope asm is not supported yet (milestone 13)"
  | .pragma l text => pragma l text
  | .empty _ => pure ()

/-- Final steps at the end of a translation unit: tentative definitions
(6.9.2p2) and the kind of definition each function has (6.7.4p7). -/
def finish : ElabM Unit := do
  let st ← get
  let mut globals := st.globals
  for i in [0:globals.size] do
    let g := globals[i]!
    if g.status == .tentative then
      match g.type.ty with
      | .array e .incomplete =>
        warn g.loc "decl.tentative-array" s!"array '{g.name}' assumed to have one element"
        globals := globals.set! i { g with type := .mk (.array e (.fixed 1)) g.type.quals g.type.written }
      | ty =>
        if (typeLayout st ty).isNone then
          error g.loc "decl.incomplete-object" s!"storage size of '{g.name}' isn't known"
  let mut functions := st.functions
  for i in [0:functions.size] do
    let f := functions[i]!
    let (externOrNonInline, defined, gnu) := st.funAux[i]?.getD (true, false, none)
    let d : Ast.FunctionDef :=
      if !defined then .none
      else if f.linkage == .internal then .internal
      else match gnu with
        | some true => .external
        | some false => .inlineOnly
        | none => if externOrNonInline then .external else .inlineOnly
    functions := functions.set! i { f with definition := d }
  set { (← get) with globals, functions }

def elabTranslationUnit (tu : TranslationUnit) : ElabM Unit := do
  for x in tu.decls do elabExternal x
  finish

/-- Elaborate a parsed translation unit. -/
def elaborate (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit) :
    Program × Array Diagnostic :=
  let st := initState opts systemFiles
  let st := match (elabTranslationUnit tu).run st with
    | .ok _ s => s
    | .error _ s => s
  ({ target := opts.target.name, composites := st.composites, enums := st.enums,
     globals := st.globals, strings := st.strings,
     -- Aliases (see `State.aliases`) are not entities of their own.
     functions := if st.aliases.isEmpty then st.functions else
       (st.functions.zipIdx.filter fun (_, i) => !st.aliases.contains i).map (·.1) },
   st.diags)

end LeanCFrontend.Elab
