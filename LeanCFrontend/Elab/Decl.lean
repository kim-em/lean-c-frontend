/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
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

/-- Whether a translation unit defines the symbol `sym` (for an alias's
target): an object definition or tentative definition, or a function with
a definition that emits a symbol. -/
def definesSymbol (globals : Array GlobalVar) (functions : Array FunctionDecl) (sym : String) : Bool :=
  globals.any (fun g => g.symbol == sym && g.status != .declaration) ||
    functions.any (fun f => f.symbol == sym && (f.definition == .external || f.definition == .internal))

/-- Final steps at the end of a translation unit: tentative definitions
(6.9.2p2), the final alignment of each object, the kind of definition each
function has (6.7.4p7), and the checks that need the final linkage and
definitions: `inline` functions with external linkage are defined (6.7.4p7),
`weak` symbols are public, and aliases name a symbol this translation unit
defines. -/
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
      -- Its zero initialiser is placed as an explicit one would be.
      globals := globals.modify i fun g => { g with readOnly := isReadOnlyObject st g.type }
    -- The type may have become complete after a declaration (`struct S s;
    -- struct S { double d; };`): the alignment is that of the final type.
    let g := globals[i]!
    if let some l := typeLayout st g.type.ty then
      if l.align > g.align then globals := globals.set! i { g with align := l.align }
  let mut functions := st.functions
  for i in [0:functions.size] do
    let f := functions[i]!
    let aux := st.funAux[i]?.getD { externOrNonInline := true }
    let d : Ast.FunctionDef :=
      if !aux.defined then .none
      else if f.linkage == .internal then .internal
      else if f.attrs.aliasOf.isSome then .external
      else match aux.gnuDef with
        | some true => .external
        | some false => .inlineOnly
        | none => if aux.externOrNonInline then .external else .inlineOnly
    functions := functions.set! i { f with definition := d }
    if f.isInline && f.linkage == .external && !aux.defined && !st.systemFiles.contains f.loc.file then
      error f.loc "decl.inline-undefined" s!"inline function '{f.name}' declared but never defined"
  for f in functions do
    if f.attrs.weak && f.linkage == .internal then
      error f.loc "decl.weak-internal" s!"weak declaration of '{f.name}' must be public"
    if let some t := f.attrs.aliasOf then
      if !definesSymbol globals (functions.filter (·.symbol != f.symbol)) t then
        error f.loc "decl.alias-undefined" s!"'{f.name}' is an alias of '{t}', which is not defined here"
  for g in globals do
    if g.attrs.weak && g.linkage == .internal then
      error g.loc "decl.weak-internal" s!"weak declaration of '{g.name}' must be public"
    if let some t := g.attrs.aliasOf then
      if !definesSymbol (globals.filter (·.symbol != g.symbol)) functions t then
        error g.loc "decl.alias-undefined" s!"'{g.name}' is an alias of '{t}', which is not defined here"
  set { (← get) with globals, functions }
  resolveSymbols

def elabTranslationUnit (tu : TranslationUnit) : ElabM Unit := do
  for x in tu.decls do elabExternal x
  finish

/-- Elaborate a parsed translation unit. -/
def elaborate (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit) :
    Program × Array Diagnostic :=
  let st := { initState opts systemFiles with extRegions := tu.extRegions }
  let st := match (elabTranslationUnit tu).run st with
    | .ok _ s => s
    | .error _ s => s
  let typedefs := st.ordinary.toArray.filterMap fun (n, _) =>
    match st.ordinary.findAt? 0 n with
    | some (.typedef t) => some (n, t)
    | _ => none
  ({ target := opts.target.name, composites := st.composites, enums := st.enums,
     globals := st.globals, strings := st.strings,
     -- Aliases (see `State.aliases`) are not entities of their own.
     functions := if st.aliases.isEmpty then st.functions else
       (st.functions.zipIdx.filter fun (_, i) => !st.aliases.contains i).map (·.1),
     typedefs := typedefs.qsort (·.1 < ·.1) },
   st.diags)

end LeanCFrontend.Elab
