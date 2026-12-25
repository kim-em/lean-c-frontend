/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Body
import LeanCFrontend.Link
import LeanCFrontend.TypedSource.Lower
import LeanCFrontend.Util.Str
import LeanCFrontend.Syntax.NestedTags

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
  CompositeId Linkage DefStatus GlobalVar SymbolAttrs Program)
open LeanCFrontend.TypedSource (FunctionDecl)

def elabExternal (x : ExternalDecl) : ElabM Unit := do
  match x with
  | .decl d =>
    -- The declaration owns the symbols generated in it (`freshOwned`):
    -- each declarator those of its own (`declOne`), the first those of the
    -- specifiers too (`State.owner`, counted once).
    let first : Option (String × Bool) := match d with
      | .mk _ _ inits => inits[0]?.bind fun | .mk _ _ decl _ _ init => (declaratorName decl).map (·, init.isSome)
      | .staticAssert .. => none
    let enter (st : State) : State := match first with
      | some (n, isDef) =>
        let (o, st) := st.owner n isDef
        { st with declOwner := some o, declOwnerFirst := true }
      | none => { st with declOwner := none, declOwnerFirst := false }
    whileDefining enter (fun st => { st with declOwner := none, declOwnerFirst := false })
      (recovering (do let _ ← elabDeclaration d) (pure ()))
  | .func f => recovering (elabFunctionDef f) (pure ())
  | .asm l tmpl =>
    recovering (do
      let (template, bytes) ← asmTemplate l.pos tmpl (← litDiagPos l)
      modify fun st => { st with fileAsms := st.fileAsms.push { template, bytes, loc := l.pos } }) (pure ())
  | .pragma l text =>
    elabPragma l.pos text .file
    modify fun st => { st with pragmas := st.pragmas.push { text, loc := l.pos } }
  | .empty _ => pure ()

/-- Whether a translation unit gives the symbol `sym` storage or code (for
an alias's target): an object definition or tentative definition, or a
function with a definition that emits a symbol, other than an alias. -/
def definesSymbol (globals : Array GlobalVar) (functions : Array FunctionDecl) (sym : String) : Bool :=
  globals.any (fun g => g.symbol == sym && g.status != .declaration && g.attrs.aliasOf.isNone) ||
    functions.any (fun f => f.symbol == sym && f.attrs.aliasOf.isNone &&
      (f.definition == .external || f.definition == .internal))

/-- Where the alias chain from `sym` (an alias of `target`) ends: `.ok t`
for the first symbol `t` that is not an alias, or `.error ()` when the
chain returns to a symbol it has visited (a cycle). `aliases` maps each
alias symbol to its target. -/
def aliasChainEnd (aliases : Std.HashMap String String) (sym target : String) :
    Except Unit String := Id.run do
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert sym
  let mut cur := target
  for _ in [0:aliases.size + 1] do
    if seen.contains cur then return .error ()
    match aliases[cur]? with
    | some next =>
      seen := seen.insert cur
      cur := next
    | none => return .ok cur
  return .error ()

/-- Whether the pointer constant `y` is the address of a symbol that the
program, whose declarations are merged, says may be null (an undefined
weak one, `weakUndefined`). -/
def weakAddr (st : State) (y : Ast.Expr) : Bool :=
  match ptrConst st (.ofAst y) with
  | some (.addr sym _) => weakUndefined st sym
  | _ => false

/-- The kept pointer condition of each conditional of the folded pointer
constant `e` (`foldPtrConds`, #367) whose address is that of a symbol only
a later declaration made an undefined weak one: GCC folded it as not null
where the initialiser was, and it is kept as that truth, the integer
constant 1, as an arithmetic condition is (`foldWeakInit`). -/
partial def foldWeakConds (st : State) (e : Ast.Expr) : Ast.Expr :=
  let re (n : Ast.ExprNode) : Ast.Expr := .mk n e.ty e.cat e.loc
  match e.node with
  | .cond c a b =>
    -- (Bottom up: the condition's own conditions first, so that its
    -- address is known, `(&g ? &h : 0) ? &x : 0` with both made weak.)
    let c := foldWeakConds st c
    let c := if c.ty.ty.isPointer && weakAddr st c then .mk (.intConst 1) (.ofType (.int .int)) .rvalue c.loc
      else c
    re (.cond c (foldWeakConds st a) (foldWeakConds st b))
  | .conv k x c fa rp => re (.conv k (foldWeakConds st x) c fa rp)
  | .addrOf x => re (.addrOf (foldWeakConds st x))
  | .ptrAdd p i sz sub => re (.ptrAdd (foldWeakConds st p) i sz sub)
  | .member y c i => re (.member (foldWeakConds st y) c i)
  | .deref p sb => re (.deref (foldWeakConds st p) sb)
  | _ => e

/-- Whether the folded scalar `e` has a conditional (`foldWeakConds`). -/
partial def hasCond (e : Ast.Expr) : Bool :=
  match e.node with
  | .cond .. => true
  | .conv _ x _ _ _ | .addrOf x | .member x _ _ => hasCond x
  | .ptrAdd p .. | .deref p _ => hasCond p
  | _ => false

/-- A pointer constant converted to `_Bool` in a static initialiser whose
address is that of a symbol only a later declaration made an undefined
weak one (`extern int g; _Bool b = (_Bool)&g; extern int g
__attribute__((weak));`): GCC folded it to 1 where the initialiser was, but
the program, whose declarations are merged, says the address may be null.
It is kept as that value, an integer constant (`staticScalar`). So is such
an address as the kept condition of a conditional (`foldWeakConds`). -/
def foldWeakInit (st : State) (i : TypedSource.Init) : TypedSource.Init :=
  -- (Rebuilt only when some scalar is such a conversion or has a
  -- conditional.)
  let any := i.foldLive (fun acc x => acc || match x with
    | .scalar _ v .. => v.node matches .conv .toBool .. || hasCond v
    | _ => false) false
  if !any then i else
  i.map id id (live := true) (v := fun e p =>
    -- (Bottom up, as `foldWeakConds`: the operand's conditions first.)
    let e := foldWeakConds st e
    match e.node with
    | .conv .toBool y _ _ _ =>
      if weakAddr st y then (.mk (.intConst 1) e.ty .rvalue e.loc, none) else (e, p)
    | _ => (e, p))

def foldWeakTruths : ElabM Unit := do
  let st : State ← get
  -- (Without a weak symbol, there is nothing to fold.)
  if !(st.globals.any (·.attrs.weak) || st.functions.any (·.attrs.weak)) then return
  let typedInits := st.typedInits.map fun _ (oi : TypedSource.StaticObjInit) =>
    { oi with init := foldWeakInit st oi.init }
  set { st with typedInits }

/-- Final steps at the end of a translation unit: tentative definitions
(6.9.2p2), the final alignment of each object, the kind of definition each
function has (6.7.4p7), and the checks that need the final linkage and
definitions: `inline` functions with external linkage are defined (6.7.4p7),
`weak` symbols are public, and aliases name a symbol this translation unit
defines. -/
def finish : ElabM Unit := do
  -- With `--empty-params-as-void` (#460), the calls with arguments of a
  -- function whose (last) definition has an empty `()`, wherever they are
  -- (`State.argCalls`, recorded by `callWith`).
  let st0 ← get
  for (n, pos, k) in st0.argCalls do
    if st0.emptyParamDefs.contains n then
      error pos "expr.call-args" (emptyParamsCallMessage n k)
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
    if let some l := qualLayout st g.type then
      -- An array object of at least the target's size is aligned to at
      -- least its minimum (System V AMD64 ABI §3.1.2), for the final type,
      -- unless a declaration gives it an explicit alignment, which GCC
      -- uses instead (`_Alignas(4) char a[16]` is aligned to 4).
      -- The type's alignment counts unless every declaration has an
      -- `aligned` attribute where the type is complete, which may lower
      -- the alignment (#350, `typeAlignedGlobal`).
      let natural := typeAlignedGlobal st i g
      let (minSize, arrAlign) := st.target.arrayObjectAlign
      let al := if g.type.ty.isArray && l.size ≥ minSize && g.explicitAlign.isNone then
        max l.align arrAlign else l.align
      if natural && al > g.align then globals := globals.set! i { g with align := al }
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
    -- GCC rejects `__builtin_va_arg_pack` in a definition it emits.
    if d != .inlineOnly then
      if let some (_, b, pos) := st.vaArgPackUses.find? (·.1 == f.name) then
        error pos "expr.va-arg-pack" s!"invalid use of '{b}()' in '{f.name}', which has an external definition"
    -- (Another name may define it, through an assembler name.)
    if f.isInline && f.linkage == .external && !aux.defined && !st.systemFiles.contains f.loc.file &&
        !((List.range st.functions.size).any fun j =>
          j != i && st.functions[j]!.symbol == f.symbol && (st.funAux[j]?.map (·.defined)).getD false) then
      error f.loc "decl.inline-undefined" s!"inline function '{f.name}' declared but never defined"
  -- Every alias chain must end at a symbol this translation unit defines
  -- other than as an alias; a chain that returns to itself is a cycle,
  -- which gives no symbol storage (GCC rejects both).
  let aliases : Std.HashMap String String :=
    (functions.filterMap (fun f => f.attrs.aliasOf.map (f.symbol, ·)) ++
      globals.filterMap (fun g => g.attrs.aliasOf.map (g.symbol, ·))).foldl
      (fun m (k, v) => m.insert k v) {}
  let checkAlias (name sym : String) (loc : SrcPos) (t : String) : ElabM Unit := do
    match aliasChainEnd aliases sym t with
    | .error () => error loc "decl.alias-cycle" s!"'{name}' is part of an alias cycle"
    | .ok e =>
      if !definesSymbol globals functions e then
        error loc "decl.alias-undefined" s!"'{name}' is an alias of '{t}', which is not defined here"
      -- A common symbol has no place in this unit to equate the alias to
      -- (GCC's assembler rejects it).
      else if globals.any (fun g => g.symbol == e && g.common) then
        error loc "decl.alias-common" s!"'{name}' is an alias of '{t}', which is a common symbol"
  for f in functions do
    if f.attrs.weak && f.linkage == .internal then
      error f.loc "decl.weak-internal" s!"weak declaration of '{f.name}' must be public"
    if let some t := f.attrs.aliasOf then
      checkAlias f.name f.symbol f.loc t
      -- An alias defines the function: as a definition of a builtin's
      -- name with external linkage (`elabFunctionDef`, #477), whose calls
      -- GCC 14 compiles as the builtin's or as the alias target's.
      if f.linkage == .external && builtinSpelling st.opts f.name then
        error f.loc "unsupported.builtin-redeclaration"
          s!"an alias '{f.name}' with external linkage is not supported (GCC 14 calls the built-in function '{f.name}' or the alias's target, depending on the call and the optimisation level)"
  for g in globals do
    if g.attrs.weak && g.linkage == .internal then
      error g.loc "decl.weak-internal" s!"weak declaration of '{g.name}' must be public"
    if let some t := g.attrs.aliasOf then checkAlias g.name g.symbol g.loc t
  set { (← get) with globals, functions }
  foldWeakTruths
  resolveSymbols


def elabTranslationUnit (tu : TranslationUnit) : ElabM Unit := do
  let scan ← rejects .nestedTagBody
  for x in tu.decls do
    -- A scan of the syntax tree alone, so the profile does not change how
    -- the declaration is elaborated.
    if scan then
      for (p, f) in x.stopgapUses do profileCheck p f
    elabExternal x
  finish

/-- What `elaborateFull` returns besides the program and diagnostics: the
folded constant expressions (`Options.recordFolds`) and the values of the
`constexpr` objects with static storage. -/
structure FoldRecord where
  folds : Array (Ast.Expr × Int)
  constants : Std.HashMap String Ast.StaticInit

/-- Type a parsed translation unit: the typed source tree (PLAN.md,
*Staged elaboration*), every diagnostic about the program, and what
`Options.recordFolds` records. The declarations get their scopes and
provenance from `src` (`DeclSource`: the tokens the tree was parsed
from), as each is declared; without them, none. Warning options that the
frontend refuses (`WarningOption.refusal`) are the only diagnostics, and
nothing is elaborated. -/
def typeFull (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit)
    (src : DeclSource := {}) : TypedSource.Program × Array Diagnostic × FoldRecord :=
  -- The parser's, or for a tree built otherwise, those of the tokens.
  let sections := if tu.sections.isEmpty then Syntax.sectionsOf src.tokens else tu.sections
  let st : State := { initState opts systemFiles with
    extRegions := tu.extRegions, declScopes := { source := src }, order := Ast.SectionIndex.of sections }
  -- The warning options the frontend refuses (#473) are errors before any
  -- declaration is elaborated, and none is.
  let refused := warningRefusals opts.warnings
  let st := if !refused.isEmpty then
      { st with diags := refused.map (fun (id, m) => Diagnostic.error id m), errors := refused.size }
    else match (elabTranslationUnit tu).run st with
    | .ok _ s => s
    | .error _ s => s
  -- (`findAt? 0 n` of each name's own bindings, without looking it up
  -- again, ledger 72.)
  let typedefs := st.ordinary.toArray.filterMap fun (n, l) =>
    match l.dropWhile (·.1 > 0) with
    | (0, .typedef t) :: _ => some (n, t)
    | _ => none
  let p : TypedSource.Program :=
    { target := opts.target, composites := st.composites, enums := st.enums,
      globals := st.globals, strings := st.strings,
      functions := st.functions,
      typedefs := typedefs.qsort (·.1 < ·.1), fileAsms := st.fileAsms,
      builtins := st.opts.builtins, pragmas := st.pragmas,
      sharedGlobals := st.sharedGlobals, sharedFunctions := st.sharedFunctions,
      globalInits := (Array.range st.globals.size).map (st.typedInits[·]?),
      sharedGlobalInits := (Array.range st.sharedGlobals.size).map (st.sharedTypedInits[·]?),
      earlyAtomics := !st.earlyAtomics.isEmpty, sourceOnly := st.sourceOnly,
      typeofOperands := st.typeofOperands.filterMap id,
      constExprs := TypedSource.ConstExpr.sourceOrder st.constExprs,
      writtenParts := TypedSource.WrittenPart.sourceOrder st.writtenParts, usedExternals := st.usedExternals,
      replacedFunctions := (st.replacedFunctions.qsort (·.1 < ·.1)).map (·.2),
      sections }
  (p, st.diags, { folds := st.folds, constants := st.constants })

/-- Type a parsed translation unit (`typeFull`). -/
def typeTranslationUnit (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit)
    (src : DeclSource := {}) : TypedSource.Program × Array Diagnostic :=
  let (t, ds, _) := typeFull opts systemFiles tu src
  (t, ds)

/-- Lower a typed translation unit, for the elaborator's own entry points:
a `LowerError` (a frontend bug) gives an empty program and, when typing
reported no error, the internal diagnostic. -/
def lowerOrReport (t : TypedSource.Program) (ds : Array Diagnostic) : Program × Array Diagnostic :=
  match TypedSource.lower t with
  | .ok p => (p, ds)
  | .error e =>
    ({ target := t.target.name, composites := #[], enums := #[], globals := #[], functions := #[],
       strings := #[] }, if ds.any (·.severity == .error) then ds else ds.push e.toDiagnostic)

/-- Elaborate a parsed translation unit: typing (`typeFull`), then
lowering. -/
def elaborateFull (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit)
    (src : DeclSource := {}) : Program × Array Diagnostic × FoldRecord :=
  let (t, ds, fr) := typeFull opts systemFiles tu src
  let (p, ds) := lowerOrReport t ds
  (p, ds, fr)

/-- Elaborate a parsed translation unit. -/
def elaborate (opts : Options) (systemFiles : Std.HashSet String) (tu : TranslationUnit)
    (src : DeclSource := {}) : Program × Array Diagnostic :=
  let (p, ds, _) := elaborateFull opts systemFiles tu src
  (p, ds)

end LeanCFrontend.Elab
