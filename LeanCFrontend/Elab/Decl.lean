/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Expr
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

/-! ## The initial state -/

/-- The composite behind `__builtin_va_list`, laid out like any other. -/
def vaListComposite (t : Target) : Composite × Bool :=
  let ptr : QualType := .ofType (.pointer (.ofType .void))
  let (tag, fields) : String × List (String × QualType) := match t.vaList with
    | .sysvX86_64 =>
      ("__va_list_tag", [("gp_offset", intType .uint), ("fp_offset", intType .uint),
        ("overflow_arg_area", ptr), ("reg_save_area", ptr)])
    | .aapcs64 =>
      ("__va_list", [("__stack", ptr), ("__gr_top", ptr), ("__vr_top", ptr),
        ("__gr_offs", intType .int), ("__vr_offs", intType .int)])
  let lay (q : QualType) : ScalarLayout := match q.ty with
    | .int k => t.intLayout k
    | _ => t.pointer
  let specs := fields.map fun (_, q) =>
    let l := lay q
    ({ size := l.size, natAlign := l.align } : Layout.FieldSpec)
  let res := Layout.layout { isUnion := false, packed := false, fields := specs }
  let members := (fields.zip res.placements).toArray.map fun ((n, q), p) =>
    ({ name := some n, type := q, offset := p.start / 8 } : Member)
  ({ tag := some tag, isUnion := false, members, size := res.size, align := res.align,
     complete := true, hasFlexibleArray := false, packed := false },
   t.vaList == .sysvX86_64)

def initState (opts : Options) (systemFiles : Std.HashSet String) : State :=
  let (c, isArray) := vaListComposite opts.target
  let base : QualType := .ofType (.composite 0)
  let vaList : QualType := if isArray then .ofType (.array base (.fixed 1)) else base
  { target := opts.target, dialect := opts.dialect, opts, composites := #[c],
    vaList := vaList.withWritten (some "__builtin_va_list"), systemFiles }

/-! ## Declarations -/

def H : Hooks := hooks ()

def asmName (lit : Option StrLit) : Option String :=
  lit.bind fun l => strOfExpr? (.string default l)

def symbolAttrs (a : AttrInfo) : SymbolAttrs :=
  { sectionName := a.sectionName, aliasOf := a.aliasOf, weak := a.weak,
    visibility := a.visibility, used := a.used }

def mergeSymbolAttrs (old new : SymbolAttrs) : SymbolAttrs :=
  { sectionName := new.sectionName <|> old.sectionName, aliasOf := new.aliasOf <|> old.aliasOf,
    weak := old.weak || new.weak, visibility := new.visibility <|> old.visibility,
    used := old.used || new.used }

/-- The prior declaration of `name` with linkage that a new declaration
refers to (C11 6.2.2p4): the visible one, or one recorded with linkage. -/
def priorLinked (name : String) : ElabM (Option OrdBinding) := do
  match ← lookupOrdinary name with
  | some b@(.global _) | some b@(.function _) => return some b
  | some _ => return none
  | none => return (← get).linked[name]?

/-- The number of elements an initialiser gives an array of unknown size. -/
partial def initializerLength (elem : QualType) (init : Initializer) : ElabM (Option Nat) := do
  match init with
  | .expr (.string _ lit) =>
    if elem.ty.isInteger then
      let (units, _) ← stringUnits default lit
      return some units.size
    return some 1
  | .expr _ => return none
  | .list _ items =>
    -- A braced string literal initialises a character array.
    if h : items.size = 1 then
      if let .mk #[] (.expr (.string _ lit)) := items[0] then
        if elem.ty.isInteger then
          let (units, _) ← stringUnits default lit
          return some units.size
    let mut next : Nat := 0
    let mut len : Nat := 0
    for it in items do
      let .mk ds _ := it
      match (ds[0]? : Option Designator) with
      | some (.index l e) =>
        let v ← constInt H e "the array designator"
        if v < 0 then fail l.pos "init.designator" "negative array designator"
        next := v.toNat
      | some (.range l lo hi) =>
        let _ ← constInt H lo "the array designator"
        let v ← constInt H hi "the array designator"
        if v < 0 then fail l.pos "init.designator" "negative array designator"
        next := v.toNat
      | some (.field l _) => fail l.pos "init.designator" "field designator in an array initialiser"
      | none => pure ()
      next := next + 1
      len := max len next
    return some len

/-- The type an object definition has once its initialiser completes an
array of unknown size. -/
def completeFromInit (t : QualType) (init : Option Initializer) : ElabM QualType := do
  match t.ty, init with
  | .array e .incomplete, some i =>
    match ← initializerLength e i with
    | some n => return .mk (.array e (.fixed n)) t.quals t.written
    | none => return t
  | _, _ => return t

def objectAlign (t : QualType) (s : Specs) (a : AttrInfo) (pos : SrcPos) : ElabM Nat := do
  let st ← get
  let natural := ((typeLayout st t.ty).map (·.align)).getD
    (match t.ty with
     | .array e _ => ((typeLayout st e.ty).map (·.align)).getD 1
     | _ => 1)
  if let some al := s.alignas then
    if al != 0 && al < natural then
      error pos "decl.alignas-too-small" "_Alignas cannot reduce the alignment of an object"
  return max natural (max (s.alignas.getD 1) (a.aligned.getD 1))

/-- Declare or redeclare a function. Returns its index. -/
def declareFunction (name : String) (pos : SrcPos) (ft : FunType) (s : Specs) (a : AttrInfo)
    (asmLabel : Option String) (isDefinition : Bool) : ElabM Nat := do
  let file ← atFileScope
  if !file && s.storage == some .static then
    error pos "decl.block-static-function" s!"invalid storage class for function '{name}'"
  if s.storage == some .register || s.storage == some .auto then
    error pos "decl.function-storage" s!"invalid storage class for function '{name}'"
  let prior ← priorLinked name
  let st ← get
  let noreturn := s.noreturn || a.noreturn
  -- With `gnu_inline`, `extern inline` gives an inline definition only and
  -- plain `inline` an external definition (GCC manual, "Common Function
  -- Attributes").
  let externOrNonInline := file && (s.storage == some .extern || !s.isInline)
  let gnuDef : Option Bool :=
    if isDefinition && a.gnuInline then some !(s.storage == some .extern && s.isInline) else none
  match prior with
  | some (.function idx) =>
    let f := st.functions[idx]!
    if s.storage == some .static && f.linkage == .external then
      error pos "decl.linkage-conflict" s!"static declaration of '{name}' follows non-static declaration"
    if !compatibleFun st f.type ft then
      fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
    -- A label on a later declaration renames an earlier unlabelled one, as
    -- in GCC (glibc relies on this).
    let symbol ← match asmLabel with
      | some l =>
        if f.symbol != f.name && l != f.symbol then
          error pos "decl.asm-label" s!"conflicting assembler names for '{name}'"
        pure l
      | none => pure f.symbol
    let (ext, defined, gnu) := st.funAux[idx]?.getD (false, false, none)
    if isDefinition && defined then
      fail pos "decl.redefinition" s!"redefinition of '{name}'"
    let f' : FunctionDecl :=
     { f with
      symbol,
      type := compositeFun st f.type ft,
      isInline := f.isInline || s.isInline,
      noreturn := f.noreturn || noreturn,
      alwaysInline := f.alwaysInline || a.alwaysInline,
      noinline := f.noinline || a.noinline,
      attrs := mergeSymbolAttrs f.attrs (symbolAttrs a),
      loc := if isDefinition then pos else f.loc }
    modify fun st =>
      { st with
        functions := st.functions.set! idx f',
        funAux := st.funAux.insert idx (ext || externOrNonInline, defined || isDefinition, gnuDef <|> gnu) }
    if (← lookupOrdinaryHere name) != some (.function idx) then
      bindOrdinary name (.function idx)
    return idx
  | some (.global _) => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  | _ =>
    if let some b ← lookupOrdinaryHere name then
      if !(b matches .function _) then
        fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
    let linkage : Linkage := if s.storage == some .static then .internal else .external
    let f : FunctionDecl :=
      { name, symbol := asmLabel.getD name, type := ft, linkage, definition := .none,
        isInline := s.isInline, noreturn, alwaysInline := a.alwaysInline, noinline := a.noinline,
        attrs := symbolAttrs a, loc := pos }
    let idx := st.functions.size
    modify fun st =>
      { st with
        functions := st.functions.push f,
        linked := st.linked.insert name (.function idx),
        funAux := st.funAux.insert idx (externOrNonInline, isDefinition, gnuDef) }
    bindOrdinary name (.function idx)
    return idx

/-- Declare or redeclare an object with linkage or static storage. -/
def declareObject (name : String) (pos : SrcPos) (t : QualType) (s : Specs) (a : AttrInfo)
    (asmLabel : Option String) (init : Option Initializer) : ElabM Unit := do
  let file ← atFileScope
  if !file then
    -- Block-scope objects are elaborated with function bodies (milestone 5).
    if s.storage != some .extern then
      fail pos "unsupported.block-scope" "block-scope objects are elaborated from milestone 5"
  match s.storage with
  | some .register | some .auto =>
    fail pos "decl.file-scope-storage" s!"file-scope declaration of '{name}' specifies '{if s.storage == some .auto then "auto" else "register"}'"
  | _ => pure ()
  if t.ty.isVoid && (init.isSome || s.storage != some .extern) then
    fail pos "decl.void-object" s!"variable '{name}' declared void"
  let t ← completeFromInit t init
  let status : DefStatus :=
    if init.isSome then .definition
    else if s.storage == some .extern then .declaration
    else .tentative
  if init.isSome && s.storage == some .extern then
    warn pos "decl.extern-initialized" s!"'{name}' initialized and declared 'extern'"
  if !file && init.isSome then
    fail pos "decl.block-extern-init" s!"'{name}' has both 'extern' and an initializer"
  if status == .definition && !(← isComplete t.ty) then
    fail pos "decl.incomplete-object" s!"storage size of '{name}' isn't known"
  let align ← objectAlign t s a pos
  let prior ← priorLinked name
  let st ← get
  match prior with
  | some (.global idx) =>
    let g := st.globals[idx]!
    let linkage :=
      if s.storage == some .static then Linkage.internal
      else if s.storage == some .extern then g.linkage
      else .external
    if linkage != g.linkage then
      error pos "decl.linkage-conflict"
        (if linkage == .internal then s!"static declaration of '{name}' follows non-static declaration"
         else s!"non-static declaration of '{name}' follows static declaration")
    if !compatibleQual st g.type t then
      fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
    if g.status == .definition && status == .definition then
      fail pos "decl.redefinition" s!"redefinition of '{name}'"
    let symbol ← match asmLabel with
      | some l =>
        if g.symbol != g.name && l != g.symbol then
          error pos "decl.asm-label" s!"conflicting assembler names for '{name}'"
        pure l
      | none => pure g.symbol
    let status' := match g.status, status with
      | .definition, _ | _, .definition => DefStatus.definition
      | .tentative, _ | _, .tentative => .tentative
      | _, _ => .declaration
    let g' : GlobalVar :=
     { g with
      symbol,
      type := compositeQual st g.type t, status := status', align := max g.align align,
      attrs := mergeSymbolAttrs g.attrs (symbolAttrs a),
      loc := if status == .definition then pos else g.loc }
    modify fun st => { st with globals := st.globals.set! idx g' }
    if (← lookupOrdinaryHere name) != some (.global idx) then
      bindOrdinary name (.global idx)
  | some (.function _) => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  | _ =>
    if let some b ← lookupOrdinaryHere name then
      if !(b matches .global _) then
        fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
    let linkage : Linkage := if s.storage == some .static then .internal else .external
    let g : GlobalVar :=
      { name, symbol := asmLabel.getD name, type := t, linkage, status, threadLocal := false,
        tlsModel := a.tlsModel, align, attrs := symbolAttrs a, loc := pos }
    let idx := st.globals.size
    modify fun st =>
      { st with
        globals := st.globals.push g,
        linked := st.linked.insert name (.global idx) }
    bindOrdinary name (.global idx)

/-- Whether a declaration's specifiers declare a tag or enumeration
constants, so that it declares something without declarators. -/
def declaresTag (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ (some _) _)) => true
    | .type (.struct _ (.mk _ _ none (some _))) => true
    | .type (.enum _ _) => true
    | _ => false

def elabDeclaration (d : Syntax.Declaration) : ElabM Unit := do
  match d with
  | .staticAssert l c msg => staticAssert H l c msg
  | .mk l specs inits =>
    let s ← elabSpecs H specs l.pos inits.isEmpty .decl
    if inits.isEmpty then
      if !declaresTag specs then
        warn l.pos "decl.does-not-declare" "declaration does not declare anything"
      return
    for idecl in inits do
      recovering (go s idecl) (pure ())
where
  go (s : Specs) (idecl : InitDeclarator) : ElabM Unit := do
    let .mk l decl asmLabel attrs init := idecl
    let d ← declarator H s.type decl .decl
    let a ← processAttrs H .decl attrs (s.attrs.merge d.attrs)
    let d := { d with type := ← applyMode d.type a }
    let some (name, pos) := d.name
      | fail l.pos "decl.no-name" "declaration without a name"
    if s.storage == some .typedef then
      if init.isSome then fail pos "decl.typedef-init" s!"typedef '{name}' is initialized"
      if s.isInline || s.noreturn then
        error pos "decl.typedef-specifier" "function specifier in a typedef"
      if s.alignas.isSome then error pos "decl.typedef-alignas" "_Alignas in a typedef"
      if a.aligned.isSome then
        fail pos "unsupported.attribute" "attribute 'aligned' on a typedef is not supported"
      match ← lookupOrdinaryHere name with
      | some (.typedef old) =>
        if !old.same d.type then
          fail pos "decl.typedef-redefinition" s!"conflicting types for typedef '{name}'"
      | some _ => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
      | none => bindOrdinary name (.typedef (d.type.withWritten (some name)))
      return
    match d.type.ty with
    | .function ft =>
      if init.isSome then fail pos "decl.function-init" s!"function '{name}' is initialized like a variable"
      let _ ← declareFunction name pos ft s a (asmName asmLabel) false
    | _ =>
      if s.isInline || s.noreturn then
        error pos "decl.object-function-specifier" s!"function specifier on variable '{name}'"
      declareObject name pos d.type s a (asmName asmLabel) init

/-- A function definition. The body is elaborated from milestone 5. -/
def elabFunctionDef (f : Syntax.FunctionDef) : ElabM Unit := do
  let s ← elabSpecs H f.specs f.loc.pos false .decl
  let d ← declarator H s.type f.decl .decl
  let some (name, pos) := d.name | fail f.loc.pos "decl.no-name" "function definition without a name"
  let .function ft := d.type.ty
    | fail pos "decl.not-function" s!"'{name}' is defined like a function but is not one"
  if d.params.isNone && d.krNames.isNone then
    fail pos "decl.function-typedef" "function definition declared through a typedef"
  if s.storage == some .typedef then
    fail pos "decl.typedef-definition" "function definition declared 'typedef'"
  if !ft.ret.ty.isVoid && !(← isComplete ft.ret.ty) then
    error pos "decl.incomplete-return" "return type is an incomplete type"
  if let some ps := d.params then
    for p in ps do
      if p.name.isNone then
        if !(← isC23) then error p.pos "decl.param-name" "parameter name omitted"
      if !(← isComplete p.adjusted.ty) then
        error p.pos "decl.incomplete-param" "parameter has incomplete type"
  if !f.krDecls.isEmpty && d.krNames.isNone then
    error pos "decl.kr-declarations" "old-style parameter declarations in a prototyped definition"
  let a ← processAttrs H .decl #[] (s.attrs.merge d.attrs)
  let _ ← declareFunction name pos ft s a none true

def elabExternal (x : ExternalDecl) : ElabM Unit := do
  match x with
  | .decl d => recovering (elabDeclaration d) (pure ())
  | .func f => recovering (elabFunctionDef f) (pure ())
  | .asm l _ =>
    error l.pos "unsupported.asm" "file-scope asm is not supported yet (milestone 13)"
  | .pragma l text =>
    let words := ((LeanCFrontend.Str.trim text).map fun c => if c == '(' then ' ' else c).splitOn " "
      |>.filter (· != "")
    match words with
    | "pack" :: _ => error l.pos "unsupported.pragma-pack" "#pragma pack is not supported"
    | "weak" :: _ => error l.pos "unsupported.pragma" "#pragma weak is not supported"
    | "redefine_extname" :: _ => error l.pos "unsupported.pragma" "#pragma redefine_extname is not supported"
    | "GCC" :: "visibility" :: _ => error l.pos "unsupported.pragma" "#pragma GCC visibility is not supported"
    | "GCC" :: w :: _ =>
      if ["diagnostic", "system_header", "poison", "warning", "error", "push_options",
          "pop_options"].contains w then pure ()
      else warn l.pos "pragma.ignored" s!"#pragma {LeanCFrontend.Str.trim text} ignored"
    | "STDC" :: _ => pure ()
    | _ => warn l.pos "pragma.ignored" s!"#pragma {LeanCFrontend.Str.trim text} ignored"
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
     globals := st.globals, functions := st.functions, strings := st.strings },
   st.diags)

end LeanCFrontend.Elab
