/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Expr
import CFrontend.Util.Str

/-!
# Declaring objects and functions

C11 6.2.2 linkage, the merging of compatible redeclarations into composite
types (6.2.7), tentative definitions (6.9.2) and the inline rules of 6.7.4.
The declarations themselves are elaborated in `Elab/Body.lean`.
-/

namespace CFrontend.Elab

open Syntax
open CFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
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

def asmName (lit : Option StrLit) : Option String :=
  lit.bind fun l => strOfExpr? (.string default l)

def symbolAttrs (a : AttrInfo) : SymbolAttrs :=
  { sectionName := a.sectionName, aliasOf := a.aliasOf, weak := a.weak,
    visibility := a.visibility, used := a.used }

def maxAlign (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (max x y)
  | x, y => x <|> y

/-- The symbol attributes of a redeclaration merged with the earlier ones.
A `section` that conflicts with an earlier one is ignored with a warning,
as GCC ignores it (the earlier section is kept). -/
def mergeSymbolAttrs (pos : SrcPos) (name : String) (old new : SymbolAttrs) : ElabM SymbolAttrs := do
  if let (some a, some b) := (old.sectionName, new.sectionName) then
    if a != b then
      warn pos "attr.section-conflict"
        s!"section '{b}' of '{name}' ignored: it conflicts with the earlier section '{a}'"
  return { sectionName := old.sectionName <|> new.sectionName, aliasOf := new.aliasOf <|> old.aliasOf,
           weak := old.weak || new.weak, visibility := new.visibility <|> old.visibility,
           used := old.used || new.used }

/-- The prior declaration of `name` with linkage that a new declaration
refers to (C11 6.2.2p4): the visible one, or one recorded with linkage. -/
def priorLinked (name : String) : ElabM (Option OrdBinding) := do
  match ← lookupOrdinary name with
  | some b@(.global idx) =>
    -- A block-scope `static` object has no linkage, so it does not count
    -- (6.2.2p4).
    if ((← get).globals[idx]?.map (·.linkage)) == some .none then return (← get).linked[name]?
    return some b
  | some b@(.function _) => return some b
  | some _ => return none
  | none => return (← get).linked[name]?

/-- The entity that a declaration of `name` whose symbol (its assembler
label, or else its name) is `sym` denotes through that symbol, when no prior
declaration is found by name. As in GCC, a declaration whose assembler name
is that of an earlier function or object with linkage declares the same
entity (glibc's `__REDIRECT` declares `signal` as `__sysv_signal` this way).
The generated symbol of a string literal or of an object without linkage
does not count: it is renamed at the end (`resolveSymbols`). -/
def priorBySymbol (name : String) (pos : SrcPos) (sym : String) : ElabM (Option OrdBinding) := do
  let st ← get
  let some o := st.symbols[sym]? | return none
  let b : OrdBinding ← match o with
    | .string => return none
    | .global idx =>
      if (st.globals[idx]?.map (·.linkage)) == some .none then return none else pure (.global idx)
    | .function idx => pure (.function idx)
  if let some b' ← lookupOrdinaryHere name then
    if b' != b then
      fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  return some b

/-- Move entity `o` from symbol `old` to `new`, for a later declaration
whose assembler label renames an earlier unlabelled one. -/
def renameSymbol (name : String) (pos : SrcPos) (o : SymOwner) (old new : String) : ElabM Unit := do
  if old == new then return
  let st ← get
  -- A generated symbol is renamed at the end (`resolveSymbols`).
  let generated : SymOwner → Bool
    | .string => true
    | .global idx => (st.globals[idx]?.map (·.linkage)) == some .none
    | .function _ => false
  if let some o' := st.symbols[new]? then
    if o' != o && !generated o' then
      fail pos "decl.asm-label" s!"the assembler name '{new}' of '{name}' is already in use"
  modify fun st => { st with symbols := (st.symbols.erase old).insert new o }

/-- A later declaration of `name` whose assembler label `l` renames the
unlabelled entity `b` it redeclares, when `l` is already the symbol of
another entity of the same kind and a compatible type: the declaration
declares that entity instead, and `name` is linked to it (as in GCC, where
both declarations then denote the one symbol). glibc's `<stdlib.h>` in C23
declares `strtoq` and then `strtoll` with the label `__isoc23_strtoll`.
`compatible` decides whether the declaration's type is compatible with the
entity's. The earlier entity, if not defined, stays in the program under
its old symbol (references made before the renaming still use it).
Returns the entity the declaration declares. -/
def redirectByLabel (name : String) (b : OrdBinding) (asmLabel : Option String)
    (compatible : State → OrdBinding → Bool) : ElabM OrdBinding := do
  let st ← get
  let some l := asmLabel | return b
  let cand : Option OrdBinding := match b, st.symbols[l]? with
    | .function idx, some (.function j) =>
      match st.functions[idx]? with
      | some f =>
        if j != idx && f.symbol == f.name && f.symbol != l && !st.aliases.contains idx &&
            !st.aliases.contains j && !((st.funAux[idx]?.map (·.defined)).getD false) &&
            !((st.funAux[idx]?.map (·.asmLabeled)).getD false) then
          some (.function j)
        else none
      | none => none
    | .global idx, some (.global j) =>
      match st.globals[idx]?, st.globals[j]? with
      | some g, some g' =>
        if j != idx && g.symbol == g.name && g.symbol != l && g.status != .definition &&
            !st.asmLabeledGlobals.contains idx &&
            g'.linkage != .none then some (.global j) else none
      | _, _ => none
    | _, _ => none
  match cand with
  | some b' =>
    if compatible st b' then
      modify fun st => { st with linked := st.linked.insert name b' }
      return b'
    return b
  | none => return b

/-- Record `name` as having linkage to `b`, for a declaration found
through its symbol. -/
def linkName (name : String) (b : OrdBinding) : ElabM Unit :=
  modify fun st => if st.linked.contains name then st else { st with linked := st.linked.insert name b }

/-- The number of elements an initialiser gives an array of unknown size. -/
partial def initializerLength (H : Hooks) (elem : QualType) (init : Initializer) : ElabM (Option Nat) := do
  match init with
  | .expr (.string l lit) =>
    if elem.ty.isInteger then
      let (units, _) ← stringUnits l.pos lit
      return some units.size
    return some 1
  | .expr _ => return none
  | .list _ items =>
    -- A braced string literal initialises a character array.
    if h : items.size = 1 then
      if let .mk #[] (.expr (.string l lit)) := items[0] then
        if elem.ty.isInteger then
          let (units, _) ← stringUnits l.pos lit
          return some units.size
    if let some n ← H.arrayLength elem init then return some n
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
def completeFromInit (H : Hooks) (t : QualType) (init : Option Initializer) (pos : SrcPos) :
    ElabM QualType := do
  match t.ty, init with
  | .array e .incomplete, some i =>
    match ← initializerLength H e i with
    | some n =>
      let tg ← target
      if let some el ← layoutOf? e.ty then
        if n * el.size > tg.intMax tg.ptrdiffT then
          fail pos "decl.array-too-large" "size of array exceeds the maximum object size"
      return .mk (.array e (.fixed n)) t.quals t.written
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
  -- C11 6.7.5p2: no alignment specifier on a function. GNU `aligned` is
  -- recorded (`FunctionDecl.align`).
  if s.alignas.isSome then
    error pos "decl.alignas-function" s!"alignment specified for function '{name}'"
  -- An alias is a definition of the symbol (GCC manual, "Common Function
  -- Attributes"); it cannot also be defined normally.
  let isAlias := a.aliasOf.isSome
  if isAlias && isDefinition then
    fail pos "decl.alias-definition" s!"'{name}' defined both normally and as an alias"
  let isDefinition := isDefinition || isAlias
  let byName ← priorLinked name
  let prior ← match byName with
    | some b => some <$> redirectByLabel name b asmLabel fun st b' => match b' with
        | .function j => (st.functions[j]?.map fun g => compatibleFun st g.type ft).getD false
        | _ => false
    | none => priorBySymbol name pos (asmLabel.getD name)
  let st ← get
  let noreturn := s.noreturn || a.noreturn
  -- With `gnu_inline`, `extern inline` gives an inline definition only and
  -- plain `inline` an external definition (GCC manual, "Common Function
  -- Attributes").
  let externOrNonInline := file && (s.storage == some .extern || !s.isInline)
  let gnuDef : Option Bool :=
    if isDefinition && a.gnuInline && s.isInline then
      some !(s.storage == some .extern && s.isInline)
    else none
  match prior with
  | some (.function idx) =>
    let f := st.functions[idx]!
    if s.storage == some .static && f.linkage == .external then
      error pos "decl.linkage-conflict" s!"static declaration of '{name}' follows non-static declaration"
    if !compatibleFun st f.type ft then
      if byName.isSome then
        fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
      -- A declaration of another name and an incompatible type whose
      -- assembler name is the symbol of function `idx`: glibc declares
      -- `int stat (const char *, struct stat *) __asm__ ("stat64")` next to
      -- `int stat64 (const char *, struct stat64 *)`. GCC accepts it, and a
      -- call through the new name runs `idx`'s code; the new name is kept
      -- as an alias of `idx` with its own type (`functionDesignator`).
      if isDefinition then
        fail pos "unsupported.asm-alias-definition"
          s!"definition of '{name}', whose assembler name '{f.symbol}' is that of '{f.name}' of an incompatible type"
      let alias : FunctionDecl :=
        { name, symbol := f.symbol, type := ft, linkage := f.linkage, definition := .none,
          isInline := s.isInline, noreturn, alwaysInline := a.alwaysInline, noinline := a.noinline,
          attrs := symbolAttrs a, loc := pos }
      let aidx := st.functions.size
      modify fun st =>
        { st with
          functions := st.functions.push alias,
          linked := st.linked.insert name (.function aidx),
          aliases := st.aliases.insert aidx idx,
          funAux := st.funAux.insert aidx { externOrNonInline } }
      bindOrdinary name (.function aidx)
      return aidx
    if isDefinition && st.aliases.contains idx then
      fail pos "unsupported.asm-alias-definition"
        s!"definition of '{name}', whose assembler name '{f.symbol}' is that of a function of an incompatible type"
    -- A prototype after a K&R definition must agree with its parameters.
    if let some promoted := st.krDefs[idx]? then
      if ft.prototyped && !protoMatchesKr st ft promoted then
        fail pos "decl.conflicting-types" s!"prototype for '{name}' does not match its old-style definition"
    let aux := st.funAux[idx]?.getD {}
    -- GCC requires the `inline` declarations to agree on `gnu_inline`.
    if s.isInline then
      if let some g := aux.gnuInline then
        if g != a.gnuInline then
          fail pos "decl.gnu-inline-mismatch"
            s!"'gnu_inline' is on some inline declarations of '{name}' but not on this one"
    -- A label on a later declaration renames an earlier unlabelled one, as
    -- in GCC (glibc relies on this).
    -- A label that conflicts with one an earlier declaration gave
    -- explicitly (even one equal to the C name) is ignored with a warning,
    -- as in GCC, which keeps the first.
    let symbol ← match asmLabel with
      | some l =>
        if aux.asmLabeled && l != f.symbol then
          warn pos "decl.asm-label-conflict"
            s!"assembler name '{l}' for '{name}' ignored: it conflicts with the earlier '{f.symbol}'"
          pure f.symbol
        else pure l
      | none => pure f.symbol
    renameSymbol name pos (.function idx) f.symbol symbol
    linkName name (.function idx)
    let st ← get
    -- With `gnu_inline`, an `extern inline` body is only for inlining, so a
    -- later definition that emits the symbol may follow it (GCC manual,
    -- "Common Function Attributes"); it then decides the definition kind.
    let replacesInlineOnly := isDefinition && aux.defined && aux.gnuDef == some false &&
      gnuDef != some false && !isAlias
    if isDefinition && aux.defined && !replacesInlineOnly then
      fail pos "decl.redefinition" s!"redefinition of '{name}'"
    let f' : FunctionDecl :=
     { f with
      symbol,
      type := compositeFun st f.type ft,
      isInline := f.isInline || s.isInline,
      noreturn := f.noreturn || noreturn,
      alwaysInline := f.alwaysInline || a.alwaysInline,
      noinline := f.noinline || a.noinline,
      attrs := ← mergeSymbolAttrs pos name f.attrs (symbolAttrs a),
      align := maxAlign f.align a.aligned,
      loc := if isDefinition then pos else f.loc }
    let aux' : FunAux :=
      { externOrNonInline := aux.externOrNonInline || externOrNonInline,
        defined := aux.defined || isDefinition,
        gnuDef := if replacesInlineOnly then gnuDef else gnuDef <|> aux.gnuDef,
        gnuInline := aux.gnuInline <|> (if s.isInline then some a.gnuInline else none),
        asmLabeled := aux.asmLabeled || asmLabel.isSome }
    modify fun st =>
      { st with functions := st.functions.set! idx f', funAux := st.funAux.insert idx aux' }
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
        attrs := symbolAttrs a, align := a.aligned, loc := pos }
    let idx := st.functions.size
    let aux : FunAux :=
      { externOrNonInline, defined := isDefinition, gnuDef,
        gnuInline := if s.isInline then some a.gnuInline else none,
        asmLabeled := asmLabel.isSome }
    modify fun st =>
      { st with
        functions := st.functions.push f,
        linked := st.linked.insert name (.function idx),
        symbols := st.symbols.insert f.symbol (.function idx),
        funAux := st.funAux.insert idx aux }
    bindOrdinary name (.function idx)
    return idx

/-- Declare or redeclare an object with linkage: at file scope, or `extern`
at block scope. Returns its index in the globals. -/
def declareObject (H : Hooks) (name : String) (pos : SrcPos) (t : QualType) (s : Specs) (a : AttrInfo)
    (asmLabel : Option String) (init : Option Initializer) : ElabM Nat := do
  let file ← atFileScope
  if !file && s.storage != some .extern then
    fail pos "internal.declare-object" "declareObject on a block-scope object without linkage"
  match s.storage with
  | some .register | some .auto =>
    fail pos "decl.file-scope-storage" s!"file-scope declaration of '{name}' specifies '{if s.storage == some .auto then "auto" else "register"}'"
  | _ => pure ()
  if t.ty.isVoid && (init.isSome || s.storage != some .extern) then
    fail pos "decl.void-object" s!"variable '{name}' declared void"
  -- The identifier is in scope from the end of its declarator (C11
  -- 6.2.1p7), so its initialiser may name it (`int a[] = { [sizeof a[0]] =
  -- 7 };`): while the initialiser completes the type, the name denotes the
  -- object with its incomplete type, unless it already denotes it.
  let t ← if init.isSome && !(← isComplete t.ty) then
      match ← lookupOrdinary name with
      | some (.global _) => completeFromInit H t init pos
      | _ => withScope .block do
          bindOrdinary name (.local name t)
          completeFromInit H t init pos
    else pure t
  -- An alias is a definition of the symbol (GCC manual, "Common Variable
  -- Attributes"); it cannot also be defined normally, tentatively or not.
  -- With `static` (or `extern`) and no initialiser, the declaration is only
  -- the alias, with that linkage.
  let isAlias := a.aliasOf.isSome
  if isAlias && (init.isSome || s.storage.isNone) then
    fail pos "decl.alias-definition" s!"'{name}' defined both normally and as an alias"
  let status : DefStatus :=
    if init.isSome || isAlias then .definition
    else if s.storage == some .extern then .declaration
    else .tentative
  if init.isSome && s.storage == some .extern then
    warn pos "decl.extern-initialized" s!"'{name}' initialized and declared 'extern'"
  if !file && init.isSome then
    fail pos "decl.block-extern-init" s!"'{name}' has both 'extern' and an initializer"
  if init.isSome && !(← isComplete t.ty) then
    fail pos "decl.incomplete-object" s!"storage size of '{name}' isn't known"
  -- C11 6.9.2p3: a tentative definition with internal linkage has a
  -- complete type. GCC accepts an incomplete array as an extension (it gets
  -- one element at the end of the translation unit).
  if status == .tentative && s.storage == some .static && t.ty.isArray &&
      !(← isComplete t.ty) && !(← gnuOk pos) then
    error pos "decl.tentative-incomplete"
      s!"array size missing in '{name}': a tentative definition with internal linkage must have a complete type"
  let align ← objectAlign t s a pos
  let prior ← match ← priorLinked name with
    | some b => some <$> redirectByLabel name b asmLabel fun st b' => match b' with
        | .global j => (st.globals[j]?.map fun g => compatibleQual st g.type t).getD false
        | _ => false
    | none => priorBySymbol name pos (asmLabel.getD name)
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
        if st.asmLabeledGlobals.contains idx && l != g.symbol then
          warn pos "decl.asm-label-conflict"
            s!"assembler name '{l}' for '{name}' ignored: it conflicts with the earlier '{g.symbol}'"
          pure g.symbol
        else pure l
      | none => pure g.symbol
    renameSymbol name pos (.global idx) g.symbol symbol
    linkName name (.global idx)
    let st ← get
    if asmLabel.isSome then
      modify fun st => { st with asmLabeledGlobals := st.asmLabeledGlobals.insert idx }
    let status' := match g.status, status with
      | .definition, _ | _, .definition => DefStatus.definition
      | .tentative, _ | _, .tentative => .tentative
      | _, _ => .declaration
    let g' : GlobalVar :=
     { g with
      symbol,
      type := compositeQual st g.type t, status := status', align := max g.align align,
      attrs := ← mergeSymbolAttrs pos name g.attrs (symbolAttrs a),
      loc := if status == .definition then pos else g.loc }
    modify fun st => { st with globals := st.globals.set! idx g' }
    if (← lookupOrdinaryHere name) != some (.global idx) then
      bindOrdinary name (.global idx)
    return idx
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
        linked := st.linked.insert name (.global idx),
        symbols := st.symbols.insert g.symbol (.global idx),
        asmLabeledGlobals := if asmLabel.isSome then st.asmLabeledGlobals.insert idx
          else st.asmLabeledGlobals }
    bindOrdinary name (.global idx)
    return idx

/-- Whether a declaration's specifiers declare a tag or enumeration
constants, so that it declares something without declarators. -/
def declaresTag (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ (some _) _ _)) => true
    | .type (.struct _ (.mk _ _ none (some _) _)) => true
    | .type (.enum _ _) => true
    | _ => false

end CFrontend.Elab
