/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Expr
import CFrontend.Util.Str

/-!
# Declarations and translation units

Declarations are elaborated in order, with C11 6.2.2 linkage, the merging
of compatible redeclarations into composite types (6.2.7), tentative
definitions (6.9.2) and the inline rules of 6.7.4.

Function bodies and initialisers are elaborated from milestone 5. Until
then a function definition records the function as defined, and an
initialiser only completes an array type's length.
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

def H : Hooks := hooks ()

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
  | some b@(.global _) | some b@(.function _) => return some b
  | some _ => return none
  | none => return (← get).linked[name]?

def _root_.CFrontend.Syntax.Designator.loc : Designator → Syntax.Loc
  | .field l _ | .index l _ | .range l _ _ => l

/-- Whether a string literal initialises an object of type `t` (an array of
character type) directly, rather than its first element. -/
def stringInitialises (t : QualType) (e : Syntax.Expr) : Bool :=
  match t.ty, e with
  | .array el _, .string .. => el.ty.isInteger
  | _, _ => false

/-- The initialisers, from `items[i]` on, of a subobject of type `t` that
is initialised without braces of its own (C11 6.7.9p20): each scalar
consumes one item, an aggregate consumes the items for its elements or
members in order, and a braced list or a string literal for a character
array consumes one. Returns the index after them. A designator after the
first item ends the subobject: it designates a member of the enclosing
braced list. `first` says the first item's designators were already
handled. -/
partial def elidedItems (t : QualType) (items : Array InitItem) (i : Nat) (first : Bool) :
    ElabM Nat := do
  let some (.mk ds init) := items[i]? | return i
  if !first && !ds.isEmpty then return i
  match init with
  | .list .. => return i + 1
  | .expr e =>
    if stringInitialises t e then return i + 1
    match t.ty with
    | .array el (.fixed n) =>
      let mut j := i
      for k in [0:n] do
        if j ≥ items.size then break
        let j' ← elidedItems el items j (first && k == 0)
        if j' == j then break
        j := j'
      return j
    | .composite id =>
      let c ← getComposite id
      let mut j := i
      let mut k := 0
      for m in c.members do
        if j ≥ items.size then break
        -- Unnamed bit-fields are not initialised; a flexible array member
        -- is not either.
        if m.name.isNone && m.bitField.isSome then continue
        if let .array _ .incomplete := m.type.ty then continue
        let j' ← elidedItems m.type items j (first && k == 0)
        if j' == j then break
        j := j'
        k := k + 1
        -- A union is initialised through its first named member.
        if c.isUnion then break
      return j
    | _ => return i + 1

/-- The number of elements an initialiser gives an array of unknown size,
with brace elision (C11 6.7.9p20–22). -/
partial def initializerLength (elem : QualType) (init : Initializer) : ElabM (Option Nat) := do
  match init with
  | .expr e@(.string l lit) =>
    if stringInitialises (.ofType (.array elem .incomplete)) e then
      let (units, _) ← stringUnits l.pos lit
      return some units.size
    return some 1
  | .expr _ => return none
  | .list _ items =>
    -- A braced string literal initialises a character array.
    if h : items.size = 1 then
      if let .mk #[] (.expr e@(.string l lit)) := items[0] then
        if stringInitialises (.ofType (.array elem .incomplete)) e then
          let (units, _) ← stringUnits l.pos lit
          return some units.size
    let mut next : Nat := 0
    let mut len : Nat := 0
    let mut i : Nat := 0
    while h : i < items.size do
      let .mk ds _ := items[i]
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
      -- A designator naming a subobject of an element (`[1].x = 1`) leaves
      -- the position inside that element, which is only known once
      -- initialisers are elaborated.
      if ds.size > 1 && !elem.ty.isScalar then
        fail (ds[1]!).loc.pos "unsupported.initializer"
          "a nested designator in an array of unknown size is elaborated from milestone 5"
      let i' ← elidedItems elem items i true
      i := max i' (i + 1)
      next := next + 1
      len := max len next
    return some len

/-- The type an object definition has once its initialiser completes an
array of unknown size. -/
def completeFromInit (t : QualType) (init : Option Initializer) (pos : SrcPos) : ElabM QualType := do
  match t.ty, init with
  | .array e .incomplete, some i =>
    match ← initializerLength e i with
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

/-- C11 6.7.6.3p15: a prototype and an old-style definition (whose
parameter types after the default argument promotions are `kr`) agree in
the number of parameters, and each prototype parameter is compatible with
the promoted type of the corresponding identifier. -/
def krCompatible (st : State) (proto : FunType) (kr : List QualType) : Bool :=
  !proto.prototyped ||
    (!proto.variadic && proto.params.length == kr.length &&
      (proto.params.zip kr).all fun (p, q) => compatibleQual st p.unqual q.unqual)

/-- Declare or redeclare a function. Returns its index. `krParams` is given
for an old-style definition (see `FunAux.krParams`). -/
def declareFunction (name : String) (pos : SrcPos) (ft : FunType) (s : Specs) (a : AttrInfo)
    (asmLabel : Option String) (isDefinition : Bool) (krParams : Option (List QualType) := none) :
    ElabM Nat := do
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
  let prior ← priorLinked name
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
      fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
    let aux := st.funAux[idx]?.getD {}
    -- An old-style definition fixes the number and promoted types of the
    -- parameters, which a prototype on either side must agree with.
    if let some kr := aux.krParams then
      if !krCompatible st ft kr then
        fail pos "decl.conflicting-types" s!"prototype for '{name}' does not match its old-style definition"
    if let some kr := krParams then
      if !krCompatible st f.type kr then
        fail pos "decl.conflicting-types" s!"old-style definition of '{name}' does not match its prototype"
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
        krParams := krParams <|> aux.krParams,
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
        gnuInline := if s.isInline then some a.gnuInline else none, krParams,
        asmLabeled := asmLabel.isSome }
    modify fun st =>
      { st with
        functions := st.functions.push f,
        linked := st.linked.insert name (.function idx),
        funAux := st.funAux.insert idx aux }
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
  -- The identifier is in scope from the end of its declarator (C11
  -- 6.2.1p7), so its initialiser may name it (`int a[] = { [sizeof a[0]] =
  -- 7 };`): while the initialiser completes the type, the name denotes the
  -- object with its incomplete type, unless it already denotes it.
  let t ← if init.isSome && !(← isComplete t.ty) then
      match ← lookupOrdinary name with
      | some (.global _) => completeFromInit t init pos
      | _ => withScope .block do
          bindOrdinary name (.local name t)
          completeFromInit t init pos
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
        if st.asmLabeledGlobals.contains idx && l != g.symbol then
          warn pos "decl.asm-label-conflict"
            s!"assembler name '{l}' for '{name}' ignored: it conflicts with the earlier '{g.symbol}'"
          pure g.symbol
        else pure l
      | none => pure g.symbol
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
        asmLabeledGlobals := if asmLabel.isSome then st.asmLabeledGlobals.insert idx
          else st.asmLabeledGlobals }
    bindOrdinary name (.global idx)

/-- Whether a declaration's specifiers declare a tag or enumeration
constants, so that it declares something without declarators. -/
def declaresTag (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ (some _) _ _)) => true
    | .type (.struct _ (.mk _ _ none (some _) _)) => true
    | .type (.enum _ _) => true
    | _ => false

def elabDeclaration (d : Syntax.Declaration) : ElabM Unit := do
  match d with
  | .staticAssert l c msg => staticAssert H l c msg
  | .mk l specs inits =>
    -- An attribute declaration with only empty specifiers (`[[]];` or
    -- `__attribute__(());`) declares nothing and needs no diagnostic.
    if specs.isEmpty && inits.isEmpty then return
    let s ← elabSpecs H specs l.pos inits.isEmpty .decl
    if inits.isEmpty then
      if !declaresTag specs then
        warn l.pos "decl.does-not-declare" "declaration does not declare anything"
      return
    for idecl in inits do
      recovering (go s idecl) (pure ())
where
  go (s : Specs) (idecl : InitDeclarator) : ElabM Unit := do
    let .mk l lead decl asmLabel attrs0 init := idecl
    -- Attributes before the declarator apply to the declared entity, as
    -- those after it do (GCC manual, "Attribute Syntax"). Each is processed
    -- in source order, as what it declares is visible to what follows.
    let la ← processAttrs H .decl lead
    let d ← declarator H s.type decl .decl
    let a ← processAttrs H .decl attrs0 ((s.attrs.merge la).merge d.attrs)
    let d := { d with type := ← applyMode d.type a }
    let some (name, pos) := d.name
      | fail l.pos "decl.no-name" "declaration without a name"
    -- C11 6.7.6.3p3: an identifier list only in a function definition.
    if let some ns := d.krNames then
      if !ns.isEmpty then
        error pos "decl.identifier-list" "parameter names (without types) in a function declaration"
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

/-- A parameter type after the default argument promotions (C11
6.5.2.2p6), for comparing an old-style definition with a prototype. -/
def promotedParamType (st : State) (t : QualType) : QualType :=
  match t.ty with
  | .float .float => .ofType (.float .double)
  | ty => match intKindOf? st ty with
    | some k => if promoteKind st.target k == k then t.unqual else intType (promoteKind st.target k)
    | none => t.unqual

/-- The types of an old-style definition's parameters, from its declaration
list, adjusted and promoted. An identifier the list does not declare is an
`int` (implicit `int`, an error unless `-fpermissive`). Each declaration
is a parameter declaration in the scope of the definition's parameters, so
a later one sees an earlier one (`int b[sizeof a]`); it binds nothing
outside the definition. A parameter declared twice, with a storage class
other than `register`, or with an initialiser is an error (C11 6.9.1p6). -/
def krParamTypes (names : Array (String × SrcPos)) (decls : Array Syntax.Declaration) :
    ElabM (List QualType) := do
  let declared ← withScope .block do
    let mut out : Array (String × QualType) := #[]
    for dcl in decls do
      match dcl with
      | .mk l specs inits =>
        let s ← elabSpecs H specs l.pos inits.isEmpty .param
        if s.storage.isSome && s.storage != some .register then
          error l.pos "decl.param-storage" "storage class specified for a parameter"
        if s.isInline || s.noreturn || s.alignas.isSome then
          error l.pos "decl.param-specifier" "invalid specifier for a parameter"
        for idecl in inits do
          let .mk dl _ decl _ _ init := idecl
          let d ← declarator H s.type decl .param
          let some (n, np) := d.name | fail dl.pos "decl.no-name" "parameter declaration without a name"
          if init.isSome then
            error np "decl.param-init" s!"parameter '{n}' is initialized"
          if !names.any (·.1 == n) then
            error np "decl.kr-declarations" s!"declaration for parameter '{n}' but no such parameter"
          let adj := adjustParam d.type d.arrayQuals
          if (← lookupOrdinaryHere n).isSome then
            error np "decl.redeclared" s!"redefinition of parameter '{n}'"
          else
            bindOrdinary n (.local n adj)
            out := out.push (n, adj)
      | .staticAssert l c msg => staticAssert H l c msg
    pure out
  let st ← get
  let mut out : Array QualType := #[]
  for (n, np) in names do
    match declared.find? (·.1 == n) with
    | some (_, t) => out := out.push (promotedParamType st t)
    | none =>
      permissiveError np "decl.implicit-int" s!"type of '{n}' defaults to 'int'"
      out := out.push (intType .int)
  return out.toList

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
  -- An old-style definition: its parameter count and promoted types.
  let kr ← match d.krNames with
    | some names => pure (some (← krParamTypes names f.krDecls))
    | none => pure (if ft.prototyped then none else some [])
  let _ ← declareFunction name pos ft s a none true kr

def elabExternal (x : ExternalDecl) : ElabM Unit := do
  match x with
  | .decl d => recovering (elabDeclaration d) (pure ())
  | .func f => recovering (elabFunctionDef f) (pure ())
  | .asm l _ =>
    error l.pos "unsupported.asm" "file-scope asm is not supported yet (milestone 13)"
  | .pragma l text => elabPragma l.pos text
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
    -- The type may have become complete after a declaration (`struct S s;
    -- struct S { double d; };`): the alignment is that of the final type.
    let g := globals[i]!
    if let some l := typeLayout st g.type.ty then
      -- An array object of at least the target's size is aligned to at
      -- least its minimum (System V AMD64 ABI §3.1.2), for the final type.
      let (minSize, arrAlign) := st.target.arrayObjectAlign
      let al := if g.type.ty.isArray && l.size ≥ minSize then max l.align arrAlign else l.align
      if al > g.align then globals := globals.set! i { g with align := al }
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
  for f in functions do
    if f.attrs.weak && f.linkage == .internal then
      error f.loc "decl.weak-internal" s!"weak declaration of '{f.name}' must be public"
    if let some t := f.attrs.aliasOf then checkAlias f.name f.symbol f.loc t
  for g in globals do
    if g.attrs.weak && g.linkage == .internal then
      error g.loc "decl.weak-internal" s!"weak declaration of '{g.name}' must be public"
    if let some t := g.attrs.aliasOf then checkAlias g.name g.symbol g.loc t
  set { (← get) with globals, functions }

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
  let typedefs := (st.scopes[0]?.map fun sc => sc.ordinary.toArray.filterMap fun
      | (n, .typedef t) => some (n, t)
      | _ => none).getD #[]
  ({ target := opts.target.name, composites := st.composites, enums := st.enums,
     globals := st.globals, functions := st.functions, strings := st.strings,
     typedefs := typedefs.qsort (·.1 < ·.1) },
   st.diags)

end CFrontend.Elab
