/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.ConstEval
import LeanCFrontend.Elab.Literals
import LeanCFrontend.Layout

/-!
# Elaboration of types

Declaration specifiers, declarators and type names become `QualType`s;
structure, union and enumeration specifiers add entries to the composite
and enum tables. Structures and unions are laid out by
`LeanCFrontend.Layout.layout` and nothing else.

Types and expressions are mutually recursive (array sizes, `typeof`,
`sizeof`, casts), so the functions here take the expression elaborator as
a parameter, `Hooks`.
-/

namespace LeanCFrontend.Elab

open Syntax
open LeanCFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  BitFieldLayout CompositeId EnumId Visibility TlsModel)

/-- The expression elaborator, as seen from type elaboration. -/
structure Hooks where
  /-- An expression without lvalue conversion or decay (for `typeof`). -/
  raw : Syntax.Expr → ElabM Ast.Expr
  /-- An expression as an rvalue, with lvalue conversion, decay and
  integer promotion applied (for constant expressions). -/
  rvalue : Syntax.Expr → ElabM Ast.Expr

instance : Inhabited Hooks := ⟨{ raw := fun _ => throw (), rvalue := fun _ => throw () }⟩

/-! ## Constant expressions -/

/-- The value of an elaborated integer constant expression. -/
def constValue (e : Ast.Expr) (what : String) : ElabM Int := do
  let s ← get
  if !e.ty.ty.isInteger then
    fail e.loc "const.not-integer" s!"{what} must have integer type"
  match (evalIntConst s e).run false with
  | .ok (v, ovf) =>
    if ovf then warn e.loc "const.overflow" "integer overflow in constant expression"
    return v
  | .error (.notConstant p why) =>
    fail p "const.not-constant" s!"{what} is not an integer constant expression: it contains {why}"
  | .error (.divByZero p) =>
    fail p "const.div-by-zero" "division by zero in a constant expression"

def constInt (H : Hooks) (e : Syntax.Expr) (what : String) : ElabM Int := do
  constValue (← H.rvalue e) what

/-- `_Static_assert` (C11 6.7.10). -/
def staticAssert (H : Hooks) (loc : Syntax.Loc) (cond : Syntax.Expr) (msg : Option StrLit) :
    ElabM Unit := do
  let v ← constInt H cond "the static assertion"
  if v == 0 then
    let text := match msg with
      | some m => ": \"" ++ String.ofList (m.elems.toList.filterMap fun (x : StrElem) => match x with
          | .unit u => if u < 128 then some (Char.ofNat u) else none
          | .codePoint c => some (Char.ofNat c)) ++ "\""
      | none => ""
    error loc.pos "static-assert.failed" s!"static assertion failed{text}"

/-! ## Attributes -/

/-- The attributes this frontend honours, gathered from an attribute list. -/
structure AttrInfo where
  aligned : Option Nat := none
  packed : Bool := false
  noreturn : Bool := false
  sectionName : Option String := none
  aliasOf : Option String := none
  weak : Bool := false
  visibility : Option Visibility := none
  used : Bool := false
  alwaysInline : Bool := false
  noinline : Bool := false
  gnuInline : Bool := false
  tlsModel : Option TlsModel := none
  /-- `mode`, for an integer mode: the width in bytes it selects. -/
  mode : Option (Nat × SrcPos) := none
  deriving Inhabited

def AttrInfo.merge (a b : AttrInfo) : AttrInfo where
  aligned := match a.aligned, b.aligned with
    | some x, some y => some (max x y)
    | x, y => x <|> y
  packed := a.packed || b.packed
  noreturn := a.noreturn || b.noreturn
  sectionName := b.sectionName <|> a.sectionName
  aliasOf := b.aliasOf <|> a.aliasOf
  weak := a.weak || b.weak
  visibility := b.visibility <|> a.visibility
  used := a.used || b.used
  alwaysInline := a.alwaysInline || b.alwaysInline
  noinline := a.noinline || b.noinline
  gnuInline := a.gnuInline || b.gnuInline
  tlsModel := b.tlsModel <|> a.tlsModel
  mode := b.mode <|> a.mode

/-- Where an attribute list appears. -/
inductive AttrSite where
  | decl
  | typedef
  | member
  | param
  | composite
  | enum
  | enumerator
  | pointer
  | statement
  deriving BEq, Repr

/-- `__name__` is the same attribute as `name`. -/
def normAttrName (n : String) : String :=
  if n.length > 4 && n.startsWith "__" && n.endsWith "__" then
    String.ofList ((n.toList.drop 2).take (n.length - 4))
  else n

/-- Attributes that change the ABI, the type system or the program's
behaviour, so that ignoring them would silently miscompile. -/
def rejectedAttrs : List String :=
  ["ms_abi", "sysv_abi", "regparm", "vector_size", "transparent_union",
   "scalar_storage_order", "stdcall", "fastcall", "thiscall", "cdecl", "vectorcall",
   "ms_struct", "gcc_struct", "interrupt", "naked", "ifunc", "cleanup", "constructor",
   "destructor", "weakref", "common", "copy", "target", "target_clones", "ext_vector_type",
   "sseregparm", "force_align_arg_pointer", "no_caller_saved_registers", "symver",
   "musttail", "nocf_check", "indirect_branch", "function_return", "patchable_function_entry"]

/-- C23 standard attributes, which need no warning when ignored. -/
def standardAttrs : List String :=
  ["deprecated", "fallthrough", "maybe_unused", "nodiscard", "noreturn", "_Noreturn",
   "unsequenced", "reproducible"]

def strOfExpr? : Syntax.Expr → Option String
  | .string _ lit =>
    some (String.ofList (lit.elems.toList.filterMap fun (x : StrElem) => match x with
      | .unit u => some (Char.ofNat u)
      | .codePoint c => some (Char.ofNat c)))
  | _ => none

def isPow2 (n : Nat) : Bool := n > 0 && n &&& (n - 1) == 0

def processAttr (H : Hooks) (site : AttrSite) (info : AttrInfo) (a : Syntax.Attribute) :
    ElabM AttrInfo := do
  let .mk loc ns name args std := a
  let pos := loc.pos
  let gnuNs := ns == some "gnu" || ns == some "__gnu__"
  if std && !gnuNs then
    if ns.isNone && standardAttrs.contains name then
      if name == "noreturn" || name == "_Noreturn" then return { info with noreturn := true }
      return info
    warn pos "attr.ignored" s!"attribute '{(ns.map (· ++ "::")).getD ""}{name}' ignored"
    return info
  let n := normAttrName name
  let strArg : ElabM String := do
    match args with
    | .exprs #[e] => match strOfExpr? e with
      | some s => pure s
      | none => fail pos "attr.bad-argument" s!"attribute '{n}' needs a string argument"
    | _ => fail pos "attr.bad-argument" s!"attribute '{n}' needs a string argument"
  if rejectedAttrs.contains n then
    fail pos "unsupported.attribute" s!"attribute '{n}' is not supported"
  match n with
  | "aligned" =>
    let v ← match args with
      | .none | .exprs #[] => pure (← target).biggestAlignment
      | .exprs #[e] =>
        let v ← constInt H e "the alignment"
        if v ≤ 0 || !isPow2 v.toNat then
          fail pos "attr.bad-alignment" "requested alignment is not a positive power of 2"
        pure v.toNat
      | _ => fail pos "attr.bad-argument" "attribute 'aligned' takes at most one argument"
    if site == .typedef then
      fail pos "unsupported.attribute" "attribute 'aligned' on a typedef is not supported"
    if site == .param || site == .pointer || site == .enum || site == .enumerator then
      fail pos "unsupported.attribute" "attribute 'aligned' is not supported here"
    return { info with aligned := some (max v (info.aligned.getD 1)) }
  | "packed" =>
    match site with
    | .composite => return { info with packed := true }
    | .member =>
      fail pos "unsupported.attribute" "attribute 'packed' on a member is not supported"
    | .enum => fail pos "unsupported.attribute" "attribute 'packed' on an enum is not supported"
    | _ =>
      warn pos "attr.ignored" "attribute 'packed' ignored here"
      return info
  | "noreturn" => return { info with noreturn := true }
  | "section" => return { info with sectionName := some (← strArg) }
  | "alias" => return { info with aliasOf := some (← strArg) }
  | "weak" => return { info with weak := true }
  | "visibility" =>
    let v ← match ← strArg with
      | "default" => pure Visibility.default
      | "hidden" => pure .hidden
      | "protected" => pure .protectedVis
      | "internal" => pure .internalVis
      | s => fail pos "attr.bad-argument" s!"unknown visibility '{s}'"
    return { info with visibility := some v }
  | "used" => return { info with used := true }
  | "unused" => return info
  | "mode" =>
    -- Honoured exactly for the integer modes (see docs/AST.md); any other
    -- mode changes the type in a way this frontend does not support.
    if site != .decl && site != .member then
      fail pos "unsupported.attribute" "attribute 'mode' is not supported here"
    let m ← match args with
      | .exprs #[.ident _ m] => pure (normAttrName m)
      | _ => fail pos "attr.bad-argument" "attribute 'mode' needs a machine mode"
    let t ← target
    let bytes ← match m with
      | "QI" | "byte" => pure 1
      | "HI" => pure 2
      | "SI" => pure 4
      | "DI" => pure 8
      | "word" | "pointer" => pure t.pointer.size
      | _ => fail pos "unsupported.attribute" s!"attribute 'mode({m})' is not supported"
    return { info with mode := some (bytes, pos) }
  | "always_inline" => return { info with alwaysInline := true }
  | "noinline" => return { info with noinline := true }
  | "gnu_inline" => return { info with gnuInline := true }
  | "tls_model" =>
    let m ← match ← strArg with
      | "global-dynamic" => pure TlsModel.globalDynamic
      | "local-dynamic" => pure .localDynamic
      | "initial-exec" => pure .initialExec
      | "local-exec" => pure .localExec
      | s => fail pos "attr.bad-argument" s!"unknown TLS model '{s}'"
    return { info with tlsModel := some m }
  | _ =>
    warn pos "attr.ignored" s!"attribute '{n}' ignored"
    return info

def processAttrs (H : Hooks) (site : AttrSite) (attrs : Array Syntax.Attribute)
    (info : AttrInfo := {}) : ElabM AttrInfo :=
  attrs.foldlM (processAttr H site) info

/-- Apply an integer `mode` attribute: the integer type of that width with
the same signedness, as GCC chooses it (signed char, short, int, long, and
their unsigned versions). -/
def applyMode (t : QualType) (a : AttrInfo) : ElabM QualType := do
  let some (bytes, pos) := a.mode | return t
  let tg ← target
  match t.ty with
  | .int k =>
    if k == .bool then fail pos "unsupported.attribute" "attribute 'mode' on _Bool is not supported"
    let cands := if tg.isSigned k then [IntKind.schar, .short, .int, .long]
      else [IntKind.uchar, .ushort, .uint, .ulong]
    match cands.find? (fun c => (tg.intLayout c).size == bytes) with
    | some c => return .mk (.int c) t.quals none
    | none => fail pos "unsupported.attribute" "no integer type has the size 'mode' asks for"
  | _ => fail pos "unsupported.attribute" "attribute 'mode' on a non-integer type is not supported"

/-! ## Qualifiers -/

/-- Qualifiers, and whether `_Atomic` is among them. -/
def quals (qs : Array TypeQual) : Quals × Bool := Id.run do
  let mut q : Quals := {}
  let mut atomic := false
  for x in qs do
    match x with
    | .const => q := { q with const := true }
    | .volatile => q := { q with volatile := true }
    | .restrict => q := { q with restrict := true }
    | .atomic => atomic := true
  return (q, atomic)

/-- Qualify a type. Qualifiers on an array type apply to its elements
(C11 6.7.3p9). -/
partial def qualify (t : QualType) (q : Quals) : QualType :=
  if q.isNone then t
  else match t.ty with
    | .array e n => .mk (.array (qualify e q) n) {} none
    | _ => t.addQuals q

/-- The atomic version of a type (C11 6.7.2.4, 6.7.3p3): not of an array or
function type, and, on this target, only of a complete type, whose size
and alignment the atomic type records. The qualifiers of `t` stay outside.
An atomic type stays as it is (the `_Atomic` qualifier may be repeated). -/
def makeAtomic (t : QualType) (pos : SrcPos) : ElabM QualType := do
  match t.ty with
  | .atomic .. => return t
  | .array .. => fail pos "decl.atomic-array" "'_Atomic' applied to an array type"
  | .function _ => fail pos "decl.atomic-function" "'_Atomic' applied to a function type"
  | ty =>
    match atomicOf? (← get) ty with
    | some a => return .mk a t.quals none
    | none => fail pos "unsupported.atomic-incomplete" "'_Atomic' of an incomplete type is not supported"

def checkRestrict (t : QualType) (pos : SrcPos) : ElabM Unit := do
  if t.quals.restrict then
    match t.ty.nonAtomic with
    | .pointer p => if p.ty.isFunction then
        error pos "decl.restrict" "restrict requires a pointer to an object type"
    | _ => error pos "decl.restrict" "restrict requires a pointer type"

/-! ## Declaration specifiers -/

/-- Elaborated declaration specifiers. -/
structure Specs where
  storage : Option StorageClass := none
  threadLocal : Bool := false
  /-- `constexpr` (C23 6.7.1), apart from `storage`. -/
  constexpr : Bool := false
  isInline : Bool := false
  noreturn : Bool := false
  type : QualType
  /-- GCC's `__auto_type`: `type` is a placeholder (`int`, with the
  qualifiers); the declarator's initialiser gives the type. -/
  autoType : Bool := false
  /-- The largest `_Alignas` alignment, if any (0 means none was given). -/
  alignas : Option Nat := none
  attrs : AttrInfo := {}
  pos : SrcPos
  deriving Inhabited

/-- Parameter information from a function declarator. -/
structure ParamInfo where
  name : Option String
  /-- The declared type (before adjustment), for the definition's body. -/
  declared : QualType
  /-- The adjusted type, as it appears in the function type. -/
  adjusted : QualType
  pos : SrcPos
  deriving Inhabited

/-- The result of applying a declarator to a type. -/
structure Declared where
  name : Option (String × SrcPos)
  type : QualType
  /-- For a declarator whose outermost derivation (the one nearest the
  name) is a function: its parameters. -/
  params : Option (Array ParamInfo) := none
  /-- K&R identifier list names, for the same case. -/
  krNames : Option (Array (String × SrcPos)) := none
  /-- Qualifiers inside the brackets of an outermost array derivation,
  which apply to the pointer a parameter is adjusted to. -/
  arrayQuals : Quals := {}
  attrs : AttrInfo := {}
  deriving Inhabited

/-- Whether a direct declarator is just a name (possibly parenthesised),
so a derivation applied to it is the outermost one. -/
partial def isDirectName : DirectDecl → Bool
  | .name .. | .abstract => true
  | .paren _ (.mk ptrs d) => ptrs.isEmpty && isDirectName d
  | _ => false

/-- Adjust a parameter type (C11 6.7.6.3p7–8). -/
def adjustParam (t : QualType) (arrayQuals : Quals) : QualType :=
  match t.ty with
  | .array e _ => .mk (.pointer e) arrayQuals none
  | .function _ => .ofType (.pointer t)
  | _ => t

/-- Whether a specifier list contains a structure or union specifier with
members and no tag, the form of an anonymous member (C11 6.7.2.1p13). -/
def hasAnonymousComposite (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ none (some _))) => true
    | _ => false

/-- The integer kind of an integer type. -/
def intKindOfType (t : CType) : ElabM (Option IntKind) := return intKindOf? (← get) t

mutual

/-- Elaborate declaration specifiers. `declOnly` is set when the
declaration has no declarators, which makes `struct S;` declare a new
tag in the current scope. -/
partial def elabSpecs (H : Hooks) (specs : Array DeclSpec) (pos : SrcPos) (declOnly : Bool)
    (site : AttrSite) : ElabM Specs := do
  let mut storage : Option StorageClass := none
  let mut threadLocal := false
  let mut constexpr := false
  let mut isInline := false
  let mut noreturn := false
  let mut q : Quals := {}
  let mut atomicQual : Option SrcPos := none
  let mut bases : Array (BaseTypeSpec × SrcPos) := #[]
  let mut other : Array TypeSpec := #[]
  let mut alignas : Option Nat := none
  let mut attrList : Array Syntax.Attribute := #[]
  for s in specs do
    match s with
    | .storage l sc =>
      if sc == .threadLocal then
        if threadLocal then error l.pos "decl.duplicate-specifier" "duplicate _Thread_local"
        threadLocal := true
      else if sc == .auto && (← isC23) then
        fail l.pos "unsupported.auto-type" "C23 'auto' type inference is not supported"
      else if sc == .constexpr then
        if constexpr then error l.pos "decl.duplicate-specifier" "duplicate constexpr"
        constexpr := true
      else if storage.isSome then
        error l.pos "decl.multiple-storage-classes" "multiple storage classes in declaration specifiers"
      else storage := some sc
    | .type ts =>
      match ts with
      | .base l b => bases := bases.push (b, l.pos)
      | _ => other := other.push ts
    | .qual l tq =>
      let (q', a) := quals #[tq]
      q := q.union q'
      if a then atomicQual := some l.pos
    | .func _ .inline => isInline := true
    | .func _ .noreturn => noreturn := true
    | .alignasType l tn =>
      let t ← elabTypeName H tn
      match ← layoutOf? t.ty with
      | some lay => alignas := some (max lay.align (alignas.getD 0))
      | none => error l.pos "decl.alignas-incomplete" "_Alignas of an incomplete type"
    | .alignasExpr l e =>
      let v ← constInt H e "the alignment"
      if v < 0 || (v > 0 && !isPow2 v.toNat) then
        error l.pos "decl.bad-alignment" "requested alignment is not a power of 2"
      else alignas := some (max v.toNat (alignas.getD 0))
    | .attr a => attrList := attrList.push a
  if constexpr then
    -- C23 6.7.1p2: only `auto` (not supported in C23's sense), `register`
    -- and `static` may accompany `constexpr`.
    match storage with
    | some .extern => fail pos "decl.constexpr-storage" "'constexpr' used with 'extern'"
    | some .typedef => fail pos "decl.constexpr-storage" "'constexpr' used with 'typedef'"
    | _ => pure ()
    if threadLocal then fail pos "decl.constexpr-storage" "'constexpr' used with '_Thread_local'"
    -- An underspecified declaration defines no tag and no enumeration
    -- constant (C23 6.7.1p12, 6.7.2.3).
    for sp in specs do
      match sp with
      | .type (.struct l (.mk _ _ _ (some _))) =>
        fail l.pos "decl.constexpr-tag-definition" "a structure or union defined in a constexpr declaration"
      | .type (.enum l (.mk _ _ _ (some _))) =>
        fail l.pos "decl.constexpr-tag-definition" "an enumeration defined in a constexpr declaration"
      | _ => pure ()
  if threadLocal then
    match storage with
    | none | some .static | some .extern => pure ()
    | _ => error pos "decl.thread-local-storage" "_Thread_local can only be combined with static or extern"
  let autoType := bases.any (·.1 == .autoType)
  if autoType && (bases.size != 1 || !other.isEmpty) then
    fail pos "decl.invalid-type-spec" "'__auto_type' with another type specifier"
  let base ← if autoType then pure (intType .int) else baseType H bases other pos declOnly
  let base ← match atomicQual with
    | some p => makeAtomic base p
    | none => pure base
  let ty := qualify base q
  checkRestrict ty pos
  let attrs ← processAttrs H site attrList
  return { storage, threadLocal, constexpr, isInline, noreturn, type := ty, autoType, alignas, attrs, pos }

/-- The type denoted by a list of type specifiers (C11 6.7.2p2). -/
partial def baseType (H : Hooks) (bases : Array (BaseTypeSpec × SrcPos)) (other : Array TypeSpec)
    (pos : SrcPos) (declOnly : Bool) : ElabM QualType := do
  if other.size > 1 || (other.size == 1 && !bases.isEmpty) then
    fail pos "decl.invalid-type-spec" "two or more data types in declaration specifiers"
  if h : other.size = 1 then
    return ← typeSpec H other[0] declOnly
  if bases.isEmpty then
    permissiveError pos "decl.implicit-int" "type specifier missing (implicit int is not allowed)"
    return intType .int
  let count (b : BaseTypeSpec) := (bases.filter (·.1 == b)).size
  for (b, p) in bases do
    match b with
    | .complex | .imaginary => fail p "unsupported.complex" "_Complex and _Imaginary are not supported"
    | .int128 => fail p "unsupported.int128" "__int128 is not supported"
    | .bitInt => fail p "unsupported.bitint" "_BitInt is not supported"
    | .decimalFloat => fail p "unsupported.decimal-float" "decimal floating types are not supported"
    | .autoType => fail p "unsupported.auto-type" "__auto_type is not supported"
    | _ => pure ()
  let nSigned := count .signed
  let nUnsigned := count .unsigned
  let nLong := count .long
  let bad {α} : ElabM α := fail pos "decl.invalid-type-spec" "invalid combination of type specifiers"
  if nSigned + nUnsigned > 1 || nLong > 2 then bad
  for b in [BaseTypeSpec.void, .char, .short, .int, .float, .double, .bool, .builtinVaList] do
    if count b > 1 then bad
  let sign := nSigned + nUnsigned > 0
  let others := bases.filter fun (b, _) => b != .signed && b != .unsigned && b != .long && b != .int
  let hasInt := count .int == 1
  let simple (b : BaseTypeSpec) : Bool := others.size == 1 && others[0]!.1 == b
  if simple .void && !sign && nLong == 0 && !hasInt then return .ofType .void
  if simple .bool && !sign && nLong == 0 && !hasInt then return intType .bool
  if simple .builtinVaList && !sign && nLong == 0 && !hasInt then return (← get).vaList
  if simple .float && !sign && nLong == 0 && !hasInt then return .ofType (.float .float)
  if simple .double && !sign && !hasInt then
    if nLong == 0 then return .ofType (.float .double)
    if nLong == 1 then return .ofType (.float .longDouble)
    bad
  if simple .char && nLong == 0 && !hasInt then
    return intType (if nSigned == 1 then .schar else if nUnsigned == 1 then .uchar else .char)
  if simple .short && nLong == 0 then
    return intType (if nUnsigned == 1 then .ushort else .short)
  if others.isEmpty then
    let u := nUnsigned == 1
    match nLong with
    | 0 => return intType (if u then .uint else .int)
    | 1 => return intType (if u then .ulong else .long)
    | _ => return intType (if u then .ullong else .llong)
  bad

partial def typeSpec (H : Hooks) (ts : TypeSpec) (declOnly : Bool) : ElabM QualType := do
  match ts with
  | .base l _ => fail l.pos "decl.invalid-type-spec" "unexpected type specifier"
  | .struct l spec => return .ofType (← structSpec H l.pos spec declOnly)
  | .enum l spec => return .ofType (← enumSpec H l.pos spec declOnly)
  | .typedefName l n =>
    match ← lookupOrdinary n with
    | some (.typedef t) => return t.withWritten (some n)
    | _ => fail l.pos "decl.unknown-type" s!"unknown type name '{n}'"
  | .typeofExpr _ unqual e =>
    let x ← H.raw e
    return if unqual then x.ty.unqualNonAtomic else x.ty.withWritten none
  | .typeofType _ unqual tn =>
    let t ← elabTypeName H tn
    return if unqual then t.unqualNonAtomic else t
  | .atomic l tn =>
    let t ← elabTypeName H tn
    if !t.quals.isNone || t.ty.isAtomic then
      fail l.pos "decl.atomic-qualified" "'_Atomic(T)' applied to a qualified type"
    makeAtomic t.unqual l.pos

-- ### Structures and unions

partial def structSpec (H : Hooks) (pos : SrcPos) (spec : StructSpec) (declOnly : Bool) :
    ElabM CType := do
  let .mk isUnion attrs tag members := spec
  let kw := if isUnion then "union" else "struct"
  let ai ← processAttrs H .composite attrs
  let newIncomplete : ElabM CompositeId :=
    newComposite { tag, isUnion, members := #[], size := 0, align := 1, complete := false,
                   hasFlexibleArray := false, packed := false }
  let checkKind (id : CompositeId) : ElabM Unit := do
    let c ← getComposite id
    if c.isUnion != isUnion then
      fail pos "decl.tag-kind" s!"'{tag.getD ""}' defined as the wrong kind of tag"
  match members with
  | none =>
    let some n := tag | fail pos "decl.invalid-type-spec" s!"{kw} without a tag or members"
    let found ← if declOnly then lookupTagHere n else lookupTag n
    match found with
    | some (.composite id) => checkKind id; return .composite id
    | some (.enum _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
    | none =>
      let id ← newIncomplete
      bindTag n (.composite id)
      return .composite id
  | some ms =>
    let id ← match tag with
      | some n =>
        match ← lookupTagHere n with
        | some (.composite id) =>
          checkKind id
          if (← getComposite id).complete then
            fail pos "decl.redefinition" s!"redefinition of '{kw} {n}'"
          pure id
        | some (.enum _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
        | none =>
          let id ← newIncomplete
          bindTag n (.composite id)
          pure id
      | none => newIncomplete
    let (mems, specs, flexible) ← structMembers H isUnion ms
    if mems.isEmpty && !(← isGnu) then
      error pos "decl.empty-struct" s!"{kw} has no members"
    let cspec : Layout.CompositeSpec :=
      { isUnion, packed := ai.packed, alignAttr := ai.aligned.getD 1, fields := specs.toList }
    let res := Layout.layout cspec
    let placements := res.placements.toArray
    let mut members : Array Member := #[]
    for h : i in [0:mems.size] do
      let (name, ty, isBit, signed) := mems[i]
      let p := placements[i]!
      -- An atomic object must be aligned as its type (packing could place
      -- it otherwise, and GCC then accesses it non-atomically or not at all).
      if !isBit && containsAtomic (← get) ty.ty then
        let al := ((← layoutOf? ty.ty).map (·.align)).getD 1
        if (p.start / 8) % al != 0 || res.align < al then
          fail pos "unsupported.atomic-packed" s!"an atomic member less aligned than its type is not supported"
      if isBit then
        let (uo, us) := Layout.bitFieldUnit res.size p.spec p.start
        members := members.push
          { name, type := ty, offset := p.start / 8,
            bitField := some { unitOffset := uo, unitSize := us, bitPos := p.start - 8 * uo,
                               width := p.spec.bits, signed } }
      else
        members := members.push { name, type := ty, offset := p.start / 8 }
    setComposite id { tag, isUnion, members, size := res.size, align := res.align,
                      complete := true, hasFlexibleArray := flexible, packed := ai.packed }
    return .composite id

/-- Whether an object of this type has an atomic part. -/
partial def containsAtomic (s : State) : CType → Bool
  | .atomic .. => true
  | .array e _ => containsAtomic s e.ty
  | .composite c => match s.composites[c]? with
    | some comp => comp.members.any fun m => containsAtomic s m.type.ty
    | none => false
  | _ => false

/-- Elaborate a member list: each member's name, type, whether it is a
bit-field and its signedness, with its layout description. -/
partial def structMembers (H : Hooks) (isUnion : Bool) (ms : Array StructMember) :
    ElabM (Array (Option String × QualType × Bool × Bool) × Array Layout.FieldSpec × Bool) := do
  let mut out : Array (Option String × QualType × Bool × Bool) := #[]
  let mut specs : Array Layout.FieldSpec := #[]
  let mut names : Std.HashMap String SrcPos := {}
  let mut flexible := false
  let mut flexPos : Option SrcPos := none
  let t ← target
  for m in ms do
    match m with
    | .staticAssert l c msg => staticAssert H l c msg
    | .field l sp decls =>
      if let some p := flexPos then
        fail p "decl.flexible-not-last" "flexible array member not at end of struct"
      let s ← elabSpecs H sp l.pos decls.isEmpty .member
      if s.storage.isSome || s.threadLocal || s.isInline || s.noreturn then
        error l.pos "decl.member-storage" "storage class or function specifier on a member"
      if decls.isEmpty then
        if hasAnonymousComposite sp then
          let some lay ← layoutOf? s.type.ty | fail l.pos "decl.incomplete-member" "incomplete member"
          -- Names of the anonymous member's members join this one's.
          for n in ← memberNames s.type.ty do
            if names.contains n then
              error l.pos "decl.duplicate-member" s!"duplicate member '{n}'"
            names := names.insert n l.pos
          out := out.push (none, s.type, false, false)
          specs := specs.push { size := lay.size, natAlign := lay.align,
                                explicitAlign := max (s.alignas.getD 1) (s.attrs.aligned.getD 1) }
        else
          warn l.pos "decl.does-not-declare" "declaration does not declare anything"
        continue
      for sd in decls do
        let .mk dl decl width dattrs := sd
        let d ← match decl with
          | some d => declarator H s.type d .member
          | none => pure { name := none, type := s.type }
        let ai ← processAttrs H .member dattrs (s.attrs.merge d.attrs)
        let d := { d with type := ← applyMode d.type ai }
        let explicitAlign := max (s.alignas.getD 1) (ai.aligned.getD 1)
        let mpos := (d.name.map (·.2)).getD dl.pos
        if let some (n, p) := d.name then
          if names.contains n then error p "decl.duplicate-member" s!"duplicate member '{n}'"
          names := names.insert n p
        let name := d.name.map (·.1)
        match width with
        | some we =>
          let some k ← intKindOfType d.type.ty
            | fail mpos "decl.bitfield-type" "bit-field has a non-integer type"
          let w ← constInt H we "the bit-field width"
          let maxW := if k == .bool then 1 else t.intWidth k
          if w < 0 then fail mpos "decl.bitfield-width" "negative bit-field width"
          if w > maxW then fail mpos "decl.bitfield-width" "bit-field width exceeds its type"
          if w == 0 && name.isSome then
            fail mpos "decl.bitfield-width" "zero-width bit-field with a name"
          if s.alignas.isSome then
            error mpos "decl.alignas-bitfield" "_Alignas on a bit-field"
          let lay := t.intLayout k
          out := out.push (name, d.type, true, t.isSigned k)
          specs := specs.push
            { size := lay.size, natAlign := lay.align,
              explicitAlign := ai.aligned.getD 1, bitWidth := some w.toNat, named := name.isSome }
        | none =>
          if name.isNone then
            fail mpos "decl.does-not-declare" "member has no name"
          match d.type.ty with
          | .function _ => fail mpos "decl.function-member" "member has function type"
          | .array e .incomplete =>
            if isUnion then fail mpos "decl.flexible-union" "flexible array member in a union"
            if out.isEmpty then
              fail mpos "decl.flexible-alone" "flexible array member in a struct with no named members"
            let some el ← layoutOf? e.ty | fail mpos "decl.incomplete-member" "member has incomplete type"
            flexible := true
            flexPos := some mpos
            out := out.push (name, d.type, false, false)
            specs := specs.push { size := 0, natAlign := el.align, explicitAlign }
          | ty =>
            let some lay ← layoutOf? ty
              | fail mpos "decl.incomplete-member" s!"member '{name.getD ""}' has incomplete type"
            if let .composite cid := ty then
              if (← getComposite cid).hasFlexibleArray && !(← isGnu) then
                error mpos "decl.flexible-nested" "member with a flexible array member"
            out := out.push (name, d.type, false, false)
            specs := specs.push { size := lay.size, natAlign := lay.align, explicitAlign }
  return (out, specs, flexible)

/-- The member names reachable from a composite, through anonymous
members. -/
partial def memberNames (t : CType) : ElabM (Array String) := do
  match t with
  | .composite id =>
    let c ← getComposite id
    let mut out := #[]
    for m in c.members do
      match m.name with
      | some n => out := out.push n
      | none => out := out ++ (← memberNames m.type.ty)
    return out
  | _ => return #[]

-- ### Enumerations

partial def enumSpec (H : Hooks) (pos : SrcPos) (spec : EnumSpec) (declOnly : Bool) :
    ElabM CType := do
  let .mk attrs tag underlying enumerators := spec
  let _ ← processAttrs H .enum attrs
  let t ← target
  let fixed ← match underlying with
    | none => pure none
    | some tn =>
      let ut ← elabTypeName H tn
      match ut.ty with
      | .int k => pure (some k)
      | _ => fail pos "decl.enum-underlying" "the underlying type of an enum must be an integer type"
  match enumerators with
  | none =>
    let some n := tag | fail pos "decl.invalid-type-spec" "enum without a tag or enumerators"
    let found ← if declOnly || fixed.isSome then lookupTagHere n else lookupTag n
    match found with
    | some (.enum id) =>
      let e ← getEnum id
      if let some k := fixed then
        if !e.fixedUnderlying || e.compatible != k then
          fail pos "decl.enum-underlying" s!"enum '{n}' redeclared with a different underlying type"
      return .enum id
    | some (.composite _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
    | none =>
      if let some k := fixed then
        let id ← newEnum { tag, compatible := k, fixedUnderlying := true, enumerators := #[],
                           complete := true }
        bindTag n (.enum id)
        return .enum id
      if !(← isGnu) then
        error pos "decl.enum-forward" s!"forward reference to 'enum {n}'"
      let id ← newEnum { tag, compatible := .uint, fixedUnderlying := false, enumerators := #[],
                         complete := false }
      bindTag n (.enum id)
      return .enum id
  | some list =>
    let id ← match tag with
      | some n =>
        match ← lookupTagHere n with
        | some (.enum id) =>
          let e ← getEnum id
          if !e.enumerators.isEmpty || (e.complete && !e.fixedUnderlying) then
            fail pos "decl.redefinition" s!"redefinition of 'enum {n}'"
          if e.fixedUnderlying && fixed != some e.compatible then
            fail pos "decl.enum-underlying" s!"enum '{n}' redeclared with a different underlying type"
          pure id
        | some (.composite _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
        | none =>
          let id ← newEnum
            { tag, compatible := fixed.getD .uint,
              fixedUnderlying := fixed.isSome, enumerators := #[], complete := fixed.isSome }
          bindTag n (.enum id)
          pure id
      | none =>
        newEnum { tag, compatible := fixed.getD .uint, fixedUnderlying := fixed.isSome,
                  enumerators := #[], complete := fixed.isSome }
    let enumTy : QualType := .ofType (.enum id)
    let mut values : Array (String × Int) := #[]
    let mut prev : Option (Int × IntKind) := none
    let c23 ← isC23
    let gnu ← isGnu
    for en in list do
      let .mk l name eattrs value := en
      let _ ← processAttrs H .enumerator eattrs
      let (v, vk) ← match value with
        | some e =>
          let x ← H.rvalue e
          let v ← constValue x "the enumerator value"
          let k := (intKindOf? (← get) x.ty.ty).getD .int
          pure (v, k)
        | none =>
          match prev with
          | none => pure (0, IntKind.int)
          | some (p, pk) =>
            let v := p + 1
            if let some k := fixed then
              if !fitsIn t k v then
                fail l.pos "enum.overflow" s!"overflow in enumeration value '{name}'"
            let k := if fitsIn t pk v then pk else
              ([IntKind.int, .uint, .long, .ulong, .llong, .ullong].find? (fitsIn t · v)).getD .ullong
            if !fitsIn t k v then
              fail l.pos "enum.overflow" s!"overflow in enumeration value '{name}'"
            pure (v, k)
      let ty ← match fixed with
        | some k =>
          if !fitsIn t k v then
            fail l.pos "enum.value-out-of-range" s!"enumerator value for '{name}' is not representable in the underlying type"
          pure enumTy
        | none =>
          if fitsIn t .int v then pure (intType .int)
          else
            if !c23 then
              if gnu then
                warn l.pos "enum.value-out-of-range" s!"enumerator value for '{name}' is outside the range of int"
              else
                error l.pos "enum.value-out-of-range" s!"enumerator value for '{name}' is outside the range of int"
            pure (intType vk)
      if (← lookupOrdinaryHere name).isSome then
        error l.pos "decl.redeclared" s!"redeclaration of '{name}'"
      bindOrdinary name (.enumConst v ty)
      values := values.push (name, v)
      prev := some (v, (intKindOf? (← get) ty.ty).getD vk)
    -- The compatible type: as GCC chooses it (see docs/AST.md).
    let compat ← match fixed with
      | some k => pure k
      | none =>
        let lo := values.foldl (fun m (_, v) => min m v) 0
        let hi := values.foldl (fun m (_, v) => max m v) 0
        let cands := if lo ≥ 0 then [IntKind.uint, .ulong, .ullong] else [IntKind.int, .long, .llong]
        match cands.find? (fun k => fitsIn t k lo && fitsIn t k hi) with
        | some k => pure k
        | none => fail pos "enum.value-out-of-range" "enumeration values do not fit any integer type"
    let allInt := values.all fun (_, v) => fitsIn t .int v
    setEnum id { tag, compatible := compat, fixedUnderlying := fixed.isSome,
                 enumerators := values, complete := true,
                 constantsHaveEnumType := fixed.isSome || !allInt }
    if fixed.isNone && !allInt then
      for (n, v) in values do bindOrdinary n (.enumConst v enumTy)
    return .enum id

-- ### Declarators

/-- Apply a declarator to a type. -/
partial def declarator (H : Hooks) (t : QualType) (d : Declarator) (site : AttrSite) :
    ElabM Declared := do
  let .mk ptrs dd := d
  let mut t := t
  for p in ptrs do
    let .mk l qs pattrs := p
    let _ ← processAttrs H .pointer pattrs
    let (q, a) := quals qs
    t := .mk (.pointer t) {} none
    if a then t ← makeAtomic t l.pos
    t := t.addQuals q
    checkRestrict t l.pos
  directDecl H t dd site

partial def directDecl (H : Hooks) (t : QualType) (dd : DirectDecl) (site : AttrSite) :
    ElabM Declared := do
  match dd with
  | .name l n attrs =>
    let ai ← processAttrs H site attrs
    return { name := some (n, l.pos), type := t, attrs := ai }
  | .abstract => return { name := none, type := t }
  | .paren attrs d =>
    let ai ← processAttrs H site attrs
    let r ← declarator H t d site
    return { r with attrs := r.attrs.merge ai }
  | .array l inner qs isStatic size attrs =>
    let _ ← processAttrs H .pointer attrs
    let pos := l.pos
    match t.ty with
    | .function _ => fail pos "decl.array-of-functions" "declaration of an array of functions"
    | .atomic base _ al =>
      -- GCC lays out an array of an atomic structure or union whose atomic
      -- type is more aligned than the non-atomic one with the non-atomic
      -- alignment (its elements are then not aligned as their type), and
      -- differently by version for a typedef'd element type.
      if ((← layoutOf? base).map (·.align)).getD al < al then
        fail pos "unsupported.atomic-array-alignment"
          "an array of an atomic type more aligned than its non-atomic type is not supported"
    | _ => pure ()
    match ← layoutOf? t.ty with
    | none => fail pos "decl.array-incomplete-element" s!"array type has incomplete element type '{← showType t}'"
    | some l =>
      -- Only an over-aligned typedef can make the size not a multiple of
      -- the alignment; GCC rejects arrays of it.
      if l.size % l.align != 0 then
        fail pos "decl.array-alignment" "alignment of array elements is greater than element size"
    let len ← match size with
      | .none => pure ArrayLen.incomplete
      | .star => fail pos "unsupported.vla" "variable length arrays are not supported yet (milestone 10)"
      | .expr e =>
        let x ← H.rvalue e
        if !x.ty.ty.isInteger then
          fail pos "decl.array-size-type" "size of array has non-integer type"
        let s ← get
        match (evalIntConst s x).run false with
        | .error (.divByZero p) => fail p "const.div-by-zero" "division by zero in the array size"
        | .ok (_, true) =>
          -- GCC does not treat a size whose evaluation overflows as an
          -- integer constant expression: the array is variably modified,
          -- an error at file scope.
          fail pos "decl.array-size-overflow"
            "integer overflow in the array size, so it is not an integer constant expression"
        | .ok (v, false) =>
          if v < 0 then fail pos "decl.array-size-negative" "size of array is negative"
          if v == 0 && !(← isGnu) then
            error pos "decl.array-size-zero" "zero-size array"
          pure (ArrayLen.fixed v.toNat)
        | .error _ =>
          fail pos "unsupported.vla" "variable length arrays are not supported yet (milestone 10)"
    let (aq, aa) := quals qs
    if aa then
      fail pos "unsupported.atomic-array-parameter" "'_Atomic' in the brackets of an array parameter is not supported"
    let outer := isDirectName inner
    if (!aq.isNone || isStatic) && !(outer && site == .param) then
      error pos "decl.array-qualifier" "qualifiers or 'static' in an array declarator outside a parameter"
    let r ← directDecl H (.ofType (.array t len)) inner site
    return if outer then { r with arrayQuals := aq } else r
  | .func l inner ps attrs =>
    let pos := l.pos
    let ai ← processAttrs H .decl attrs
    match t.ty with
    | .function _ => fail pos "decl.function-returning-function" "function cannot return a function"
    | .array .. => fail pos "decl.function-returning-array" "function cannot return an array"
    | _ => pure ()
    let ret := t.unqual.withWritten t.written
    let (ft, infos, kr) ← funParams H ret ps pos
    let r ← directDecl H (.ofType (.function ft)) inner site
    let r := { r with attrs := r.attrs.merge ai }
    if isDirectName inner then
      return { r with params := some infos, krNames := kr }
    return r

/-- Elaborate a parameter list into a function type. -/
partial def funParams (H : Hooks) (ret : QualType) (ps : Params) (pos : SrcPos) :
    ElabM (FunType × Array ParamInfo × Option (Array (String × SrcPos))) := do
  match ps with
  | .empty =>
    -- C23: `()` is `(void)`.
    return (.mk ret [] false (← isC23), #[], none)
  | .identList names =>
    if (← isC23) then
      fail pos "decl.identifier-list" "identifier lists are not allowed in C23"
    return (.mk ret [] false false, #[], some (names.map fun (l, n) => (n, l.pos)))
  | .prototype params variadic =>
    withScope .prototype do
      let mut infos : Array ParamInfo := #[]
      let n := params.size
      for h : i in [0:n] do
        let .mk l specs decl := params[i]
        let s ← elabSpecs H specs l.pos false .param
        if (s.storage.isSome && s.storage != some .register) || s.threadLocal then
          error l.pos "decl.param-storage" "invalid storage class for a parameter"
        if s.isInline || s.noreturn || s.alignas.isSome then
          error l.pos "decl.param-specifier" "invalid specifier for a parameter"
        let d ← declarator H s.type decl .param
        let dpos := (d.name.map (·.2)).getD l.pos
        if d.type.ty.isVoid then
          if n == 1 && d.name.isNone && !variadic && d.type.quals.isNone && d.type.written.isNone then
            return (.mk ret [] false true, #[], none)
          if n == 1 && d.name.isNone && !variadic && d.type.quals.isNone then
            return (.mk ret [] false true, #[], none)
          fail dpos "decl.void-param" "parameter has type void"
        let adj := adjustParam d.type d.arrayQuals
        if let some (nm, p) := d.name then
          if (← lookupOrdinaryHere nm).isSome then
            error p "decl.redeclared" s!"redefinition of parameter '{nm}'"
          bindOrdinary nm (.local nm d.type)
        infos := infos.push { name := d.name.map (·.1), declared := d.type, adjusted := adj, pos := dpos }
      let ft : FunType := .mk ret (infos.toList.map fun i => i.adjusted.unqual.withWritten i.adjusted.written) variadic true
      return (ft, infos, none)

partial def elabTypeName (H : Hooks) (tn : TypeName) : ElabM QualType := do
  let .mk l specs decl := tn
  let s ← elabSpecs H specs l.pos false .decl
  if s.storage.isSome || s.threadLocal || s.constexpr then
    error l.pos "decl.typename-storage" "storage class in a type name"
  let d ← declarator H s.type decl .decl
  return d.type

end

end LeanCFrontend.Elab
