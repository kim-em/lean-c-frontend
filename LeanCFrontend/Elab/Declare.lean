/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Expr
import LeanCFrontend.Util.Str

/-!
# Declaring objects and functions

C11 6.2.2 linkage, the merging of compatible redeclarations into composite
types (6.2.7), tentative definitions (6.9.2) and the inline rules of 6.7.4.
The declarations themselves are elaborated in `Elab/Body.lean`.
-/

namespace LeanCFrontend.Elab

open Syntax
open LeanCFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  CompositeId Linkage DefStatus GlobalVar SymbolAttrs Program)
open LeanCFrontend.TypedSource (FunctionDecl)

/-! ## The initial state -/

/-- The composite behind `__builtin_va_list`, laid out like any other, its
members as those of the written-out structure. -/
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
  let abi : Layout.LayoutAbi := match t.compositeLayout with
    | .sysv => .sysv
    | .aapcs64 => .aapcs64
  let res := Layout.layout { isUnion := false, packed := false, fields := specs, abi }
  -- Each member's alignment is as for a member of a written-out structure
  -- (`Member.align`, as `Elab/Types.lean` sets it): its type's, the
  -- structure not being packed (#420).
  let members := (fields.zip res.placements).toArray.map fun ((n, q), p) =>
    ({ name := some n, type := q, offset := p.start / 8,
       align := p.spec.effAlign (p.spec.isPacked false) } : Member)
  ({ tag := some tag, isUnion := false, members, size := res.size, align := res.align,
     complete := true, hasFlexibleArray := false, packed := false },
   t.vaList == .sysvX86_64)

def initState (opts : Options) (systemFiles : Std.HashSet String) : State :=
  let (c, isArray) := vaListComposite opts.target
  let base : QualType := .ofType (.composite 0)
  let vaList : QualType := if isArray then .ofType (.array base (.fixed 1)) else base
  { target := opts.target, dialect := opts.dialect, opts, composites := #[c],
    vaList := vaList.withWritten (some "__builtin_va_list"), systemFiles,
    adjustedNames := withAdjusted {} "__builtin_va_list" vaList }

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
with linkage refers to, and whether no declaration of `name` with linkage
is visible, so that the new one has external linkage (`linkedDecl`, C11
6.2.2p4). When a declaration of `name` without linkage is in this very
scope, none: the new declaration conflicts with it (6.7p3), as the caller
reports, whatever other declaration of `name` has linkage. -/
def priorLinked (name : String) : ElabM (Option OrdBinding × Bool) := do
  let (prior, external) ← linkedDecl name
  if external && (← lookupOrdinaryHere name).isSome then return (none, true)
  return (prior, external)

/-- Record `o` as the entity of symbol `new` (formerly `old`), for a later
declaration whose assembler label renames an earlier unlabelled one. Other
entities may share the symbol: each C name is its own entity, and
`resolveSymbols` makes the entities of a symbol one at the end. -/
def renameSymbol (o : SymOwner) (old new : String) : ElabM Unit := do
  if old == new then return
  modify fun st =>
    let st := (st.noteSymbol old).noteSymbol new
    let symbols := if st.symbols[old]? == some o then st.symbols.erase old else st.symbols
    { st with symbols := if symbols.contains new then symbols else symbols.insert new o }

/-- Record `name` as having linkage to `b`, for a declaration found
through its symbol. -/
def linkName (name : String) (b : OrdBinding) : ElabM Unit :=
  modify fun st => if st.linked.contains name then st else
    let st := if b matches .global _ then st.noteLinked name else st
    { st with linked := st.linked.insert name b }

/-- The number of elements an initialiser gives an array of unknown size. -/
partial def initializerLength (H : Hooks) (elem : QualType) (init : Initializer) : ElabM (Option Nat) := do
  match init with
  | .expr e =>
    let some (l, lit) := e.initString? | return none
    -- Its code units and the terminating null, without the diagnostics
    -- of `stringUnits`, which `stringInitFor?` gives when it initialises
    -- the array: once, as GCC 14 (#628).
    if elem.ty.isInteger then return some (stringLength lit)
    return some 1
  | .list _ items =>
    -- A braced string literal initialises a character array.
    if h : items.size = 1 then
      if let .mk #[] (.expr e) := items[0] then
        if let some (l, lit) := e.initString? then
          if elem.ty.isInteger then return some (stringLength lit)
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

/-- `t`, an array of unknown size, with the `n` elements its initialiser
gives it. -/
def completeArrayTo (t : QualType) (n : Nat) (pos : SrcPos) : ElabM QualType := do
  let .array e _ := t.ty | return t
  let tg ← target
  if let some el ← layoutOf? e.ty then
    if n * el.size > tg.intMax tg.ptrdiffT then
      fail pos "decl.array-too-large" "size of array exceeds the maximum object size"
  return .mk (.array e (.fixed n)) t.quals t.written

/-- The type an array of unknown size `t` is typed against when a braced
list completes it (C11 6.7.9p22): one long enough for any initialiser
(longer than any designator the target's objects allow, so that a length
too large is `decl.array-too-large` once it is known), so
that the list is typed once, in source order, the length being that of
the result (`ITree.arrayLength`). `none` for any other type or
initialiser. -/
def unboundedFor? (t : QualType) (init : Initializer) : Option QualType :=
  match t.ty, init with
  | .array e .incomplete, .list .. => some (.mk (.array e (.fixed (2 ^ 64))) t.quals none)
  | _, _ => none

/-- The type an object definition has once its initialiser completes an
array of unknown size. -/
def completeFromInit (H : Hooks) (t : QualType) (init : Option Initializer) (pos : SrcPos) :
    ElabM QualType := do
  match t.ty, init with
  | .array e .incomplete, some i =>
    match ← initializerLength H e i with
    | some n => completeArrayTo t n pos
    | none => return t
  | _, _ => return t

def objectAlign (t : QualType) (s : Specs) (a : AttrInfo) (pos : SrcPos)
    (incompleteAt : Bool := false) : ElabM Nat := do
  let st ← get
  -- With the alignment of an aligned typedef (`Quals.align`).
  let natural := (qualAlign? st t).getD
    (match t.ty with
     | .array e _ => (qualAlign? st e).getD 1
     | _ => 1)
  if let some al := s.alignas then
    if al != 0 && al < natural then
      error pos "decl.alignas-too-small" "_Alignas cannot reduce the alignment of an object"
  match a.aligned with
  | some v =>
    -- Not where the declaration's type was incomplete, its array bound
    -- given by the initialiser (`incompleteAt`): GCC 14 aligns `long a[]
    -- __attribute__((aligned(2))) = {1};` to 8, at any scope (#350 review).
    if incompleteAt then return max natural (max (s.alignas.getD 1) v)
    -- GCC lets `aligned` on an object (not on a type or a member) lower its
    -- alignment below its type's (#350, GCC 14 on x86-64 and AArch64): `long
    -- a __attribute__((aligned(4)));` is aligned to 4. `_Alignas` may not
    -- lower it (C17 6.7.5p4, above), and the larger of the two applies.
    let al := max (s.alignas.getD 1) v
    if al < natural && t.ty.isVLA then
      fail pos "unsupported.attribute"
        s!"attribute 'aligned' lowering the alignment of a variable length array to {al} is not supported"
    return al
  | none => return max natural (s.alignas.getD 1)

/-- Whether the object of index `i` has at least its final type's
alignment: unless every declaration of it has an `aligned` attribute where
its type is complete, which may lower it (#350; `State.typeAlignedGlobals`,
for declarations with linkage: a block-scope static has one declaration,
with a complete type, and a compound literal none). -/
def typeAlignedGlobal (st : State) (i : Nat) (g : GlobalVar) : Bool :=
  st.typeAlignedGlobals.contains i || g.declLocs.isEmpty || g.declLocs.any (·.gnuAligned.isNone)

/-- The alignment `__alignof__` gives the object `g` of index `i` (GCC
14): the one it was declared with, raised to its type's when that counts
(`typeAlignedGlobal`) and the type has become complete since (`struct S
s; struct S { double d; };`, or an array of unknown size), as `Decl.finish`
raises it, but without the ABI's minimum for array objects. -/
def declaredGlobalAlign (st : State) (i : Nat) (g : GlobalVar) : Nat :=
  if !typeAlignedGlobal st i g then g.align
  else
    let natural := (qualAlign? st g.type).getD
      (match g.type.ty with
       | .array e _ => (qualAlign? st e).getD 1
       | _ => 1)
    max g.align natural

/-- A `tls_model` attribute applies only to a thread-local object; GCC
ignores it, with a warning, on any other. -/
def tlsModelCheck (s : Specs) (a : AttrInfo) (pos : SrcPos) : ElabM AttrInfo := do
  if a.tlsModel.isSome && !s.threadLocal then
    warn pos "attr.ignored" "attribute 'tls_model' ignored: the object is not thread-local"
    return { a with tlsModel := none }
  return a
/-- The alignment an object's declaration specifies, as
`GlobalVar.explicitAlign` and `LocalVar.explicitAlign` record it: the
largest of its `_Alignas` and `aligned` attributes. `_Alignas(0)` has no
effect (C11 6.7.5p6), so it does not count. With one, the alignment
replaces the ABI's minimum for array objects (`Decl.finish`). -/
def explicitAlignOf (s : Specs) (a : AttrInfo) : Option Nat :=
  maxAlign (s.alignas.filter (· != 0)) a.aligned

/-- A declaration's own alignment specifiers, as `DeclLoc.alignas` and
`DeclLoc.gnuAligned` record them (#111): `_Alignas(0)` alone gives none. -/
def withAlignSpecs (dl : Ast.DeclLoc) (s : Specs) (a : AttrInfo) : Ast.DeclLoc :=
  { dl with alignas := s.alignas.filter (· != 0), gnuAligned := a.aligned }

/-- Where a declaration of an object or function is in the token stream
(`DeclSource.tokens`): the index of its identifier's token, and of the
last token of the declarator that declares it (the whole declarator, of
an init-declarator or of a function definition), none for an implicit
declaration, which no declarator declares. -/
structure DeclTokens where
  name : Nat
  last : Option Nat

/-- The tokens of the declaration that the declarator `d` makes
(`DeclTokens`), whose identifier is its own. -/
partial def declTokens (d : Syntax.Declarator) : DeclTokens :=
  { name := nameOf d, last := d.loc?.map (·.last) }
where
  nameOf : Syntax.Declarator → Nat
    | .mk _ dd => go dd
  go : Syntax.DirectDecl → Nat
    | .name l _ _ => l.first
    | .paren _ _ d => nameOf d
    | .array _ i .. | .func _ i .. => go i
    | .abstract => 0

/-- `dl`, a declaration that typing makes, at the tokens `t`, with its
scope and provenance, as typing decides them here (`DeclSource`): its
scope begins after the last token of its declarator (C11 6.2.1p7,
`DeclLoc.scopeStart`) and, at block scope, ends at the last token of the
innermost block being typed (6.2.1p4, `Scope.blockLast`,
`DeclLoc.scopeEnd`); an implicit declaration has neither. Its provenance
is that of its identifier's token, when it is wanted. A token that is not
in `DeclSource.tokens` (a tree typed without them) gives none. -/
def declaredAt (t : DeclTokens) (dl : Ast.DeclLoc) : ElabM Ast.DeclLoc := do
  let s ← get
  let src := s.declScopes.source
  let blockLast := (s.scopes.back?.map (·.blockLast)).getD 0
  let posOf (k : Nat) : Option SrcPos := src.tokens[k]?.map (·.pos)
  let dl := if dl.implicit then dl else
    { dl with scopeStart := t.last.bind posOf,
              scopeEnd := if dl.scope == .block && blockLast != 0 then posOf (blockLast - 1) else none }
  let some f := src.provenance? | return dl
  let some tok := src.tokens[t.name]? | return dl
  -- The digests are taken out of the state, so that `f` adds to them in
  -- place.
  let digests ← modifyGet fun st => (st.declScopes.digests, { st with declScopes.digests := {} })
  let (pv, digests) := f digests tok
  modify fun st => { st with declScopes.digests := digests }
  return { dl with provenance := some pv }

/-- The types a type `t` is derived from: its pointee, element type,
result and parameters, through `_Atomic` (an atomic pointer's pointee). -/
def derivedFrom : CType → List QualType
  | .pointer p | .array p _ => [p]
  | .function (.mk r ps _ _) => r :: ps
  | .atomic b _ _ => derivedFrom b
  | _ => []

/-- Whether the type `q`, below its outermost typedef name (none: it has
none), was written with a typedef name: the walk stops at a typedef name,
whose type's names its own declaration wrote. A type shares its parts
(`__typeof__` of a function pointer as its result and its parameter), so
the walk is bounded: past `budget` types, it answers yes, and the type is
kept all the same (`keepDeclaredType`). -/
def writtenBelow (q : QualType) (budget : Nat := 256) : Bool :=
  q.written.isNone && go (derivedFrom q.ty) budget
where
  go : List QualType → Nat → Bool
    | [], _ => false
    | _, 0 => true
    | p :: ps, n + 1 => p.written.isSome || go (derivedFrom p.ty ++ ps) n

/-- Keep the type a declaration of an object or a function declares, as
written, when it has a typedef name its `Ast.DeclLoc.spelling` does not
record, below the outermost ones (`TypedSource.WrittenPart.declaredType`,
#524): `q`, the declaration's type, `function`, whether it declares a
function, which the spelling records the result's and each parameter's
outermost names of. -/
def keepDeclaredType (q : QualType) (function : Bool) (pos : SrcPos) (dt : DeclTokens) : ElabM Unit := do
  let below := match function, q.ty with
    | true, .function (.mk r ps _ _) => (r :: ps).any (writtenBelow ·)
    | _, _ => writtenBelow q
  -- (In an argument of `assume`, the entity does not get the declaration:
  -- its type is kept whatever its names, `State.declaredTypesAll`.)
  if below || (← get).declaredTypesAll then keepWritten (.declaredType q pos (.ofPair dt.name dt.name))

/-- The storage-class specifier of a declaration, as `DeclLoc` records it. -/
def declStorage (s : Specs) : Ast.DeclStorage :=
  match s.storage with
  | some .extern => .extern
  | some .static => .static
  | _ => .none

/-- `t` with the outermost typedef names of `src` (`docs/AST.md`, *Typedef
names*): its result's, and each parameter's when `src` has a prototype
with as many parameters. -/
def respellFun (t src : FunType) : FunType :=
  let .mk r ps v p := t
  let ps := if src.prototyped && src.params.length == ps.length then
      (ps.zip src.params).map fun (a, b) => a.withWritten b.written
    else ps
  .mk (r.withWritten src.ret.written) ps v p

/-- Whether an attribute that conflicts with GNU `noreturn` applies to a
function of type `ft` (`NoreturnRivalCond`). Without a prototype, GCC 14
(black-box tests) takes any position but 0 as a parameter's (`void *f()
__attribute__((alloc_size(3)))`, and a negative one too), and so for a
deallocator without one; a parameter of an atomic integer type is one of
an integer type. -/
def rivalApplies (ft : FunType) : NoreturnRivalCond → Bool
  | .always => true
  | .nonVoid => !(ft.ret.ty matches .void)
  | .pointer => (ft.ret.ty matches .pointer _)
  | .params idx =>
    let .mk _ ps _ proto := ft
    (ft.ret.ty matches .pointer _) && idx.all fun
      | some i =>
        if !proto then i != 0
        else i ≥ 1 && i ≤ ps.length && (match ps[(i - 1).toNat]?.map (fun (q : QualType) => q.ty) with
          | some t => intParam t
          | none => false)
      | none => false
  | .dealloc ps idx =>
    (ft.ret.ty matches .pointer _) && match idx, ps with
      | none, _ => true
      | some none, _ => false
      | some (some i), none => i != 0
      | some (some i), some ps =>
        i ≥ 1 && i ≤ ps.length && (ps[(i - 1).toNat]?.map (fun (q : QualType) => q.ty) matches some (.pointer _))
where
  /-- An integer type other than `_Bool`, possibly atomic. -/
  intParam : CType → Bool
    | .int k => k != .bool
    | .enum _ => true
    | .atomic (.int k) _ _ => k != .bool
    | .atomic (.enum _) _ _ => true
    | _ => false

/-- A type as GCC spells it in its diagnostics, for the types of its
built-in functions (`builtinRivalTable`): arithmetic types, and pointers
to them and to `void`, with their qualifiers; `none` for any other. -/
def gccTypeSpelling (t : QualType) : Option String :=
  let q (s : String) : String :=
    (if t.quals.const then "const " else "") ++ (if t.quals.volatile then "volatile " else "") ++ s
  match t.ty with
  | .void => some (q "void")
  | .int k =>
    let s := match k with
      | .bool => some "_Bool" | .char => some "char" | .schar => some "signed char"
      | .uchar => some "unsigned char" | .short => some "short int"
      | .ushort => some "short unsigned int" | .int => some "int" | .uint => some "unsigned int"
      | .long => some "long int" | .ulong => some "long unsigned int"
      | .llong => some "long long int" | .ullong => some "long long unsigned int"
      | _ => none
    s.map q
  | .float k => some (q (fk k))
  | .complex k => some (q ("_Complex " ++ fk k))
  | .pointer p =>
    if p.ty matches .pointer _ then none
    else (gccTypeSpelling' p).map fun s =>
      s ++ " *" ++ (if t.quals.const then " const" else "") ++ (if t.quals.restrict then " restrict" else "")
  | _ => none
where
  fk : FloatKind → String
    | .float => "float" | .double => "double" | .longDouble => "long double"
  /-- The pointee, which is not a pointer. -/
  gccTypeSpelling' (p : QualType) : Option String :=
    let q (s : String) : String :=
      (if p.quals.const then "const " else "") ++ (if p.quals.volatile then "volatile " else "") ++ s
    match p.ty with
    | .void => some (q "void")
    | .int .char => some (q "char")
    | _ => none

/-- A function type as GCC spells it (`int(int)`, `char *(const char *,
int)`, `int(void)`, `int()`), the parameters without their own
qualifiers, which do not take part in its type. -/
def gccFunSpelling (ft : FunType) : Option String := do
  let .mk r ps v proto := ft
  let r ← gccTypeSpelling r
  let ps ← ps.mapM fun p => gccTypeSpelling (.mk p.ty {} none)
  let args := if !proto then "" else if ps.isEmpty && !v then "void"
    else ", ".intercalate (ps ++ (if v then ["..."] else []))
  return s!"{r}({args})"

/-- What becomes of the attributes of GCC's built-in function of a name
after its first declaration (`builtinFirst`). -/
inductive BuiltinKeep where
  /-- They stay, for the later declarations too. -/
  | kept
  /-- They are dropped: a later GNU `noreturn` applies. -/
  | dropped
  /-- Not modelled: GCC's matching of the declaration's type with the
  built-in's (`FunAux.builtinUnknown`). -/
  | unknown
  deriving BEq

/-- The type of a built-in function as GCC spells it (`int(int)`, `void
*(const void *, long unsigned int, ...)`, `int()`): its return type, and
its parameter types and whether it is variadic, `none` without a
prototype. -/
def splitBuiltinType (ty : String) : Option (String × Option (List String × Bool)) := do
  let open_ ← ty.toList.findIdx? (· == '(')
  let ret := String.ofList (ty.toList.take open_)
  let inner := String.ofList ((ty.toList.drop (open_ + 1)).dropLast)
  if inner == "" then return (ret, none)
  if inner == "void" then return (ret, some ([], false))
  let ps := inner.splitOn ", "
  if ps.getLast? == some "..." then return (ret, some (ps.dropLast, true))
  return (ret, some (ps, false))

/-- The conflict between GNU `noreturn` and GCC's built-in function `name`
(`builtinRival?`) at its first declaration, of type `ft`, with the
specifiers `s` (`isDefinition` for a definition): the built-in's
attribute, which applies before the declaration's own ones whatever the
declaration, and what becomes of it after the declaration. GCC 14
(black-box tests) keeps it only if the declaration has external linkage,
is not a definition without a prototype (`int abs(x) int x; {...}`), and
has a type matching the built-in's; it drops it for another type, and
with it the declaration's attributes that conflicted with it, so that a
later GNU `noreturn` applies (`float fabs(float)`, or `static`). GCC's
matching is looser than type compatibility in ways not modelled (it
accepts `long strlen(char *)`, not `strlen(void *)`): a type neither
matching nor certainly other leaves it unknown. -/
def builtinFirst (name : String) (ft : FunType) (s : Specs) (isDefinition : Bool) :
    ElabM (Option (String × BuiltinKeep)) := do
  let some (r, ty) := builtinRival? (← dialect) name | return none
  if s.storage == some .static || (isDefinition && !ft.prototyped) then
    return some (r, .dropped)
  let some bt := splitBuiltinType ty | return some (r, .unknown)
  if gccFunSpelling ft == some ty || unprototypedMatch ft bt || sameSizes ft bt then
    return some (r, .kept)
  if clearlyOther ft bt then return some (r, .dropped)
  return some (r, .unknown)
where
  /-- The class (integer, `float`, `double`, `long double`, `void`) and
  size of an arithmetic type or `void` spelt as GCC spells it, on the
  LP64 targets. -/
  arith (t : String) : Option (Nat × Nat) :=
    match t with
    | "void" => some (0, 0) | "_Bool" => some (1, 1)
    | "char" | "signed char" | "unsigned char" => some (1, 1)
    | "short int" | "short unsigned int" => some (1, 2)
    | "int" | "unsigned int" => some (1, 4)
    | "long int" | "long unsigned int" | "long long int" | "long long unsigned int" => some (1, 8)
    | "float" => some (2, 4) | "double" => some (3, 8) | "long double" => some (4, 16)
    | _ => none
  /-- Whether a type is its own default argument promotion (C11 6.5.2.2p6). -/
  promoted (p : String) : Bool :=
    !["float", "_Bool", "char", "signed char", "unsigned char", "short int",
      "short unsigned int"].contains p
  /-- Whether two spelt types certainly differ for GCC's matching of a
  declaration with a built-in (black-box tests: an integer type of
  another size, `_Bool` for `int`, another floating type or `void`, as in
  `long abs(long);` or `float fabs(double);`). -/
  differ (a b : String) : Bool :=
    match arith a, arith b with
    | some x, some y => x != y
    | _, _ => false
  /-- Whether two spelt types are the same, or integer types of the same
  size other than `_Bool`, which GCC's matching with a built-in accepts
  (black-box tests: `unsigned abs(int);`, `long labs(long long);`). -/
  alike (a b : String) : Bool :=
    a == b || (a != "_Bool" && b != "_Bool" && match arith a, arith b with
      | some (1, x), some (1, y) => x == y
      | _, _ => false)
  /-- A parameter's type as GCC spells it, without its own qualifiers. -/
  param (p : QualType) : Option String := gccTypeSpelling (.mk p.ty {} none)
  /-- Whether a prototyped type `ft` matches the built-in's up to `alike`,
  variadic as the built-in is (`void *__builtin_assume_aligned(const void
  *, long, ...)`). -/
  sameSizes (ft : FunType) : String × Option (List String × Bool) → Bool
    | (bret, some (bps, bv)) => Id.run do
      let .mk r ps v proto := ft
      if !proto || v != bv then return false
      let some ret := gccTypeSpelling r | return false
      if !alike ret bret || ps.length != bps.length then return false
      return (ps.zip bps).all fun (p, b) => (param p).any (alike · b)
    | _ => false
  /-- Whether GCC 14 certainly drops the built-in's attributes for a first
  declaration of type `ft`: a return type or parameter type that
  certainly differs (`differ`), another number of parameters, a
  prototype variadic where the built-in's is not or the reverse, and no
  prototype for a built-in that is variadic or has a parameter type
  changed by the default argument promotions (`float fabsf();`). -/
  clearlyOther (ft : FunType) : String × Option (List String × Bool) → Bool
    | (bret, bt) => Id.run do
      let .mk r ps v proto := ft
      let some ret := gccTypeSpelling r | return false
      if differ ret bret then return true
      match bt with
      | none =>
        -- A built-in without a prototype (`isinf`) takes the promoted
        -- types only (`int isinf(float);` drops it).
        return proto && (v || ps.any fun p => (param p).any (!promoted ·))
      | some (bps, bv) =>
        if !proto then return bv || bps.any (!promoted ·)
        if v != bv || ps.length != bps.length then return true
        return (ps.zip bps).any fun (p, b) =>
          match param p with
          | some a => differ a b
          | none => false
  /-- C11 6.7.6.3p15: a function type without a prototype is compatible
  with one with a prototype, not variadic, of the same return type, whose
  parameter types are those of the default argument promotions (GCC 14
  keeps the built-in's attributes then: `int abs();` in C17, `int
  isinf(double);` for its built-in `int()`). -/
  unprototypedMatch (ft : FunType) : String × Option (List String × Bool) → Bool
    | (bret, bt) => Id.run do
      let .mk r ps v proto := ft
      if gccTypeSpelling r != some bret then return false
      match bt with
      | none => return !proto || (!v && ps.all fun p => (param p).any promoted)
      | some (bps, bv) => return !proto && !bv && bps.all promoted

/-- What becomes of the parameters of an old-style definition, for the
later prototypes (`oldStyleBuiltin`). -/
inductive KrParams where
  /-- A prototype must agree with them (`State.krDefs`, C11 6.7.6.3p15). -/
  | kept
  /-- GCC forgets them (`State.krForgotten`). -/
  | forgotten
  /-- GCC checks a prototype against its built-in's prototype instead: not
  supported (`State.krBuiltinProto`). -/
  | builtinProto

/-- A parameter type as GCC spells it in the types of its built-in
functions (`builtinTypeTable`): `gccTypeSpelling`, and pointers to any
type it spells (`int *`, `void **`, `char * const*`), through `fuel`
pointers; `none` for any other. -/
def gccParamSpelling : Nat → QualType → Option String
  | 0, _ => none
  | fuel + 1, t =>
    let c := if t.quals.const then " const" else ""
    match t.ty with
    | .pointer p =>
      if p.ty matches .pointer _ then (gccParamSpelling fuel p).map (· ++ "*" ++ c)
      else (gccTypeSpelling p).map (· ++ " *" ++ c)
    | _ => gccTypeSpelling t

/-- GCC 14's handling of an old-style definition (an identifier list, or
`()` before C23) of the function `idx`, named `name`, whose parameters
have the promoted types `promoted`, with their names and positions
`params` (black-box tests, #389). When `name` is GCC's built-in library
function in the dialect (`builtinType?`), the function has external
linkage and the definition's return type is the built-in's:
- unless an earlier declaration has a prototype, GCC warns where the
  parameters differ from the built-in's prototype: the promoted type of
  each of the first ones, spelt as GCC spells it ("argument 'x' doesn't
  match built-in prototype"; `gccParamSpelling`, but GCC's `void *` of a
  `FILE *` parameter and the types the frontend does not spell are not
  compared), then their number ("number of arguments doesn't match built-in
  prototype");
- when the definition is the function's first declaration, GCC forgets
  its parameters: a later prototype need not agree with them (`int abs()
  { ... }` and then `int abs(int);`), unless the built-in is one of those
  that keep them (`builtinTypeTable`).
For the built-ins with a prototype that keep it (`__memcpy_chk`, ...),
and for any built-in with a prototype after earlier declarations without
one, GCC checks the later prototypes against the built-in's prototype
instead, which is not modelled (`KrParams.builtinProto`).
What becomes of the definition's parameters, for the later prototypes. -/
def oldStyleBuiltin (idx : Nat) (name : String) (promoted : Array QualType)
    (params : Array (String × SrcPos)) : ElabM KrParams := do
  let some fd := (← get).functions[idx]? | return .kept
  let some (ty, keeps) := builtinType? (← dialect) name | return .kept
  if fd.linkage != .external then return .kept
  let some (bret, bt) := splitBuiltinType ty | return .kept
  -- (A complete enumerated type is its compatible integer type here, as
  -- for GCC, which compares the types.)
  let st ← get
  let unEnum : CType → CType := fun
    | .enum x => match st.enums[x]? with
      | some e => if e.complete then .int e.compatible else .enum x
      | none => .enum x
    | t => t
  if gccParamSpelling 8 (.mk (unEnum fd.type.ret.ty) {} none) != some bret then return .kept
  if !fd.type.prototyped then
    if let some (bps, _) := bt then
      for ((p, (n, pos)), b) in (promoted.toList.zip params.toList).zip bps do
        let differs := match gccParamSpelling 8 (.mk (unEnum p.ty) {} none) with
          | some sp => sp != b
          -- A type the frontend does not spell differs from one it spells,
          -- but `void *` also stands for GCC's `FILE *`, which a pointer to
          -- glibc's `struct _IO_FILE` matches (by its `<stdio.h>`), and the
          -- frontend spells no `_FloatN`, decimal or `va_list` type.
          | none =>
            let file := match p.ty with
              | .pointer q => match q.ty with
                | .composite c => (st.composites[c]?.bind (·.tag)) == some "_IO_FILE"
                | _ => false
              | _ => false
            if b == "void *" then !file
            else !(["_Float", "_Decimal", "__"].any fun w => (b.splitOn w).length > 1)
        if differs then
          warn pos "decl.builtin-mismatch" s!"argument '{n}' doesn't match built-in prototype"
      if bps.length != promoted.size then
        warn fd.loc "decl.builtin-mismatch" "number of arguments doesn't match built-in prototype"
  -- After earlier declarations, all without a prototype (with one, the
  -- definition must agree with it), GCC checks a later prototype against
  -- the built-in's (`int abs(); int abs() { ... } int abs(int);` is
  -- accepted, `int abs(void);` there rejected).
  if fd.declLocs.size > 1 then
    return if fd.type.prototyped || bt.isNone then .kept else .builtinProto
  if !keeps then return .forgotten
  return if bt.isSome then .builtinProto else .kept

/-- Record that GCC forgets the parameters of the old-style definition of
the function `idx` (`oldStyleBuiltin`, `State.krForgotten`). -/
def forgetKr (idx : Nat) : ElabM Unit :=
  modify fun st => match st.functions[idx]? with
    | some fd => { st with krForgotten := st.krForgotten.insert idx fd.type }
    | none => st

/-- Whether a function is `noreturn` after a declaration of type `ft` with
the specifiers `s` and the attributes `a` (`AttrInfo.noreturns`, in the
order GCC applies them), and which of GNU `noreturn` and the attributes
conflicting with it now applies first (`FunAux.noreturnFirst`, `first`
before the declaration). GCC 14 (black-box tests, with
`__builtin_has_attribute` and the behaviour at `-O0` and `-O2`) applies
the first of them, over all the declarations, and ignores, with a
warning, a GNU `noreturn` after a conflicting attribute that applied, and
a conflicting attribute after `noreturn` (`pure`, `const`,
`returns_twice`, `warn_unused_result`, `malloc`, `alloc_size` and
`alloc_align`; each applies only where `rivalApplies`). `_Noreturn`,
`[[noreturn]]` and `[[_Noreturn]]` always apply (docs/AST.md,
*Attributes*; #379). -/
def resolveNoreturn (name : String) (ft : FunType) (s : Specs) (a : AttrInfo)
    (first : Option (Option String)) (builtin : Bool) (unknown : Option String) :
    ElabM (Bool × Option (Option String)) := do
  let mut first := first
  let mut std := s.noreturn
  for x in a.noreturns do
    match x.kind with
    | .std _ => std := true
    | .gnu =>
      match first with
      | none =>
        if let some r := unknown then
          fail x.pos "unsupported.attribute"
            s!"'noreturn' on '{name}', which GCC declares as a built-in function with attribute '{r}', first declared here with another type than the built-in's, is not supported"
        first := some none
      | some (some r) =>
        if builtin then
          warn x.pos "attr.ignored"
            s!"ignoring attribute 'noreturn' in declaration of a built-in function '{name}' because it conflicts with attribute '{r}'"
          -- The built-in is `noreturn` itself (`__builtin_unreachable`):
          -- GCC's warning changes nothing (#379 review).
          if builtinNoreturnNames.contains name then std := true
        else
          warn x.pos "attr.ignored" s!"ignoring attribute 'noreturn' because it conflicts with attribute '{r}'"
      | some none => pure ()
    | .rival r cond =>
      if first.isNone && rivalApplies ft cond then first := some (some r)
  return (std || first == some none, first)

/-- Whether `new`, a redeclaration's type compatible with `old`, has
`may_alias` (`Quals.mayAlias`) somewhere that `old` has not, so that the
composite type of the two has it there (`Quals.withMayAliasOf`). It walks
the types as trees, which sharing can make exponentially larger than in
memory (#258), so its callers ask only once a type has been given
`may_alias` (`State.mayAliasSeen`). -/
partial def addsMayAlias (old new : QualType) : Bool :=
  (new.quals.mayAlias && !old.quals.mayAlias) ||
  match old.ty, new.ty with
  | .pointer a, .pointer b | .array a _, .array b _ => addsMayAlias a b
  | .atomic a _ _, .atomic b _ _ => addsMayAlias (.ofType a) (.ofType b)
  | .function (.mk r ps _ _), .function (.mk r' ps' _ _) =>
    addsMayAlias r r' || (ps.zip ps').any fun (a, b) => addsMayAlias a b
  | _, _ => false

/-- Whether two types are both pointer types. -/
def bothPointers : CType → CType → Bool
  | .pointer _, .pointer _ => true
  | _, _ => false

/-- The qualifiers `gccMergeQ` gives two types `t` and `t'` (not the same
type) qualified by `q` and `q'`: `q`'s, `may_alias` where either is
(`Quals.withMayAliasOf`), without an alignment where both are pointer
types. -/
def gccMergeQuals (t t' : CType) (q q' : Quals) : Quals :=
  let q2 := q.withMayAliasOf q'
  if bothPointers t t' then { q2 with align := 0 } else q2

/-- The typedef name `gccMergeQ` gives the same: none where both are
pointer types, `w`, or `w'` where `w` is none and the alignments agree. -/
def gccMergeWritten (t t' : CType) (q q' : Quals) (w w' : Option String) : Option String :=
  if bothPointers t t' then none else if q.align == q'.align then w <|> w' else w

open Ast.TypeIntern in
mutual
/-- The type GCC 14 gives a reference after a redeclaration, of the
unqualified types `a`, the declaration it prefers, and `b` (`gccMergeQ`):
the specification, by structural recursion. -/
def gccMergeC (a b : CType) : CType :=
  if eqC a b then a else
  match a, b with
  | .pointer p, .pointer q => .pointer (gccMergeQ p q)
  | .array e n, .array f m => .array (gccMergeQ e f) (compLen n m)
  | .function f, .function g => .function (gccMergeF f g)
  | a, b => compSpecC a b
termination_by structural a
/-- The type GCC 14 gives a reference after a redeclaration (black-box
tests, x86-64; GCC 15 on AArch64; #550): the composite of the
declaration it prefers, `a`, with `b` (`compositeQual`, C11 6.2.7p3),
but for the alignments of aligned types (`Quals.align`, which
compatibility ignores). Where the two are the same type, `a`; else the
alignments of `a`, at every depth, but for a pointer type, where GCC
makes a pointer type of its own, without one (`static long *p; static P
p;`, with `typedef long *P __attribute__((aligned(32)))`, gives
`__alignof__ ((0, p))` 8, as do `static P p; static long *p;` and
`static P p; static P2 p;` with `P2` another such typedef; `static P p;
static P p;` 32; and so with external linkage). The typedef names are
`a`'s, or `b`'s where `a` has none, as in `compositeQual`, but where the
two alignments differ, `a`'s alone (after `static L *p; static long
*p;` the pointee has no name, not `L`), and none on such a pointer
type. The specification, by structural recursion; `gccMergeQM`
computes it. -/
def gccMergeQ (a b : QualType) : QualType :=
  if eqQ a b then a else
  match a, b with
  | .mk t q w, .mk t' q' w' => .mk (gccMergeC t t') (gccMergeQuals t t' q q') (gccMergeWritten t t' q q' w w')
termination_by structural a
/-- `gccMergeQ` of function types (as `compositeFun`). -/
def gccMergeF : FunType → FunType → FunType
  | .mk r ps v p, .mk r' ps' v' p' =>
    match p, p' with
    | true, true => .mk (gccMergeQ r r') (gccMergeL ps ps') v true
    | true, false => .mk (gccMergeQ r r') ps v true
    | false, true => .mk (gccMergeQ r r') ps' v' true
    | false, false => .mk (gccMergeQ r r') [] false false
termination_by structural f => f
/-- `gccMergeQ` of parameter lists (as far as the shorter goes). -/
def gccMergeL : List QualType → List QualType → List QualType
  | a :: as, b :: bs => gccMergeQ a b :: gccMergeL as bs
  | _, _ => []
termination_by structural l => l
end

/-- The merge of two unqualified types and whether they are equal: what
the memo of `gccMergeCM` records. -/
def gccMergePair (a b : CType) : CType × Bool := (gccMergeC a b, Ast.TypeIntern.eqC a b)

theorem gccMergePair_refl (a : CType) : gccMergePair a a = (a, true) := by
  unfold gccMergePair gccMergeC; simp [Ast.TypeIntern.eqC_refl]

/-- Pairs of types and their merges, by the pair of their addresses
(`Ast.PairMemo`). -/
abbrev MergeMemo := Ast.PairMemo gccMergePair

/-- What the walks of `gccMergeCM` return: the memo, and the result. -/
abbrev MergeRes {γ : Type} (x : γ) := Ast.PairRes gccMergePair x

open Ast.TypeIntern in
/-- One level of a qualified type, from the merge of the unqualified types
`x` (as `compQStep`). -/
@[inline] def gccMergeQStep (a b : QualType) (x : CType × Bool)
    (hx : x = gccMergePair a.ty b.ty) : { r : QualType × Bool // r = (gccMergeQ a b, eqQ a b) } :=
  match ha : a, b with
  | .mk t q w, .mk t' q' w' =>
    let e := x.2 && decide (q = q') && decide (w = w')
    if he : e = true then
      ⟨(a, true), by
        simp only [e, hx, gccMergePair, Bool.and_eq_true, decide_eq_true_eq, QualType.ty] at he
        simp [gccMergeQ, eqQ, he, ha]⟩
    else
      ⟨(.mk x.1 (gccMergeQuals t t' q q') (gccMergeWritten t t' q q' w w'), false), by
        simp only [e, hx, gccMergePair, QualType.ty] at he
        have : eqQ (.mk t q w) (.mk t' q' w') = false := by simpa [eqQ] using he
        simp [gccMergeQ, this, hx, gccMergePair, QualType.ty]⟩

open Ast.TypeIntern in
mutual
/-- `gccMergePair`, with the pointer-equality shortcut at every type
(`Ast.PairMemo.sameOr`), and each pair of the components of qualified types
that have components of their own through the memo (`Ast.PairMemo.part`): two
types built separately from shared components, a type exponentially
larger as a tree than in memory (#258), are merged once per pair of their
nodes. (Each a `partial def` whose result carries its proof, as
`compCM`.) -/
partial def gccMergeCM (S : Squash MergeMemo) (a b : CType) : MergeRes (gccMergePair a b) :=
  Ast.PairMemo.sameOr (fun a => (a, true)) gccMergePair_refl S a b fun _ =>
    match ha : a, b with
    | .pointer p, .pointer q =>
      let r := gccMergeQM S p q
      have h := Prod.ext_iff.1 r.2
      if he : r.1.2.2 = true then
        ⟨(r.1.1, (a, true)), by
          have he : eqQ p q = true := by simpa [h.2] using he
          show (a, true) = gccMergePair _ _
          rw [ha]; unfold gccMergePair gccMergeC; simp [eqC, he]⟩
      else
        ⟨(r.1.1, (.pointer r.1.2.1, false)), by
          have he : eqQ p q = false := by simpa [h.2] using he
          show (_, false) = gccMergePair _ _
          unfold gccMergePair gccMergeC; simp [eqC, he, h.1]⟩
    | .array e n, .array f m =>
      let r := gccMergeQM S e f
      have h := Prod.ext_iff.1 r.2
      if he : (r.1.2.2 && decide (n = m)) = true then
        ⟨(r.1.1, (a, true)), by
          have he : (eqQ e f && decide (n = m)) = true := by simpa [h.2] using he
          show (a, true) = gccMergePair _ _
          rw [ha]; unfold gccMergePair gccMergeC; simp only [eqC, he]; simp⟩
      else
        ⟨(r.1.1, (.array r.1.2.1 (compLen n m), false)), by
          have he : (eqQ e f && decide (n = m)) = false := by simpa [h.2] using he
          show (_, false) = gccMergePair _ _
          unfold gccMergePair gccMergeC; simp only [eqC, he, h.1]; simp⟩
    | .function f, .function g =>
      let r := gccMergeFM S f g
      have h := Prod.ext_iff.1 r.2
      if he : r.1.2.2 = true then
        ⟨(r.1.1, (a, true)), by
          have he : eqF f g = true := by simpa [h.2] using he
          show (a, true) = gccMergePair _ _
          rw [ha]; unfold gccMergePair gccMergeC; simp [eqC, he]⟩
      else
        ⟨(r.1.1, (.function r.1.2.1, false)), by
          have he : eqF f g = false := by simpa [h.2] using he
          show (_, false) = gccMergePair _ _
          unfold gccMergePair gccMergeC; simp [eqC, he, h.1]⟩
    | a, b => ⟨(S, gccMergePair a b), rfl⟩

/-- `gccMergeQ` and `eqQ`: the unqualified types through the memo where
they have components with components of their own. -/
partial def gccMergeQM (S : Squash MergeMemo) (a b : QualType) :
    MergeRes (gccMergeQ a b, eqQ a b) :=
  let r := Ast.PairMemo.part (fun a => (a, true)) gccMergePair_refl S a.ty b.ty
    (fun _ => ⟨gccMergePair a.ty b.ty, rfl⟩) fun S => gccMergeCM S a.ty b.ty
  let x := gccMergeQStep a b r.1.2 r.2
  ⟨(r.1.1, x.1), x.2⟩

partial def gccMergeFM (S : Squash MergeMemo) (f g : FunType) : MergeRes (gccMergeF f g, eqF f g) :=
  match f, g with
  | .mk r ps v p, .mk r' ps' v' p' =>
    let x := gccMergeQM S r r'
    let l := gccMergeLM x.1.1 ps ps'
    ⟨(l.1.1, (compFNew (.mk r ps v p) x.1.2.1 l.1.2.1 ps' v' p',
        x.1.2.2 && l.1.2.2 && decide (v = v') && decide (p = p'))), by
      have hx := Prod.ext_iff.1 x.2; have hl := Prod.ext_iff.1 l.2
      simp only at hx hl
      cases p <;> cases p' <;> simp [compFNew, gccMergeF, eqF, hx.1, hx.2, hl.1, hl.2]⟩

partial def gccMergeLM (S : Squash MergeMemo) (l l' : List QualType) :
    MergeRes (gccMergeL l l', eqL l l') :=
  match l, l' with
  | [], [] => ⟨(S, ([], true)), by simp [gccMergeL, eqL]⟩
  | a :: as, b :: bs =>
    let x := gccMergeQM S a b
    let y := gccMergeLM x.1.1 as bs
    ⟨(y.1.1, (x.1.2.1 :: y.1.2.1, x.1.2.2 && y.1.2.2)), by
      have hx := Prod.ext_iff.1 x.2; have hy := Prod.ext_iff.1 y.2
      simp only at hx hy
      simp [gccMergeL, eqL, hx.1, hx.2, hy.1, hy.2]⟩
  | [], _ :: _ => ⟨(S, ([], false)), by simp [gccMergeL, eqL]⟩
  | _ :: _, [] => ⟨(S, ([], false)), by simp [gccMergeL, eqL]⟩
end

/-- Whether a node of a type has no component with an alignment of its own
(`Quals.align`): its pointee, element, return or parameter types. -/
def alignFreeHere : CType → Bool
  | .pointer q | .array q _ => q.quals.align == 0
  | .function (.mk r ps _ _) => r.quals.align == 0 && ps.all (·.quals.align == 0)
  | _ => true

/-- The components `alignFreeHere` walks (those of the checker's
`tyChildren`). -/
def alignFreeChildren : CType → List CType
  | .array q _ | .pointer q => [q.ty]
  | .function (.mk r ps _ _) => r.ty :: ps.map QualType.ty
  | .atomic b _ _ => [b]
  | _ => []

open Ast.TypeMemo in
/-- No component type, at any depth, has an alignment of its own, decided
node by node through a memo (`TypeMemo.query`), so that a type
exponentially larger as a tree than in memory is walked once per node. -/
def alignFreeDag : DagProp where
  here := alignFreeHere
  children := alignFreeChildren
  leaf := Ast.TypeMemo.isLeaf
  leaf_children c h := by cases c <;> simp_all [Ast.TypeMemo.isLeaf, alignFreeChildren]
  children_lt c := by
    have hl : ∀ ps : List QualType, sizeSum (ps.map QualType.ty) < sizeOf ps := by
      intro ps
      induction ps with
      | nil => simp [sizeSum]
      | cons q qs ih =>
        obtain ⟨t, _, _⟩ := q
        simp only [List.map_cons, sizeSum, QualType.ty, List.cons.sizeOf_spec,
          QualType.mk.sizeOf_spec]
        omega
    rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, ps, _, _⟩⟩ | _ | _ | _
    all_goals simp only [alignFreeChildren, sizeSum, QualType.ty, CType.pointer.sizeOf_spec,
      CType.array.sizeOf_spec, CType.function.sizeOf_spec, CType.atomic.sizeOf_spec,
      FunType.mk.sizeOf_spec, QualType.mk.sizeOf_spec]
    all_goals first | omega | (have := hl ps; omega) | (simp; omega) | simp

/-- Whether no component of `c`, at any depth, has an alignment of its own
(`alignFreeDag`). -/
def alignFree (c : CType) : Bool :=
  (Ast.TypeMemo.query alignFreeDag (Ast.TypeMemo.Cache.empty _) c).1.1

/-- `gccMergeQ a b`: by the composite (`compQM`, which keeps the first
type's nodes where it can, as the checker's and the JSON encoder's memos
want) where no component of either type has an alignment of its own
(`alignFree`), as `gccMergeQ` then only differs from it at the top; and
otherwise by `gccMergeQM`. Both share their walks as the types share their
nodes, so a type exponentially larger as a tree than in memory (#258) is
merged in time linear in its nodes. -/
def gccMerge (a b : QualType) : QualType :=
  if !(alignFree a.ty && alignFree b.ty) then (gccMergeQM default a b).1.2.1 else
  let r := compQM default a b
  if r.1.2.2 then a else
  let c := r.1.2.1
  match a, b with
  | .mk t q w, .mk t' q' _ =>
    match t, t' with
    | .pointer _, .pointer _ => .mk c.ty { c.quals with align := 0 } none
    | _, _ => .mk c.ty c.quals (if q.align == q'.align then c.written else w)

/-- `gccMerge` of function types: their result types' and parameters' (as
`compositeFun`, `gccMergeF`). -/
def gccMergeFun (f g : FunType) : FunType :=
  match gccMerge (.ofType (.function f)) (.ofType (.function g)) with
  | .mk (.function h) _ _ => h
  | _ => (gccMergeFM default f g).1.2.1

/-- `declareFunction` for a redeclaration of the function `idx`, the prior
declaration of `name` with linkage (`hidden` when another declaration hides
it), out of line as the rarer case (ledger 72). `dl` is this declaration's
place, `externOrNonInline` and `gnuDef` as `declareFunction` computes
them. -/
@[noinline] def redeclareFunction (name : String) (pos : SrcPos) (ft : FunType) (s : Specs)
    (a : AttrInfo) (asmLabel : Option String) (isDefinition isAlias hidden : Bool)
    (externOrNonInline : Bool) (gnuDef : Option Bool) (dl : Ast.DeclLoc) (resultAlign : Option Nat)
    (idx : Nat) : ElabM Nat := do
  let st ← get
  let f := st.functions[idx]!
  if s.storage == some .static && f.linkage == .external then
    error pos "decl.linkage-conflict" s!"static declaration of '{name}' follows non-static declaration"
  -- With no declaration of `name` with linkage visible (a local object
  -- hides the function), the declaration has external linkage
  -- (6.2.2p4, p5), unlike the hidden one (6.2.2p7).
  if hidden && s.storage != some .static && f.linkage == .internal then
    error pos "decl.linkage-conflict" s!"function '{name}' previously declared 'static' redeclared 'extern'"
  -- After an old-style definition whose parameters GCC forgets, the
  -- later declarations must agree with each other (#389).
  let forgotten := st.krForgotten[idx]?
  let against := forgotten.getD f.type
  if !compatibleFun st against ft then
    if transparentParamsDiffer st (.function against) (.function ft) then
      fail pos "unsupported.transparent-union"
        s!"'{name}' is declared with a parameter of a member's type where another declaration has the transparent union, or the reverse (GCC accepts it; not supported)"
    fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
  -- After an old-style definition of a built-in that keeps its own
  -- prototype for the later declarations (`oldStyleBuiltin`).
  if ft.prototyped && st.krBuiltinProto.contains idx then
    fail pos "unsupported.builtin"
      s!"a prototype for '{name}' after its old-style definition, which GCC 14 checks against its built-in function's prototype, is not supported"
  -- A prototype after a K&R definition must agree with its parameters.
  if let some promoted := st.krDefs[idx]? then
    if ft.prototyped && !protoMatchesKr st ft promoted then
      fail pos "decl.conflicting-types" s!"prototype for '{name}' does not match its old-style definition"
  let aux := st.funAux[idx]?.getD {}
  let (noreturn, noreturnFirst) ←
    resolveNoreturn name ft s a aux.noreturnFirst aux.builtinRival aux.builtinUnknown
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
  renameSymbol (.function idx) f.symbol symbol
  linkName name (.function idx)
  let st ← get
  -- With `gnu_inline`, an `extern inline` body is only for inlining, so a
  -- later definition that emits the symbol may follow it (GCC manual,
  -- "Common Function Attributes"); it then decides the definition kind.
  let replacesInlineOnly := isDefinition && aux.defined && aux.gnuDef == some false &&
    gnuDef != some false && !isAlias
  if isDefinition && aux.defined && !replacesInlineOnly then
    fail pos "decl.redefinition" s!"redefinition of '{name}'"
  -- (As for an object, `declareObject`: the calls before it have the
  -- earlier result type.)
  if (← get).mayAliasSeen && addsMayAlias f.type.ret ft.ret then
    fail pos "unsupported.attribute"
      s!"a redeclaration of '{name}' that makes its result type 'may_alias' is not supported"
  let f' : FunctionDecl :=
   { f with
    symbol,
    -- The typedef names are the definition's, else the first
    -- declaration's (the first prototype's, for the parameters). (The
    -- definition's type, after one whose parameters GCC forgets.)
    type := match forgotten with
      -- A definition that replaces a `gnu_inline` one has its own type.
      | some c => if replacesInlineOnly then respellFun (compositeFun st c ft) ft else f.type
      | none => respellFun (compositeFun st f.type ft) (if isDefinition then ft else f.type),
    isInline := f.isInline || s.isInline,
    noreturn := f.noreturn || noreturn,
    alwaysInline := f.alwaysInline || a.alwaysInline,
    noinline := f.noinline || a.noinline,
    attrs := ← mergeSymbolAttrs pos name f.attrs (symbolAttrs a),
    align := maxAlign f.align a.aligned,
    loc := if isDefinition then pos else f.loc,
    -- `FunctionDecl.outputLoc`: the first declaration that is the
    -- definition or has a section.
    outputLoc :=
      let place := if aux.defined || f.attrs.sectionName.isSome then some (f.outputLoc.getD f.loc)
        else if isDefinition || (symbolAttrs a).sectionName.isSome then some pos else none
      place.filter (· != if isDefinition then pos else f.loc),
    declLocs := f.declLocs.push dl }
  let aux' : FunAux :=
    { externOrNonInline := aux.externOrNonInline || externOrNonInline,
      defined := aux.defined || isDefinition,
      gnuDef := if replacesInlineOnly then gnuDef else gnuDef <|> aux.gnuDef,
      gnuInline := aux.gnuInline <|> (if s.isInline then some a.gnuInline else none),
      asmLabeled := aux.asmLabeled || asmLabel.isSome, noreturnFirst,
      builtinRival := aux.builtinRival, builtinUnknown := aux.builtinUnknown }
  modify fun st =>
    { st with functions := st.functions.set! idx f', funAux := st.funAux.insert idx aux',
              redeclarations := st.redeclarations + 1,
              krForgotten := match forgotten with
                | some c =>
                  if replacesInlineOnly then st.krForgotten.erase idx
                  else st.krForgotten.insert idx (compositeFun st c ft)
                | none => st.krForgotten }
  -- Its type here: the composite with the visible declaration's, if it
  -- has linkage, and else its own (C11 6.2.7p4).
  -- As for an object (`declareObject`, `gccMergeQ`), GCC keeps this
  -- declaration's aligned types for a function with internal linkage,
  -- the visible one's for one with external linkage (`static L *f
  -- (void); static long *f (void);` gives `__alignof__ (*f ())` 8;
  -- #550), and the visible one's too for an old-style definition, one
  -- without a prototype (`static L *f (void); static long *f () { ...
  -- }` gives 16, as does `static L *f (); static long *f () { ... }`;
  -- Codex review of #550).
  let latest := f.linkage == .internal && !(isDefinition && !ft.prototyped)
  let here : FunType ← if hidden then pure ft else do
    let pv := match ← visibleLinkedType? name (.function idx) with
      | some (.mk (.function pt) _ _) => pt
      | _ => f.type
    if latest then pure (respellFun (gccMergeFun ft pv) ft)
    else pure (respellFun (gccMergeFun pv ft) (if isDefinition then ft else pv))
  -- The alignment of a call's value: for a function with external
  -- linkage, the visible prior declaration's, as GCC keeps its result
  -- type (`L f (void); long f (void);` gives 16 for `typedef long L
  -- __attribute__((aligned(16)))`, `long f (void); L f (void);` 8), and
  -- else this one's (a block-scope `L f (void);` that is not visible
  -- gives a later `long f (void);` nothing); for one with internal
  -- linkage, this one's, as GCC keeps the latest result type there
  -- (`static L f (void); static long f (void);` gives 8; #548), but
  -- for an old-style definition (`latest`: `static L f (void); static
  -- long f () { ... }` gives 16).
  -- Where the two result types are pointer types that differ, GCC makes
  -- a pointer type of its own, without an alignment (`gccMergeQ`: `P f
  -- (void); long *f (void);` gives 8, `P f (void); P f (void);` 32,
  -- with `typedef long *P __attribute__((aligned(32)))`; Codex review
  -- of #550); the function type does not keep the result's alignment,
  -- so the two are the same only with the same one too (after `static
  -- long *f (void); static P f (void);`, a third `static P f (void);`
  -- gives 8).
  let prior? ← if hidden then pure none else visibleLinkedType? name (.function idx)
  let alignHere ← match prior? with
    | some (.mk (.function pt) _ _) =>
      if pt.ret.ty.isPointer && ft.ret.ty.isPointer then
        let before ← visibleResultAlign? name idx
        pure (if (compQM default pt.ret ft.ret).1.2.2 && before == resultAlign then resultAlign
          else some 0)
      else if latest then pure resultAlign
      else visibleResultAlign? name idx
    | some _ => if latest then pure resultAlign else visibleResultAlign? name idx
    | none => pure resultAlign
  if (← lookupOrdinaryHere name) != some (.function idx) then
    bindOrdinary name (.function idx)
  setLinkedType name (.function idx) (.ofType (.function here))
  setResultAlign name alignHere
  return idx

/-- Declare or redeclare a function. Returns its index. `written` is the
typedef name the declarator is, for a function declared through a typedef
of function type (`F f;`). `resultAlign` is the alignment of its result
type, when its declarator writes the function derivation
(`Declared.resultAlign`; `Scope.resultAligns`). -/
def declareFunction (name : String) (pos : SrcPos) (dt : DeclTokens) (ft : FunType) (s : Specs)
    (a : AttrInfo) (asmLabel : Option String) (isDefinition : Bool) (written : Option String := none)
    (resultAlign : Option Nat := none) : ElabM Nat := do
  let file ← atFileScope
  -- (The latest declaration of `name` with linkage is this one, not an
  -- implicit one: `State.implicitLast`.)
  modify fun st => { st with implicitLast := st.implicitLast.erase name }
  if !file && s.storage == some .static then
    error pos "decl.block-static-function" s!"invalid storage class for function '{name}'"
  if s.storage == some .register || s.storage == some .auto || s.threadLocal then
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
  -- The atomic operations call the generic libatomic functions by their
  -- own symbols (`Ast.generatedHelpers`), where GCC 14 calls the symbol
  -- an assembler name gives the function of the name, before or after
  -- the operation (#389).
  if let some l := asmLabel then
    if l != name && (libatomicType (← get) name).isSome then
      fail pos "unsupported.libatomic-name"
        s!"an assembler name for '{name}', the libatomic function that atomic operations call, is not supported"
  -- Its `aligned` attribute (none of `_Alignas`, reported above).
  let dl ← declaredAt dt
    { loc := pos, scope := if file then .file else .block,
      status := if isDefinition then .definition else .declaration, storage := declStorage s,
      gnuAligned := a.aligned, spelling := .ofFunction ft written }
  -- (Through a typedef name of function type, `F f;`, the names below it
  -- are the typedef's.)
  if written.isNone || (← get).declaredTypesAll then
    keepDeclaredType (.mk (.function ft) {} written) true pos dt
  -- The prior declaration is found by name only: a declaration of another
  -- name with the same assembler name declares an entity of its own
  -- (`resolveSymbols`).
  let (prior, hidden) ← priorLinked name
  let st ← get
  -- A libc builtin called earlier gave `name` its prototype
  -- (`externCall`), with which GCC checks every declaration of it.
  if let some bp := st.builtinProtos[name]? then
    if !compatibleFun st bp ft then
      fail pos "decl.conflicting-types" s!"conflicting types for '{name}', whose builtin '__builtin_{name}' has another type"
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
    redeclareFunction name pos ft s a asmLabel isDefinition isAlias hidden externOrNonInline gnuDef dl
      resultAlign idx
  | some (.global _) => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  | _ =>
    if let some b ← lookupOrdinaryHere name then
      if !(b matches .function _) then
        fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
    let linkage : Linkage := if s.storage == some .static then .internal else .external
    -- A function the frontend declared on first use (`externFunction`):
    -- this first declaration of the name by the program declares it, as
    -- in GCC, so that the earlier calls are calls of it (#389).
    let made := st.madeFunctions[name]?
    if let some (mi, what, inUseId) := made then
      -- GCC 14 calls the static function at -O0, and the library's at -O2.
      if linkage == .internal then
        fail pos inUseId
          s!"'{name}' is declared 'static' after a call of the {what} function '{name}' made it a function with external linkage; not supported"
      if let some mf := st.functions[mi]? then
        if !compatibleFun st mf.type ft then
          fail pos "decl.conflicting-types" s!"'{name}' is declared with a type other than {what}'s"
      -- GCC 14 accepts an old-style definition there, whatever its
      -- parameters (with the warnings of `oldStyleBuiltin`).
      if isDefinition && !ft.prototyped then
        fail pos inUseId
          s!"an old-style definition of '{name}' after a call of the {what} function '{name}' is not supported"
    -- GCC's built-in function of the name, if it has an attribute that
    -- conflicts with GNU `noreturn`, applies it before this declaration's
    -- own; after it, the attribute stays (`kept`) or not (`builtinFirst`).
    let (noreturn, noreturnFirst, builtinRival, builtinUnknown) ← do
      match ← builtinFirst name ft s isDefinition with
      | none =>
        let (n, f) ← resolveNoreturn name ft s a none false none
        pure (n, f, false, none)
      | some (r, keep) =>
        let (n, f) ← resolveNoreturn name ft s a (some (some r)) true none
        pure <| match keep with
          | .kept => (n, f, true, none)
          | .dropped => (n, none, false, none)
          | .unknown => (n, none, false, some r)
    -- (The composite with the type the frontend declared, spelt as here.)
    let type := match made.bind (st.functions[·.1]?) with
      | some mf => respellFun (compositeFun st mf.type ft) ft
      | none => ft
    let f : FunctionDecl :=
      { name, symbol := asmLabel.getD name, type, linkage, definition := .none,
        isInline := s.isInline, noreturn, alwaysInline := a.alwaysInline, noinline := a.noinline,
        attrs := symbolAttrs a, align := a.aligned, loc := pos, declLocs := #[dl] }
    let idx := match made with
      | some (mi, _) => mi
      | none => st.functions.size
    let aux : FunAux :=
      { externOrNonInline, defined := isDefinition, gnuDef,
        gnuInline := if s.isInline then some a.gnuInline else none,
        asmLabeled := asmLabel.isSome, noreturnFirst, builtinRival, builtinUnknown }
    if made.isSome then
      renameSymbol (.function idx) name f.symbol
      modify fun st =>
        { st with
          functions := st.functions.set! idx f,
          madeFunctions := st.madeFunctions.erase name,
          linked := st.linked.insert name (.function idx),
          funAux := st.funAux.insert idx aux }
    else
      modify fun st =>
        let st := st.noteSymbol f.symbol
        { st with
          functions := st.functions.push f,
          linked := st.linked.insert name (.function idx),
          symbols := if st.symbols.contains f.symbol then st.symbols else st.symbols.insert f.symbol (.function idx),
          funAux := st.funAux.insert idx aux }
    bindOrdinary name (.function idx)
    setLinkedType name (.function idx) (.ofType (.function ft))
    -- (Not known after a declaration the frontend made, `made`.)
    setResultAlign name (if made.isSome then none else resultAlign)
    return idx

/-- The `common` (`some true`) or `nocommon` (`some false`) attribute that
a declaration of the object `idx` gives it, if any: GCC ignores `common`
(`nocommon`) after a declaration of the object that has `nocommon`
(`common`), with a warning, and the declaration then has neither. -/
def declCommon (idx : Nat) (a : AttrInfo) (pos : SrcPos) : ElabM (Option Bool) := do
  let st ← get
  match a.common with
  | some true =>
    if st.nocommonSeen.contains idx then
      warn pos "attr.ignored" "ignoring attribute 'common' because it conflicts with attribute 'nocommon'"
      return none
    modify fun st => { st with commonSeen := st.commonSeen.insert idx }
    return some true
  | some false =>
    if st.commonSeen.contains idx then
      warn pos "attr.ignored" "ignoring attribute 'nocommon' because it conflicts with attribute 'common'"
      return none
    modify fun st => { st with nocommonSeen := st.nocommonSeen.insert idx }
    return some false
  | none => return none

/-- `GlobalVar.common` and `GlobalVar.nocommon` after a declaration (GCC 11,
13 and 15, and GCC 14 with `-fcommon`, as a black box): the last tentative
definition decides (`this` for this one, from `declCommon`; `prior` from
the earlier ones), by its attribute, and without one by `-fcommon`
(`Options.fcommon`); the object is a common symbol (or `nocommon`) only
when it is an external tentative definition, not thread-local, without
`weak` or `section`. GCC accepts the attribute `common` on a thread-local
object (a TLS common symbol), which the frontend does not support; with
`-fcommon` and no attribute, a thread-local object is an ordinary
definition, as in GCC. -/
def commonAfter (name : String) (pos : SrcPos) (status thisStatus : DefStatus) (this : Option Bool)
    (prior : Bool × Bool) (linkage : Linkage) (threadLocal : Bool) (attrs : SymbolAttrs) :
    ElabM (Bool × Bool) := do
  let fcommon := (← get).opts.fcommon
  let eligible := status == .tentative && linkage == .external && !attrs.weak && attrs.sectionName.isNone
  let (c, nc) := if thisStatus == .tentative then (this.getD fcommon, this == some false) else prior
  if eligible && threadLocal && thisStatus == .tentative && this == some true then
    fail pos "unsupported.attribute" s!"attribute 'common' on the thread-local object '{name}' is not supported"
  let ok := eligible && !threadLocal
  return (c && ok, nc && ok)

/-- Declare or redeclare an object with linkage: at file scope, or `extern`
at block scope. Returns its index in the globals. -/
def declareObject (H : Hooks) (name : String) (pos : SrcPos) (dt : DeclTokens) (t : QualType) (s : Specs)
    (a : AttrInfo) (asmLabel : Option String) (init : Option Initializer) : ElabM Nat := do
  let file ← atFileScope
  if !file && s.storage != some .extern then
    fail pos "internal.declare-object" "declareObject on a block-scope object without linkage"
  -- (As in `declareFunction`: `State.implicitLast`.)
  modify fun st => { st with implicitLast := st.implicitLast.erase name }
  match s.storage with
  | some .register | some .auto =>
    fail pos "decl.file-scope-storage" s!"file-scope declaration of '{name}' specifies '{if s.storage == some .auto then "auto" else "register"}'"
  | _ => pure ()
  if t.ty.isVoid && (init.isSome || s.storage != some .extern) then
    fail pos "decl.void-object" s!"variable '{name}' declared void"
  if (← get).opts.fcommon then
    if let some (n, p) := a.ownSection then
      fail p "unsupported.attribute"
        s!"attribute '{n}' on the object '{name}' is not supported with -fcommon (GCC then gives it a section of its own)"
  -- Whether the type is incomplete at this declaration, before its
  -- initialiser completes it: the composite type with an earlier
  -- declaration's, which may give the bound (`extern long a[2]; long a[];`;
  -- `State.typeAlignedGlobals`, #350 review).
  let incompleteHere ← do
    let st ← get
    -- (Only an `aligned` attribute needs it, and only for an incomplete
    -- type.)
    if a.aligned.isNone || (qualAlign? st t).isSome then pure (qualAlign? st t).isNone
    else
      -- With the entity's type, a hidden declaration's included (GCC 14
      -- lowers `long a[2] __attribute__((aligned(4)))` to 4 after a local
      -- `a` hides it and `extern long a[] __attribute__((aligned(4)));`).
      let ct := match (← priorLinked name).1 with
        | some (.global idx) => match st.globals[idx]? with
          | some g => if compatibleQual st g.type t then compositeQual st g.type t else t
          | none => t
        | _ => t
      pure (qualAlign? st ct).isNone
  -- An array of unknown size that a braced list completes is declared
  -- with its incomplete type, which it has in its initialiser (C11
  -- 6.2.1p7, 6.7.9p22): the caller types the list once and completes it
  -- (`unboundedFor?`, `completeGlobal`). A string completes it here.
  let sized := (init.bind (unboundedFor? t)).isSome
  let t ← if init.isSome && !sized && !(← isComplete t.ty) then completeFromInit H t init pos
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
  if init.isSome && !sized && !(← isComplete t.ty) then
    fail pos "decl.incomplete-object" s!"storage size of '{name}' isn't known"
  -- C11 6.9.2p3: a tentative definition with internal linkage has a
  -- complete type. GCC accepts an incomplete array as an extension (it gets
  -- one element at the end of the translation unit).
  if status == .tentative && s.storage == some .static && t.ty.isArray &&
      !(← isComplete t.ty) && !(← gnuOk pos) then
    error pos "decl.tentative-incomplete"
      s!"array size missing in '{name}': a tentative definition with internal linkage must have a complete type"
  let align ← objectAlign t s a pos incompleteHere
  -- Whether this declaration gives the object at least its final type's
  -- alignment (`State.typeAlignedGlobals`).
  let typeAligned := a.aligned.isNone || incompleteHere
  let markAligned (idx : Nat) : ElabM Unit := do
    if typeAligned then
      modify fun st => { st with typeAlignedGlobals := st.typeAlignedGlobals.insert idx }
  let a ← tlsModelCheck s a pos
  let dl ← declaredAt dt <| withAlignSpecs
    { loc := pos, scope := if file then .file else .block, status, storage := declStorage s,
      spelling := .ofObject t } s a
  keepDeclaredType t false pos dt
  -- A libc builtin called earlier made `name` a function (`externCall`).
  if (file || s.storage == some .extern) && (← get).builtinProtos.contains name then
    fail pos "decl.conflicting-types" s!"'{name}' is declared as an object, but its builtin '__builtin_{name}' was called as a function"
  let (prior, hidden) ← priorLinked name
  let st ← get
  match prior with
  | some (.global idx) =>
    let g := st.globals[idx]!
    -- An `extern` declaration takes the linkage of the visible one, if it
    -- has linkage, and else has external linkage (6.2.2p4): when a local
    -- object hides a `static` one, the two conflict (6.2.2p7).
    let linkage :=
      if s.storage == some .static then Linkage.internal
      else if s.storage == some .extern && !hidden then g.linkage
      else .external
    if linkage != g.linkage then
      error pos "decl.linkage-conflict"
        (if linkage == .internal then s!"static declaration of '{name}' follows non-static declaration"
         else if s.storage == some .extern then s!"variable '{name}' previously declared 'static' redeclared 'extern'"
         else s!"non-static declaration of '{name}' follows static declaration")
    if !compatibleQual st g.type t then
      if transparentParamsDiffer st g.type.ty t.ty then
        fail pos "unsupported.transparent-union"
          s!"'{name}' is declared with a parameter of a member's type where another declaration has the transparent union, or the reverse (GCC accepts it; not supported)"
      fail pos "decl.conflicting-types" s!"conflicting types for '{name}'"
    if g.threadLocal != s.threadLocal then
      fail pos "decl.thread-local-mismatch"
        (if s.threadLocal then s!"thread-local declaration of '{name}' follows non-thread-local declaration"
         else s!"non-thread-local declaration of '{name}' follows thread-local declaration")
    if g.status == .definition && status == .definition then
      fail pos "decl.redefinition" s!"redefinition of '{name}'"
    -- GCC 14 gives the object the composite type, `may_alias` where either
    -- declaration's is (`Quals.withMayAliasOf`), at any depth, and honours
    -- it for the uses before the redeclaration too (`extern double *p;`,
    -- then `*p = 1`, then `D *p;`), which the AST has typed with the
    -- earlier type: not supported.
    if (← get).mayAliasSeen && addsMayAlias g.type t then
      fail pos "unsupported.attribute"
        s!"a redeclaration of '{name}' that makes its type 'may_alias' is not supported"
    let symbol ← match asmLabel with
      | some l =>
        if st.asmLabeledGlobals.contains idx && l != g.symbol then
          warn pos "decl.asm-label-conflict"
            s!"assembler name '{l}' for '{name}' ignored: it conflicts with the earlier '{g.symbol}'"
          pure g.symbol
        else pure l
      | none => pure g.symbol
    renameSymbol (.global idx) g.symbol symbol
    linkName name (.global idx)
    if asmLabel.isSome then
      modify fun st => { st with asmLabeledGlobals := st.asmLabeledGlobals.insert idx }
    let status' := match g.status, status with
      | .definition, _ | _, .definition => DefStatus.definition
      | .tentative, _ | _, .tentative => .tentative
      | _, _ => .declaration
    let loc := if status == .definition then pos else g.loc
    -- `GlobalVar.outputLoc`: the first declaration that is a definition,
    -- of a thread-local object or with a section.
    let place := if g.threadLocal || g.status != .declaration || g.attrs.sectionName.isSome then
        some (g.outputLoc.getD g.loc)
      else if status != .declaration || (symbolAttrs a).sectionName.isSome then some pos
      else none
    let attrs ← mergeSymbolAttrs pos name g.attrs (symbolAttrs a)
    let (common, nocommon) ← commonAfter name pos status' status (← declCommon idx a pos)
      (g.common, g.nocommon) g.linkage g.threadLocal attrs
    let st ← get
    let g' : GlobalVar :=
     { g with
      symbol,
      -- The typedef name is the definition's, else the first
      -- declaration's.
      type := (compositeQual st g.type t).withWritten
        (if status == .definition then t.written else g.type.written),
      status := status', align := max g.align align,
      explicitAlign := maxAlign g.explicitAlign (explicitAlignOf s a),
      tlsModel := a.tlsModel <|> g.tlsModel,
      attrs, loc, outputLoc := place.filter (· != loc), declLocs := g.declLocs.push dl, common,
      nocommon }
    -- Its type here: the composite with the visible declaration's, if it
    -- has linkage, and else its own (C11 6.2.7p4). Where the two differ in
    -- the alignments of aligned types (`Quals.align`, which compatibility
    -- ignores), GCC keeps the visible declaration's for an object with
    -- external linkage, and this one's for one with internal linkage
    -- (`static L *p; static long *p;` gives `__alignof__ (*p)` 8, `L *p;
    -- long *p;` 16, for `typedef long L __attribute__((aligned(16)))`;
    -- also through a block-scope `extern long *p;`, in its block; #550),
    -- and a pointer type that differs has none (`gccMergeQ`). (The
    -- object's own `type` keeps its declarations' composite.)
    let here : QualType ← if hidden then pure t else do
      let pv := (← visibleLinkedType? name (.global idx)).getD g.type
      if g.linkage == .internal then
        pure ((gccMerge t pv).withWritten t.written)
      else
        pure ((gccMerge pv t).withWritten
          (if status == .definition then t.written else pv.written))
    modify fun st => { st with globals := st.globals.set! idx g', redeclarations := st.redeclarations + 1 }
    if (← lookupOrdinaryHere name) != some (.global idx) then
      bindOrdinary name (.global idx)
    setLinkedType name (.global idx) here
    markAligned idx
    return idx
  | some (.function _) => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  | _ =>
    if let some b ← lookupOrdinaryHere name then
      match b with
      | .global i =>
        -- A block-scope `static` object of this scope (6.7p3).
        if (st.globals[i]?.map (·.linkage)) == some .none then
          fail pos "decl.linkage-conflict" s!"extern declaration of '{name}' follows declaration with no linkage"
      | _ => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
    let linkage : Linkage := if s.storage == some .static then .internal else .external
    -- A thread-local object declared first at block scope is output
    -- before the function definition the declaration is in
    -- (`GlobalVar.outputLoc`).
    let fnLoc : Option SrcPos := match st.fn with
      | some fc => match st.linked[fc.name]? with
        | some (.function i) => st.functions[i]?.map (·.loc)
        | _ => none
      | none => none
    let outputLoc := if (s.threadLocal || (symbolAttrs a).sectionName.isSome) && !file then fnLoc
      else none
    let idx := st.globals.size
    let (common, nocommon) ← commonAfter name pos status status (← declCommon idx a pos)
      (false, false) linkage s.threadLocal (symbolAttrs a)
    let g : GlobalVar :=
      { name, symbol := asmLabel.getD name, type := t, linkage, status, threadLocal := s.threadLocal,
        tlsModel := a.tlsModel, align, explicitAlign := explicitAlignOf s a, attrs := symbolAttrs a,
        loc := pos, outputLoc, declLocs := #[dl], common, nocommon }
    modify fun st =>
      let st := (st.noteSymbol g.symbol).noteLinked name
      { st with
        globals := st.globals.push g,
        linked := st.linked.insert name (.global idx),
        symbols := if st.symbols.contains g.symbol then st.symbols else st.symbols.insert g.symbol (.global idx),
        asmLabeledGlobals := if asmLabel.isSome then st.asmLabeledGlobals.insert idx
          else st.asmLabeledGlobals }
    bindOrdinary name (.global idx)
    setLinkedType name (.global idx) t
    markAligned idx
    return idx

/-- Whether a declaration's specifiers declare a tag or enumeration
constants, so that it declares something without declarators. -/
def declaresTag (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ (some _) _ _ _)) => true
    | .type (.struct _ (.mk _ _ none (some _) _ _)) => true
    | .type (.enum _ _) => true
    | _ => false

end LeanCFrontend.Elab
