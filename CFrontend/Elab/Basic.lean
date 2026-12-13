/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import CFrontend.Ast.Program
import CFrontend.Options
import CFrontend.Syntax.Cst

/-!
# The elaboration monad

The elaborator's state: the target and dialect, the composite and enum
tables, the scope stack for ordinary identifiers and tags, the globals and
functions declared so far, and the diagnostics. Errors are reported into
the state and then thrown; declarations and statements catch them, which is
how elaboration recovers. Because `EStateM` keeps its state when an
exception is thrown, scopes and tables stay consistent after recovery.
-/

namespace CFrontend.Elab

open Ast

/-- What an ordinary identifier denotes in a scope. -/
inductive OrdBinding where
  | typedef (t : QualType)
  /-- An enumeration constant, with its value and type. -/
  | enumConst (value : Int) (ty : QualType)
  /-- A local object, by unique name. -/
  | local (name : String) (ty : QualType)
  /-- An object with linkage or static storage: index into `State.globals`. -/
  | global (idx : Nat)
  /-- A function: index into `State.functions`. -/
  | function (idx : Nat)
  deriving Repr, Inhabited, BEq

inductive TagBinding where
  | composite (id : CompositeId)
  | enum (id : EnumId)
  deriving Repr, Inhabited, BEq

inductive ScopeKind where
  | file
  | block
  /-- A function prototype scope (C11 6.2.1p4). -/
  | prototype
  deriving Repr, Inhabited, BEq

structure Scope where
  kind : ScopeKind
  ordinary : Std.HashMap String OrdBinding := {}
  tags : Std.HashMap String TagBinding := {}
  deriving Inhabited

/-- What the declarations of a function seen so far say, beyond its
`FunctionDecl`. -/
structure FunAux where
  /-- Whether some file-scope declaration has `extern` or lacks `inline`
  (C11 6.7.4p7). -/
  externOrNonInline : Bool := false
  /-- Whether it is defined (an alias counts as a definition). -/
  defined : Bool := false
  /-- For a definition with `gnu_inline`, whether that definition is
  external. -/
  gnuDef : Option Bool := none
  /-- Whether the `inline` declarations have `gnu_inline`, from the first
  one; GCC requires them to agree. -/
  gnuInline : Option Bool := none
  /-- For an old-style definition (an identifier list, or `()` before C23),
  its parameter types after the default argument promotions, for the
  checks of C11 6.7.6.3p15 against prototypes. -/
  krParams : Option (List QualType) := none
  /-- Whether some declaration gave it an assembler name, even one equal to
  its C name. -/
  asmLabeled : Bool := false
  deriving Inhabited

structure State where
  target : Target
  dialect : Dialect
  opts : Options
  composites : Array Composite := #[]
  enums : Array EnumInfo := #[]
  /-- Innermost last; index 0 is file scope. -/
  scopes : Array Scope := #[{ kind := .file }]
  globals : Array GlobalVar := #[]
  functions : Array FunctionDecl := #[]
  strings : Array StringData := #[]
  /-- Every identifier with external or internal linkage declared so far,
  including at block scope (C11 6.2.2p4 refers to these). -/
  linked : Std.HashMap String OrdBinding := {}
  diags : Array Diagnostic := #[]
  errors : Nat := 0
  /-- The type `__builtin_va_list`. -/
  vaList : QualType := default
  fresh : Nat := 0
  /-- Per function (by index), what its declarations so far say
  (`FunAux`). -/
  funAux : Std.HashMap Nat FunAux := {}
  /-- Files that the preprocessor marked as system headers; warnings in
  them are not reported. -/
  systemFiles : Std.HashSet String := {}
  /-- The structures, unions and enums whose definitions are being
  elaborated (their member or enumerator lists are open), so that a nested
  definition of the same tag is rejected rather than taken for a
  completion of a forward declaration. -/
  definingComposites : Std.HashSet CompositeId := {}
  definingEnums : Std.HashSet EnumId := {}
  /-- The completed structures with a flexible array member, and the
  completed unions that contain one (through unions), computed once when
  each is completed (`containsFlexibleArray`). -/
  flexContaining : Std.HashSet CompositeId := {}
  /-- The objects (by index into `globals`) that some declaration gave an
  assembler name, even one equal to the C name. -/
  asmLabeledGlobals : Std.HashSet Nat := {}
  /-- The source regions written under `__extension__`. -/
  extRegions : Array (SrcPos × SrcPos) := #[]
  deriving Inhabited

abbrev ElabM := EStateM Unit State

instance : Inhabited (ElabM α) := ⟨throw ()⟩

def rangeAt (p : SrcPos) : Option SrcRange := some ⟨p, p⟩

def report (d : Diagnostic) : ElabM Unit := modify fun s =>
  let inSystem := match d.range with
    | some r => s.systemFiles.contains r.start.file
    | none => false
  if d.severity == .warning && (s.opts.noWarnings || inSystem) then s
  else { s with diags := s.diags.push d,
                errors := if d.severity == .error then s.errors + 1 else s.errors }

def error (pos : SrcPos) (id msg : String) : ElabM Unit :=
  report (.error id msg (rangeAt pos))

def warn (pos : SrcPos) (id msg : String) : ElabM Unit :=
  report (.warning id msg (rangeAt pos))

/-- Report an error and abandon the current declaration or statement. -/
def fail (pos : SrcPos) (id msg : String) : ElabM α := do
  error pos id msg
  throw ()

/-- A diagnostic for an error that `-fpermissive` downgrades to a warning. -/
def permissiveError (pos : SrcPos) (id msg : String) : ElabM Unit := do
  if (← get).opts.permissive then warn pos id msg else error pos id msg

/-- Run `x`; if it fails, run `recover`. Diagnostics are kept. -/
def recovering (x : ElabM α) (recover : ElabM α) : ElabM α :=
  tryCatch x fun _ => recover

/-- Run `x` for its diagnostics only: every other change it makes to the
state is undone, whether it succeeds or fails. -/
def checkOnly (x : ElabM α) : ElabM Unit := do
  let s ← get
  let restore := fun (s' : State) => set { s with diags := s'.diags, errors := s'.errors }
  try
    let _ ← x
    restore (← get)
  catch e =>
    restore (← get)
    throw e

/-- Run `x` with `enter` applied to the state, and `leave` applied after it,
whether it succeeds or fails. -/
def whileDefining (enter leave : State → State) (x : ElabM α) : ElabM α := do
  modify enter
  try
    let r ← x
    modify leave
    return r
  catch e =>
    modify leave
    throw e

def target : ElabM Target := return (← get).target
def dialect : ElabM Dialect := return (← get).dialect
def isC23 : ElabM Bool := return (← get).dialect.std == .c23
def isGnu : ElabM Bool := return (← get).dialect.gnu

/-- Whether the token at `p` lies in the region of tokens from `a` to `b`,
by their offsets in the text the lexer read, so by token occurrence: a
`#line` that maps a later token to the presumed position of an earlier one
does not put it in the earlier one's region. -/
def _root_.CFrontend.SrcPos.within (p a b : SrcPos) : Bool :=
  a.offset ≤ p.offset && p.offset ≤ b.offset

/-- Whether a GNU extension that ISO C makes a constraint violation (a GCC
pedantic error) is accepted at `pos`: in a GNU dialect, under
`__extension__`, or in a system header, as GCC accepts it. -/
def gnuOk (pos : SrcPos) : ElabM Bool := do
  let s ← get
  return s.dialect.gnu || s.systemFiles.contains pos.file ||
    s.extRegions.any fun (a, b) => pos.within a b

/-! ## Scopes -/

def pushScope (k : ScopeKind) : ElabM Unit :=
  modify fun s => { s with scopes := s.scopes.push { kind := k } }

def popScope : ElabM Unit :=
  modify fun s => if s.scopes.size ≤ 1 then s else { s with scopes := s.scopes.pop }

def withScope (k : ScopeKind) (x : ElabM α) : ElabM α := do
  pushScope k
  let n := (← get).scopes.size
  try
    let r ← x
    modify fun s => { s with scopes := s.scopes.extract 0 (n - 1) }
    return r
  catch e =>
    modify fun s => { s with scopes := s.scopes.extract 0 (n - 1) }
    throw e

def atFileScope : ElabM Bool := return (← get).scopes.size == 1

def currentScopeKind : ElabM ScopeKind := do
  let s ← get
  return (s.scopes.back?.map (·.kind)).getD .file

def lookupOrdinary (name : String) : ElabM (Option OrdBinding) := do
  let s ← get
  let mut i := s.scopes.size
  while i > 0 do
    i := i - 1
    if let some b := s.scopes[i]!.ordinary[name]? then return some b
  return none

/-- The binding of `name` in the innermost scope only. -/
def lookupOrdinaryHere (name : String) : ElabM (Option OrdBinding) := do
  let s ← get
  return s.scopes.back?.bind (·.ordinary[name]?)

def bindOrdinary (name : String) (b : OrdBinding) : ElabM Unit := modify fun s =>
  match s.scopes.back? with
  | some sc => { s with scopes := s.scopes.pop.push { sc with ordinary := sc.ordinary.insert name b } }
  | none => s

def bindOrdinaryAtFile (name : String) (b : OrdBinding) : ElabM Unit := modify fun s =>
  if h : 0 < s.scopes.size then
    let sc := s.scopes[0]
    { s with scopes := s.scopes.set 0 { sc with ordinary := sc.ordinary.insert name b } }
  else s

def lookupTag (name : String) : ElabM (Option TagBinding) := do
  let s ← get
  let mut i := s.scopes.size
  while i > 0 do
    i := i - 1
    if let some b := s.scopes[i]!.tags[name]? then return some b
  return none

def lookupTagHere (name : String) : ElabM (Option TagBinding) := do
  return (← get).scopes.back?.bind (·.tags[name]?)

def bindTag (name : String) (b : TagBinding) : ElabM Unit := modify fun s =>
  match s.scopes.back? with
  | some sc => { s with scopes := s.scopes.pop.push { sc with tags := sc.tags.insert name b } }
  | none => s

/-- A fresh name containing a `.`, which no C identifier contains. -/
def freshName (base : String) : ElabM String := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s!"{base}.{s.fresh}"

/-! ## Tables -/

def getComposite (id : CompositeId) : ElabM Composite := do
  return (← get).composites[id]!

/-- Replace a composite-table entry, keeping where it was declared. -/
def setComposite (id : CompositeId) (c : Composite) : ElabM Unit :=
  modify fun s =>
    let keep := fun (old : Composite) => { c with fileScope := old.fileScope }
    { s with composites := s.composites.modify id keep }

def newComposite (c : Composite) : ElabM CompositeId := do
  let c := { c with fileScope := ← atFileScope }
  let s ← get
  set { s with composites := s.composites.push c }
  return s.composites.size

def getEnum (id : EnumId) : ElabM EnumInfo := return (← get).enums[id]!

/-- Replace an enum-table entry, keeping where it was declared. -/
def setEnum (id : EnumId) (e : EnumInfo) : ElabM Unit :=
  modify fun s =>
    let keep := fun (old : EnumInfo) => { e with fileScope := old.fileScope }
    { s with enums := s.enums.modify id keep }

def newEnum (e : EnumInfo) : ElabM EnumId := do
  let e := { e with fileScope := ← atFileScope }
  let s ← get
  set { s with enums := s.enums.push e }
  return s.enums.size

/-! ## Type properties -/

/-- Size and alignment of a complete object type, or `none` for incomplete
and function types. -/
partial def typeLayout (s : State) : CType → Option ScalarLayout
  | .void => none
  | .int k => some (s.target.intLayout k)
  | .enum id =>
    match s.enums[id]? with
    | some e => if e.complete then some (s.target.intLayout e.compatible) else none
    | none => none
  | .float k => some (s.target.floatLayout k)
  | .pointer _ | .nullptr => some s.target.pointer
  | .array elem (.fixed n) => (typeLayout s elem.ty).map fun l => ⟨n * l.size, l.align⟩
  | .array _ .incomplete => none
  | .function _ => none
  | .composite id =>
    match s.composites[id]? with
    | some c => if c.complete then some ⟨c.size, c.align⟩ else none
    | none => none

def layoutOf? (t : CType) : ElabM (Option ScalarLayout) := return typeLayout (← get) t

def isComplete (t : CType) : ElabM Bool := return (typeLayout (← get) t).isSome

/-- Whether a type is a structure with a flexible array member, or a union
with such a member (through unions). Each composite's answer is computed
once, when it is completed (`noteFlexContaining`), so this takes constant
time however the types share members. -/
def containsFlexibleArray (t : CType) : ElabM Bool := do
  match t with
  | .composite id => return (← get).flexContaining.contains id
  | _ => return false

/-- Record whether a composite just completed contains a flexible array
member: it has one itself, or it is a union with a member that does (whose
answer is already recorded, as members are complete). -/
def noteFlexContaining (id : CompositeId) : ElabM Unit := do
  let c ← getComposite id
  let mut yes := c.hasFlexibleArray
  if c.isUnion && !yes then
    for m in c.members do
      if ← containsFlexibleArray m.type.ty then yes := true; break
  if yes then modify fun s => { s with flexContaining := s.flexContaining.insert id }

/-- The integer kind of an integer or enumerated type. -/
def intKindOf? (s : State) : CType → Option IntKind
  | .int k => some k
  | .enum id => s.enums[id]?.map (·.compatible)
  | _ => none

def _root_.CFrontend.Ast.CType.isInteger : CType → Bool
  | .int _ | .enum _ => true
  | _ => false

def _root_.CFrontend.Ast.CType.isArithmetic : CType → Bool
  | .int _ | .enum _ | .float _ => true
  | _ => false

def _root_.CFrontend.Ast.CType.isScalar : CType → Bool
  | .int _ | .enum _ | .float _ | .pointer _ | .nullptr => true
  | _ => false

def _root_.CFrontend.Ast.CType.isPointer : CType → Bool
  | .pointer _ => true
  | _ => false

def _root_.CFrontend.Ast.CType.isVoid : CType → Bool
  | .void => true
  | _ => false

def _root_.CFrontend.Ast.CType.isFunction : CType → Bool
  | .function _ => true
  | _ => false

def _root_.CFrontend.Ast.CType.isArray : CType → Bool
  | .array _ _ => true
  | _ => false

def _root_.CFrontend.Ast.CType.isLongDouble : CType → Bool
  | .float .longDouble => true
  | _ => false

def intType (k : IntKind) : QualType := .ofType (.int k)
def sizeTType : ElabM QualType := return intType (← target).sizeT

/-- The integer promotion of an integer kind (C11 6.3.1.1p2). -/
def promoteKind (t : Target) (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then
    if t.intMax k ≤ t.intMax .int then .int else .uint
  else k

/-- The unsigned integer kind of the same rank. -/
def _root_.CFrontend.IntKind.toUnsigned : IntKind → IntKind
  | .char | .schar => .uchar
  | .short => .ushort
  | .int => .uint
  | .long => .ulong
  | .llong => .ullong
  | .int128 => .uint128
  | k => k

/-- The common integer kind of the usual arithmetic conversions, for two
promoted kinds (C11 6.3.1.8p1). -/
def commonIntKind (t : Target) (a b : IntKind) : IntKind :=
  if a == b then a
  else if t.isSigned a == t.isSigned b then
    if a.rank ≥ b.rank then a else b
  else
    let (u, sg) := if t.isSigned a then (b, a) else (a, b)
    if u.rank ≥ sg.rank then u
    else if t.intMax u ≤ t.intMax sg then sg
    else sg.toUnsigned

/-- Whether `v` is representable in integer kind `k`. -/
def fitsIn (t : Target) (k : IntKind) (v : Int) : Bool :=
  t.intMin k ≤ v && v ≤ (t.intMax k : Int)

/-- Convert `v` to integer kind `k` (C11 6.3.1.3): modulo 2^width for
unsigned kinds; for signed kinds GCC also reduces modulo 2^width. -/
def wrapTo (t : Target) (k : IntKind) (v : Int) : Int :=
  if k == .bool then (if v == 0 then 0 else 1)
  else
    let w := t.intWidth k
    let m : Int := (2 ^ w : Nat)
    let r := v % m
    let r := if r < 0 then r + m else r
    if t.isSigned k && r > (t.intMax k : Int) then r - m else r

/-! ## Compatibility and composite types (C11 6.2.7) -/

mutual
partial def compatibleType (s : State) (a b : CType) : Bool :=
  match a, b with
  | .void, .void => true
  | .int x, .int y => x == y
  | .enum x, .enum y => x == y
  -- An incomplete enum (a GNU forward declaration) is compatible with no
  -- integer type: its compatible type is not known yet.
  | .enum x, .int k | .int k, .enum x =>
    (s.enums[x]?.bind fun e => if e.complete then some e.compatible else none) == some k
  | .float x, .float y => x == y
  | .pointer p, .pointer q => compatibleQual s p q
  | .array e n, .array f m =>
    compatibleQual s e f &&
      (match n, m with
       | .fixed i, .fixed j => i == j
       | _, _ => true)
  | .function f, .function g => compatibleFun s f g
  | .composite x, .composite y => x == y
  | .nullptr, .nullptr => true
  | _, _ => false

partial def compatibleQual (s : State) (a b : QualType) : Bool :=
  a.quals == b.quals && compatibleType s a.ty b.ty

partial def compatibleFun (s : State) (f g : FunType) : Bool :=
  compatibleQual s f.ret g.ret &&
  (match f.prototyped, g.prototyped with
   | true, true =>
     f.variadic == g.variadic && f.params.length == g.params.length &&
       (f.params.zip g.params).all fun (p, q) => compatibleQual s p.unqual q.unqual
   | true, false => !f.variadic && f.params.all (fun p => selfPromoting s p.ty)
   | false, true => !g.variadic && g.params.all (fun p => selfPromoting s p.ty)
   | false, false => true)

/-- A parameter type compatible with an unprototyped declaration must be
compatible with its default argument promotion (6.7.6.3p15). -/
partial def selfPromoting (s : State) : CType → Bool
  | .float .float => false
  | t => match intKindOf? s t with
    | some k => promoteKind s.target k == k
    | none => true
end

mutual
/-- The composite type of two compatible types (C11 6.2.7p3). -/
partial def compositeType (s : State) (a b : CType) : CType :=
  match a, b with
  | .pointer p, .pointer q => .pointer (compositeQual s p q)
  | .array e n, .array f m =>
    .array (compositeQual s e f) (match n with | .incomplete => m | _ => n)
  | .function f, .function g => .function (compositeFun s f g)
  | _, _ => a

partial def compositeQual (s : State) (a b : QualType) : QualType :=
  .mk (compositeType s a.ty b.ty) a.quals (a.written <|> b.written)

partial def compositeFun (s : State) (f g : FunType) : FunType :=
  let ret := compositeQual s f.ret g.ret
  match f.prototyped, g.prototyped with
  | true, true =>
    .mk ret ((f.params.zip g.params).map fun (p, q) => compositeQual s p q) f.variadic true
  | true, false => .mk ret f.params f.variadic true
  | false, true => .mk ret g.params g.variadic true
  | false, false => .mk ret [] false false
end

/-! ## Printing types, for diagnostics -/

/-- A type in C syntax, as an abstract declarator wrapped around `inner`
(a declarator, or empty). -/
partial def showQualType (s : State) (q : QualType) (inner : String := "") : String :=
  go q inner false
where
  quals (q : Quals) : String :=
    " ".intercalate ((if q.const then ["const"] else []) ++ (if q.volatile then ["volatile"] else []) ++
      (if q.restrict then ["restrict"] else []))
  elemQuals (q : QualType) : Quals :=
    match q.ty with
    | .array e _ => e.quals.union (elemQuals e)
    | _ => {}
  withInner (base inner : String) : String :=
    if inner.isEmpty then base else base ++ " " ++ inner
  baseName : CType → String
    | .void => "void"
    | .nullptr => "nullptr_t"
    | .int k => match k with
      | .bool => "_Bool" | .char => "char" | .schar => "signed char"
      | .uchar => "unsigned char" | .short => "short" | .ushort => "unsigned short"
      | .int => "int" | .uint => "unsigned int" | .long => "long"
      | .ulong => "unsigned long" | .llong => "long long" | .ullong => "unsigned long long"
      | .int128 => "__int128" | .uint128 => "unsigned __int128"
    | .enum id => match s.enums[id]? >>= (·.tag) with
      | some t => s!"enum {t}"
      | none => "enum <anonymous>"
    | .float .float => "float"
    | .float .double => "double"
    | .float .longDouble => "long double"
    | .composite id => match s.composites[id]? with
      | some c => (if c.isUnion then "union " else "struct ") ++ (c.tag.getD "<anonymous>")
      | none => "struct <unknown>"
    | _ => "?"
  go (q : QualType) (inner : String) (innerIsPtr : Bool) : String :=
    -- An array type written with a typedef name and qualified (`const A`)
    -- carries the qualifiers on its elements.
    let qs := quals (if q.written.isSome then q.quals.union (elemQuals q) else q.quals)
    match q.written with
    | some n => withInner (if qs.isEmpty then n else qs ++ " " ++ n) inner
    | none =>
      match q.ty with
      | .pointer p =>
        let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
        go p (star ++ inner) true
      | .array e n =>
        let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
        let len := match n with | .fixed k => toString k | .incomplete => ""
        go e (i ++ "[" ++ len ++ "]") false
      | .function f =>
        let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
        let ps := if !f.prototyped then "" else
          if f.params.isEmpty && !f.variadic then "void" else
          ", ".intercalate (f.params.map (go · "" false) ++ (if f.variadic then ["..."] else []))
        go f.ret (i ++ "(" ++ ps ++ ")") false
      | t => withInner (if qs.isEmpty then baseName t else qs ++ " " ++ baseName t) inner

def showType (q : QualType) : ElabM String := return showQualType (← get) q

end CFrontend.Elab
