/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Dump
import LeanCFrontend.Elab.ConstEval
import LeanCFrontend.Elab.StaticInit
import LeanCFrontend.Layout
import LeanCFrontend.Util.Str
import LeanCFrontend.Util.Sort
import LeanCFrontend.Link
import LeanCFrontend.Elab.VLA
import LeanCFrontend.Elab.Fenv
import LeanCFrontend.Emit.Elementwise
import LeanCFrontend.Emit.TypeNames

/-!
# `--emit=c`: the elaborated AST printed as C

`emitC` prints an elaborated program as C that GCC accepts with
`-std=gnu17` (`-std=gnu2x` for C23 input). The output makes the
elaboration visible:

- every conversion node is an explicit cast, except lvalue conversion and
  decay, which C syntax cannot spell; `toVoid` is `(void)`;
- every operator is fully parenthesised;
- every composite is defined with all its members, with the attributes
  that make GCC reproduce its layout, and the layout is checked with
  `_Static_assert` on `sizeof`, `_Alignof` and the `offsetof` of every
  ordinary member;
- static data is printed from its typed initialiser, with designators;
- automatic initialisers are printed as their `InitStep`s, in order;
- generated names (string literals, lifted block-scope statics, compound
  literals, renamed locals) are mangled to C identifiers.

The conventions are documented in `docs/AST.md` (*`--emit=c`*). The output
is deterministic: it depends only on the program.
-/

namespace LeanCFrontend.Emit

open LeanCFrontend.Ast

/-! ## Names -/

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all isIdentChar

/-- The base of the C name of a generated name: every character that cannot
appear in an identifier becomes `_`, and a leading `.` gives `__`
(`.str.4` becomes `__str_4`, `x.3` becomes `x_3`). Collisions are resolved
by `pick`. -/
def mangle (s : String) : String :=
  let r := String.ofList (s.toList.map fun c => if isIdentChar c then c else '_')
  let r := if s.startsWith "." then "_" ++ r else r
  match r.toList with
  | c :: _ => if c.isDigit then "_" ++ r else r
  | [] => "_"

/-- `s` without trailing `_N` suffixes (`x_3_1` is `x`). -/
def stripNumSuffixes (s : String) : String := Id.run do
  let mut parts := s.splitOn "_"
  while parts.length > 1 && (parts.getLast?.map fun t => !t.isEmpty && t.all Char.isDigit).getD false do
    parts := parts.dropLast
  let r := "_".intercalate parts
  return if r.isEmpty then s else r

/-- `base`, or the first of `base_1`, `base_2`, ... that is in none of the
sets `used`. Of the `n + 1` candidates up to `base_n`, where `n` is the
total size of the sets, one is free, so the search always succeeds (the
final fallback is unreachable). -/
def pick (used : List (Std.HashSet String)) (base : String) : String := Id.run do
  let taken (x : String) := used.any (·.contains x)
  if !taken base then return base
  let bound := used.foldl (· + ·.size) 0
  for k in [1:bound + 1] do
    let c := s!"{base}_{k}"
    if !taken c then return c
  return s!"{base}_{bound + 1}"

structure Names where
  /-- Per composite: its tag in the output (empty for composite 0 and for
  anonymous members, which are printed inline). -/
  compTag : Array String
  /-- Per composite: the typedef it is printed as, when its alignment comes
  from an `aligned` typedef (`typedefAligned`); empty otherwise. -/
  compTypedef : Array String := #[]
  /-- Per composite: the base of the names of the typedefs its atomic
  types are printed as when they have the composite's own alignment where
  the usual atomic one is larger (atomic types formed while the composite
  was incomplete, `docs/AST.md`, *Atomic types*), one per `const` and
  `volatile` qualifiers (`atomicTypedefName`); empty for a composite whose
  atomic alignment is its own. -/
  compAtomic : Array String := #[]
  /-- Per composite: whether it is the type of an anonymous member. -/
  inlineComp : Array Bool
  enumTag : Array String
  enumerators : Array (Array String)
  /-- Symbol (of a global, function or string) to C identifier. -/
  sym : Std.HashMap String String
  /-- Per function: unique local name to C identifier. The incoming
  parameter of a K&R parameter whose type changes is under `name#in`. -/
  fnLocals : Array (Std.HashMap String String)
  /-- The typedef for the structure behind `__builtin_va_list`. -/
  vaTag : String
  /-- The typedef for the function type without a prototype `int ()` in
  C23 (`Ctx.noproto`). -/
  noprotoTag : String := "__lcf_noproto"
  /-- The function the output implicitly declares for that typedef when no
  function of the program can be (`noprotoWitness?`). -/
  noprotoFn : String := "__lcf_noproto_fn"
  /-- The tag of the structure whose bit-fields spell GCC's integer types
  of their widths (`bitsTypeName`). -/
  bitsTag : String := "__lcf_bits"
  /-- Every ordinary identifier the output declares. -/
  used : Std.HashSet String
  /-- The names of the objects and functions named like builtins, and
  their names in the output (`renameBuiltinSpelt`, #477). -/
  builtinRenamed : Std.HashMap String String := {}
  deriving Inhabited

/-! ## The printing monad -/

structure Ctx where
  t : Target
  dialect : Dialect
  p : Program
  st : Elab.State
  n : Names
  locals : Std.HashMap String String := {}
  localVars : Std.HashMap String LocalVar := {}
  /-- With file-scope asm: string literals are printed as literals, and
  the sources of automatic initialisations are `static const` objects of
  the body, as in an inline definition, so that GCC outputs them as it
  does the original's constants (read-only, not among the objects). -/
  literalStrings : Bool := false
  /-- With file-scope asm, the function definition (by index) each lifted
  block-scope static is in, by symbol: the last defined before it. -/
  staticOwner : Std.HashMap String Nat := {}
  /-- The lifted block-scope statics whose initialisers take the address
  of a label (`&&L`, `DataItem.labelAddr`), and those whose initialisers
  refer to one of them, with the function definition (by index) whose
  label it is: they are printed in that function, where `&&L` means the
  label (`docs/AST.md`, *Labels as values*). -/
  labelOwner : Std.HashMap String Nat := {}
  /-- Per bound: the text its `vlaBound` statement sets it to, instead of
  its expression. -/
  boundText : Std.HashMap String String := {}
  /-- In a parameter declarator: per bound of an earlier parameter, the
  dimension of it whose length it is (`(*p)`), whose size is printed as
  `sizeof`. -/
  sizeOfBound : Std.HashMap String String := {}
  /-- In a parameter declarator: array types printed as a type specifier,
  `__typeof__ (D)` for a designator `D` of an earlier parameter's
  dimension (`sharedDesignator`), so that the type shares its bound. -/
  typeofs : List (CType × String) := []
  /-- Whether a function type without a prototype is printed as the
  typedef `Names.noprotoTag` (`noprotoWitness?`, #425): in C23, which has
  no declarator for one, `()` being a prototype. -/
  noproto : Bool := false
  /-- Printing a size expression in a parameter declarator, where the
  body's locals cannot be named: the bounds that a type name in it sets
  (`(({ b = n; }), b * 4)`, from `sizeof (int[n])`) are printed as the type
  name. -/
  inDecl : Bool := false
  /-- Printing the initialiser of an object with static storage. -/
  inStaticInit : Bool := false
  lastParam : String := ""
  switchKind : IntKind := .int
  /-- The automatic objects (and compound literals) of the function that
  have a `const` subobject: declared with an initialiser at the point of
  their initialisation, since assigning to them is invalid. -/
  declAtInit : Std.HashSet String := {}
  /-- The compound literals of `__sync_val_compare_and_swap` that the
  function's output prints as the builtin and does not declare
  (`syncValCas?`): those referred to only by the pattern. -/
  syncLits : Std.HashSet String := {}
  /-- Printing the body of a statement expression, which is one line: a
pragma is printed as a `_Pragma` operator. -/
  oneLine : Bool := false
  /-- Printing an inline definition with external linkage (`inlineOnly`),
  which must not refer to identifiers with internal linkage (C11 6.7.4p3):
  string literals are printed as literals, and the objects it needs (lifted
  statics, initialiser sources) are `static const` objects of its body. -/
  inlineOnly : Bool := false
  /-- The state of `#pragma STDC FENV_ACCESS` in the scope being printed
  (`Elab.Fenv.scopeState`). -/
  fenvOn : Bool := false
  /-- Printing an operand of an operation with the `fenvAccess` flag: 1,
  or 2 if the operation is a conversion. A constant operand is printed as
  a read of a `static const volatile` object (`fenvConst?`). -/
  fenvParent : Nat := 0
  /-- Whether the value of the expression being printed is used where GCC
  does not fold it away: an operation with the `fenvAccess` flag printed
  elsewhere is stored to a `volatile` object (`fenvSink`). -/
  fenvSafe : Bool := true
  /-- Whether the function being printed may have operations with the
  `fenvAccess` flag: false in a program without any (`fenvProgram`), and in
  a definition without any, where `fenvOn`, `fenvParent` and `fenvSafe`
  play no part, so that `pe` does not track them for every node. -/
  fenvFn : Bool := true
  /-- Whether the definition being printed is in the scope of a file-scope
  `#pragma STDC FENV_ROUND FE_TONEAREST` (`roundNearestAt`), where
  `#pragma STDC FENV_ACCESS ON` may not be printed before it
  (`functionDef`). -/
  fileRoundNearest : Bool := false

/-- `f`, a change of the `FENV_ACCESS` fields of the context, in a
function that may have operations with the flag (`Ctx.fenvFn`); elsewhere
those fields play no part, and the context is kept (not copied for every
statement and operand). -/
@[inline] def Ctx.fenv (f : Ctx → Ctx) (c : Ctx) : Ctx := if c.fenvFn then f c else c

structure EState where
  used : Std.HashSet String
  /-- Global objects created while printing the function body being
  printed: the initialisers of character arrays from string literals, and
  the constants of `fenvConst?`. `emitC` moves them out after each
  definition. -/
  extras : Array GlobalVar := #[]
  /-- The all-zero object that zero-initialising steps copy from. -/
  zeroName : Option String := none
  /-- The number of references to the all-zero object printed in the
  function body being printed (`emitC` resets it after each definition). -/
  zeroUses : Nat := 0
  zeroSize : Nat := 1
  /-- The definitions of block-scope statics for the body of the inline
  definition being printed (`Ctx.inlineOnly`). -/
  localStatics : Array String := #[]
  /-- The lifted statics printed inside an inline definition, by symbol,
  which are not printed at file scope. -/
  moved : Std.HashSet String := {}
  /-- The block-scope statics of variably modified type declared in their
  blocks (`Stmt.vmStatic`), and the lifted objects whose initialisers
  refer to them, printed after them: none is printed at file scope. -/
  blockStatics : Std.HashSet String := {}
  /-- The lifted statics printed in a function that is not an inline
  definition (with file-scope asm), by symbol. -/
  inFunction : Std.HashSet String := {}
  /-- The helpers of the elementwise builtins that the output calls
  (`Emit.Elementwise`), each once. -/
  elementwise : Array Elementwise.Helper := #[]
  /-- Whether an integer `+=` a pointer was printed (`intPtrAddAssign`,
  `AtomicRMWOp.intPtrAdd`), which GCC 14 and later reject without
  `-fpermissive` unless `-Wint-conversion` is disabled. -/
  intPtrAdd : Bool := false
  /-- The file-scope `static const volatile` objects holding constants in
  the scope of `#pragma STDC FENV_ACCESS ON` (`fenvConst?`), by type and
  value printed. -/
  fenvConsts : Std.HashMap String String := {}
  /-- Those declared in the body of the function being printed (an inline
  definition, or with file-scope asm, `Ctx.literalStrings`). -/
  fenvLocalConsts : Std.HashMap String String := {}
  /-- Per base of `freshGlobal`, the suffix after that of the last name it
  made from it: the candidates before are all in `used`. -/
  nextFresh : Std.HashMap String Nat := {}
  /-- The typedef name that keeps a statement expression a value
  (`rvalueTypedef`), once made. -/
  rvalueName : Option String := none
  /-- The memo of the types printed by name (`TypeNames.query`). -/
  tmemo : Squash (TypeNames.Memo .c) := default
  /-- The memo of the pairs of types compared (`TypeNames.samePrint`). -/
  pmemo : Squash (TypeNames.PMemo false) := default
  /-- The number of classes printed by name (`tyDeclM`) of each hash
  (`Info.classHex`): two types with the same hash that print differently
  get different classes, `HASH.0`, `HASH.1`, ... -/
  tcount : Std.HashMap String Nat := {}
  /-- A representative of each class (`HASH.j`), from which `nameTypes`
  prints its typedef. -/
  treps : Std.HashMap String (CType × Quals) := {}

abbrev M := ReaderT Ctx (StateM EState)

/-- `base` if `k` is 0, else `base_k`. -/
def suffixed (base : String) (k : Nat) : String := if k == 0 then base else s!"{base}_{k}"

/-- The first of `suffixed base k`, for `k` from `start` up, that is not in
`used`, and its `k`. Of the `used.size + 1` candidates from `start`, one is
free, so the search always succeeds (the final fallback is unreachable). -/
def pickFrom (used : Std.HashSet String) (base : String) (start : Nat) : String × Nat := Id.run do
  for k in [start:start + used.size + 1] do
    let c := suffixed base k
    if !used.contains c then return (c, k)
  let k := start + used.size + 1
  return (suffixed base k, k)

/-- A name not used yet: `pick [used] base`. The search starts after the
last name made from `base` (`EState.nextFresh`), as every candidate before
it is used (`used` only grows): the same name, found without trying the
`k` names made before it, which made printing quadratic in the number of
objects made from one base (issue #202). -/
def freshGlobal (base : String) : M String := do
  let s ← get
  let (n, k) := pickFrom s.used base (s.nextFresh.getD base 0)
  set { s with used := s.used.insert n, nextFresh := s.nextFresh.insert base (k + 1) }
  return n

/-- The typedef name a statement expression that is only its value
declares, so that it does not read back as an lvalue (`peNode`): a name no
identifier of the program has, the same for all. -/
def rvalueTypedef : M String := do
  if let some n := (← get).rvalueName then return n
  let n ← freshGlobal "__lcf_rvalue"
  modify fun s => { s with rvalueName := some n }
  return n

/-! ## Types -/

def qualWords (q : Quals) : List String :=
  (if q.const then ["const"] else []) ++ (if q.volatile then ["volatile"] else []) ++
    (if q.restrict then ["restrict"] else [])

/-- `may_alias`, as `--emit=c` prints it. -/
def mayAliasAttr : String := "__attribute__((may_alias))"

/-- The qualifiers of a pointer type, `may_alias` among them: at a pointer
declarator the attribute applies to that pointer type (`* const
__attribute__((may_alias)) p`). -/
def ptrQualWords (q : Quals) : List String :=
  qualWords q ++ (if q.mayAlias then [mayAliasAttr] else [])

/-- The declaration of `inner` (an abstract declarator when empty) with
the specifiers `b` of a type that is not a pointer, an array nor a
function type, `may_alias` when `ma` (`Quals.mayAlias`): after the
specifiers when there is no declarator, where it applies to the type
(`double __attribute__((may_alias))`), and otherwise at the start of the
parenthesised declarator, where it applies to the type the declarator
derives from (`double (__attribute__((may_alias)) *p)`; GCC 14, and
`Elab.directDecl`). -/
def withSpecs (b inner : String) (ma : Bool) : String :=
  if !ma then (if inner.isEmpty then b else b ++ " " ++ inner)
  else if inner.isEmpty then b ++ " " ++ mayAliasAttr
  else b ++ " (" ++ mayAliasAttr ++ " " ++ inner ++ ")"

def intKindName : IntKind → String := Elab.intKindSpelling

def intSuffix : IntKind → String
  | .uint => "U" | .long => "L" | .ulong => "UL" | .llong => "LL" | .ullong => "ULL"
  | _ => ""

def compKeyword (c : Ctx) (id : CompositeId) : String :=
  if (c.p.composites[id]?.map (·.isUnion)).getD false then "union" else "struct"

/-- Whether a composite's alignment comes from an `aligned` attribute on a
typedef of it (GCC gives the typedef the alignment without rounding the
size up, which only an untagged structure can get here): its size is not a
multiple of its alignment. It is printed as a typedef. -/
def typedefAligned (comp : Composite) : Bool :=
  comp.complete && comp.tag.isNone && comp.align > 0 && comp.size % comp.align != 0

/-- The member of the structure `Names.bitsTag` whose value has GCC's
integer type of `w` bits (`IntKind.bits`). -/
def bitsMember (signed : Bool) (w : Nat) : String := s!"__{if signed then "s" else "u"}{w}"

/-- GCC's integer type of a width (`IntKind.bits`), which C does not name:
the type of the value of a bit-field of that width, through a comma
expression (which keeps it, as in GCC, and is not a bit-field itself). The
output defines the structure with the members it uses (`bitsStructDef`). -/
def bitsTypeName (tag : String) (signed : Bool) (w : Nat) : String :=
  s!"__typeof__((0, ((struct {tag} *)0)->{bitsMember signed w}))"

/-- The definition of the structure `bitsTypeName` refers to, with a
member for each of `ws` (signedness and width), declared with its carrier
type (`IntKind.carrier`). -/
def bitsStructDef (tag : String) (ws : List (Bool × Nat)) : String :=
  let ms := ws.map fun (sg, w) => s!" {Elab.intKindSpelling (IntKind.bits sg w).carrier} {bitsMember sg w} : {w};"
  s!"struct {tag} \{{String.join ms} };"

/-- The typedef of the atomic type with the qualifiers `const` and
`volatile` of a composite whose typedefs have the names `base`
(`Names.compAtomic`). -/
def atomicTypedefName (base : String) (const volatile : Bool) : String :=
  base ++ (if const then "_c" else "") ++ (if volatile then "_v" else "")

def baseName (c : Ctx) : CType → String
  | .void => "void"
  | .int (.bits sg w) => bitsTypeName c.n.bitsTag sg w
  | .int k => intKindName k
  | .enum id => "enum " ++ c.n.enumTag[id]!
  | .float .float => "float"
  | .float .double => "double"
  | .float .longDouble => "long double"
  | .complex .float => "float _Complex"
  | .complex .double => "double _Complex"
  | .complex .longDouble => "long double _Complex"
  | .composite id =>
    if id == 0 then c.n.vaTag
    else match c.n.compTypedef[id]? with
      | some t => if t.isEmpty then compKeyword c id ++ " " ++ c.n.compTag[id]! else t
      | none => compKeyword c id ++ " " ++ c.n.compTag[id]!
  | .nullptr => "__typeof__(nullptr)"
  | _ => "void"

/-- Whether `f` is the function type without a prototype that C23 has,
`int ()`: that of an implicit declaration (with `-fpermissive`), and of
what `__typeof__` makes of one. -/
def isNoproto (f : FunType) : Bool :=
  !f.prototyped && f.params.isEmpty && !f.variadic && f.ret.ty matches .int .int

/-- The placeholder by which the function type without a prototype is
printed in C23 (`Ctx.noproto`), between two `U+0001` characters as the
placeholders of `typeToken` are: `replaceTokens` replaces it by
`Names.noprotoTag`, and `emitC` defines that typedef when the output
has the placeholder. -/
def noprotoClass : String := "noproto"

def noprotoToken : String := "\x01" ++ noprotoClass ++ "\x01"

/-- A declaration of `inner` with type `q` (an abstract declarator when
`inner` is empty). Typedef names are never used: types are printed
expanded. -/
partial def tyDecl (c : Ctx) (q : QualType) (inner : String) : String :=
  go q inner false
where
  go (q : QualType) (inner : String) (ptr : Bool) : String :=
    let qs := " ".intercalate (qualWords q.quals)
    let ma := q.quals.mayAlias
    match (c.typeofs.find? (·.1.same q.ty)).map (·.2) with
    | some n =>
      let b := (if qs.isEmpty then "" else qs ++ " ") ++ n
      withSpecs b inner ma
    | none =>
    match q.ty with
    | .pointer p =>
      let qs := " ".intercalate (ptrQualWords q.quals)
      let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
      go p (star ++ inner) true
    | .array e n =>
      let i := if ptr then "(" ++ inner ++ ")" else inner
      let len := match n with
        | .fixed k => toString k
        | .incomplete => ""
        | .variable b => c.locals.getD b (mangle b)
        | .unspecified => "*"
      go (e.addQuals q.quals) (i ++ "[" ++ len ++ "]") false
    -- A qualified function type, which no declarator spells: its
    -- qualifiers applied to `__typeof__` of the unqualified type (#384).
    | .function f =>
      if c.noproto && isNoproto f then
        let b := (if qs.isEmpty then "" else qs ++ " ") ++ noprotoToken
        if inner.isEmpty then b else b ++ " " ++ inner
      else if !qs.isEmpty then
        let b := qs ++ " __typeof__(" ++ go q.unqual "" false ++ ")"
        if inner.isEmpty then b else b ++ " " ++ inner
      else
      let i := if ptr then "(" ++ inner ++ ")" else inner
      let ps :=
        if !f.prototyped then ""
        else if f.params.isEmpty && !f.variadic then "void"
        else ", ".intercalate (f.params.map (go · "" false) ++ (if f.variadic then ["..."] else []))
      go f.ret (i ++ "(" ++ ps ++ ")") false
    -- `_Atomic(T)`: the specifier form, which also covers atomic pointers.
    | .atomic b _ al =>
      -- One formed while the composite was incomplete: its typedef, which
      -- has its `const` and `volatile` qualifiers (as GCC lays out such a
      -- type per qualifier set, qualifying the typedef would form another).
      let early := match b with
        | .composite id =>
          let n := (c.n.compAtomic[id]?).getD ""
          if !n.isEmpty && (c.p.composites[id]?).any (fun (x : Composite) => x.align == al) then
            some (atomicTypedefName n q.quals.const q.quals.volatile)
          else none
        | _ => none
      let b := match early with
        | some n =>
          let rs := " ".intercalate (qualWords { q.quals with const := false, volatile := false })
          (if rs.isEmpty then "" else rs ++ " ") ++ n
        | none => (if qs.isEmpty then "" else qs ++ " ") ++ "_Atomic(" ++ go (.ofType b) "" false ++ ")"
      withSpecs b inner ma
    | t =>
      let b := (if qs.isEmpty then "" else qs ++ " ") ++ baseName c t
      withSpecs b inner ma

def typeName (c : Ctx) (q : QualType) : String := tyDecl c q ""

/-- The `TypeNames.Info` of `t` met with the qualifiers `qs`, through the
memo `EState.tmemo`. -/
def typeInfo (t : CType) (qs : Quals) : M TypeNames.Info := do
  let S ← modifyGet fun s => (s.tmemo, { s with tmemo := default })
  let (S, i) := TypeNames.query S t qs
  modify fun s => { s with tmemo := S }
  return i.1

/-- Whether `a` met with `qa` prints as `b` met with `qb`, through the memo
`EState.pmemo`. -/
def samePrint (a : CType) (qa : Quals) (b : CType) (qb : Quals) : M Bool := do
  let S ← modifyGet fun s => (s.pmemo, { s with pmemo := default })
  let (S, r) := TypeNames.samePrint S a qa b qb
  modify fun s => { s with pmemo := S }
  return r.1

/-- The class of a type printed by name, with the hash `hex`: the first of
those with that hash whose representative prints as it, or a new one. -/
def classOf (hex : String) (t : CType) (qs : Quals) : M String := do
  let n ← modifyGet fun s => (s.tcount.getD hex 0, s)
  for j in [0:n] do
    let id := s!"{hex}.{j}"
    if let some (t', qs') ← modifyGet (fun s => (s.treps[id]?, s)) then
      if ← samePrint t' qs' t qs then return id
  let id := s!"{hex}.{n}"
  let (cnt, reps) ← modifyGet fun s => ((s.tcount, s.treps), { s with tcount := {}, treps := {} })
  modify fun s => { s with tcount := cnt.insert hex (n + 1), treps := reps.insert id (t, qs) }
  return id

/-- The placeholder of a type printed by name (`tyDeclM`): its class
between two `U+0001` characters. A `U+0001` in the text of a pragma, the
only text the output prints as it is, is printed doubled (`pragmaLine`):
`nameTypes` replaces each placeholder by the name of its class's typedef,
and each doubled `U+0001` by one. -/
def typeToken (cls : String) : String := "\x01" ++ cls ++ "\x01"

/-- `tyDecl`, with a type whose tree has more nodes than
`TypeNames.limit` and that is named (`TypeNames.Info.named`) printed by name (`docs/AST.md`, *Generated type names*),
and recorded with its class (`classOf`, `EState.treps`) for `nameTypes`, which
defines and numbers the names: a placeholder here (`typeToken`). A type of
at most `TypeNames.limit` nodes as a tree is printed by `tyDecl` itself, so
its text is what it was before names were generated. With `root`, `q`
itself is printed from its structure (the typedef of its class). -/
partial def tyDeclM (q : QualType) (inner : String) (root : Bool := false) : M String := do
  let c ← read
  if !root && TypeNames.fuelC q.ty (TypeNames.limit + 1) != 0 then return tyDecl c q inner
  go c q inner false root
where
  go (c : Ctx) (q : QualType) (inner : String) (ptr : Bool) (root : Bool) : M String := do
    match (c.typeofs.find? (·.1.same q.ty)).map (·.2) with
    | some _ => return tyDecl.go c q inner ptr
    | none =>
    if !root then
      let i ← typeInfo q.ty q.quals.printed
      if i.tree ≤ TypeNames.limit then return tyDecl.go c q inner ptr
      if i.named false then
        let b := typeToken (← classOf i.classHex q.ty q.quals.printed)
        return if inner.isEmpty then b else b ++ " " ++ inner
    let qs := " ".intercalate (qualWords q.quals)
    match q.ty with
    | .pointer p =>
      let qs := " ".intercalate (ptrQualWords q.quals)
      let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
      go c p (star ++ inner) true false
    | .array e n =>
      let i := if ptr then "(" ++ inner ++ ")" else inner
      let len := match n with
        | .fixed k => toString k
        | .incomplete => ""
        | .variable b => c.locals.getD b (mangle b)
        | .unspecified => "*"
      go c (e.addQuals q.quals) (i ++ "[" ++ len ++ "]") false false
    | .function f =>
      if c.noproto && isNoproto f then
        let b := (if qs.isEmpty then "" else qs ++ " ") ++ noprotoToken
        return if inner.isEmpty then b else b ++ " " ++ inner
      if !qs.isEmpty then
        let b := qs ++ " __typeof__(" ++ (← go c q.unqual "" false false) ++ ")"
        return if inner.isEmpty then b else b ++ " " ++ inner
      let i := if ptr then "(" ++ inner ++ ")" else inner
      let ps ←
        if !f.prototyped then pure ""
        else if f.params.isEmpty && !f.variadic then pure "void"
        else do
          let ps ← f.params.mapM (go c · "" false false)
          pure (", ".intercalate (ps ++ (if f.variadic then ["..."] else [])))
      go c f.ret (i ++ "(" ++ ps ++ ")") false false
    | .atomic b _ _ =>
      -- (The base of an atomic type has no components: only a pointer's
      -- may be large, and it is printed as `tyDecl` prints it, inside
      -- `_Atomic(...)`.)
      match b with
      | .pointer _ =>
        let t ← go c (.ofType b) "" false false
        let b := (if qs.isEmpty then "" else qs ++ " ") ++ "_Atomic(" ++ t ++ ")"
        return withSpecs b inner q.quals.mayAlias
      | _ => return tyDecl.go c q inner ptr
    | _ => return tyDecl.go c q inner ptr

def typeNameM (q : QualType) : M String := tyDeclM q ""

/-- The declarator of a definition's parameter named `name`: one with an
outermost bound (`Param.outerBound`) whose size is printed as `len` (the
constant, or the bound's size expression) is printed as the array
declarator it was adjusted from, with the pointer's qualifiers and
`static` in the brackets, `T name[const static n]`, which elaborates to it
again. -/
def paramDecl (c : Ctx) (p : Param) (t : QualType) (name : String) (len : Option String) : String :=
  let st := if p.outerBound.any (·.static) then ["static"] else []
  let arr (e : QualType) (ws : List String) (n : String) : String :=
    tyDecl c e (name ++ "[" ++ String.join ((ws ++ st).map (· ++ " ")) ++ n ++ "]")
  match len, t.ty with
  | some n, .pointer e => arr e (qualWords t.quals) n
  | some n, .atomic (.pointer e) _ _ => arr e ("_Atomic" :: qualWords t.quals) n
  | _, _ => tyDecl c t name

/-- `paramDecl`, with `tyDeclM`. -/
def paramDeclM (p : Param) (t : QualType) (name : String) (len : Option String) : M String :=
  let st := if p.outerBound.any (·.static) then ["static"] else []
  let arr (e : QualType) (ws : List String) (n : String) : M String :=
    tyDeclM e (name ++ "[" ++ String.join ((ws ++ st).map (· ++ " ")) ++ n ++ "]")
  match len, t.ty with
  | some n, .pointer e => arr e (qualWords t.quals) n
  | some n, .atomic (.pointer e) _ _ => arr e ("_Atomic" :: qualWords t.quals) n
  | _, _ => tyDeclM t name

/-- The constant outermost length of a parameter (`Param.outerBound`), as
`paramDecl` prints it. -/
def fixedOuter (p : Param) : Option String :=
  match p.outerBound with
  | some { len := .fixed n, .. } => some (toString n)
  | _ => none

/-- A type without the alignments of aligned typedefs (`Quals.align`) in
it that change its layout: those of array elements. The output does not
spell them (it has no typedef names); the objects, members and composites
record their alignments, which the output gives with `aligned`. -/
partial def stripAlign : CType → CType
  | .array e n => .array (.mk (stripAlign e.ty) e.quals.cvr e.written) n
  | t => t

/-- The layout of `t` as the output spells it (`stripAlign`). -/
def layoutOf (c : Ctx) (t : CType) : Option ScalarLayout := Elab.typeLayout c.st (stripAlign t)

/-- Whether an argument `y`, for a parameter of the transparent union type
`u`, makes GCC choose (`Elab.transparentChoice`, without a diagnostic) a
member that receives the value of `y` converted to `xTy` (the type of the
operand of the program's `toTransparentUnion` conversion): a pointer
member, for a pointer `xTy`, or a member of a type compatible with `xTy`.
`null`: `y` is a null pointer constant. -/
def transparentStripsTo (c : Ctx) (u xTy : CType) (y : Expr) (null : Bool) : Bool :=
  match u with
  | .composite id =>
    match c.st.composites[id]? with
    | some comp =>
      match Elab.transparentChoice c.st comp (Elab.transparentArgType c.st (.ofAst y)) null with
      | some (_, mt, false) => (mt.isPointer && xTy.isPointer) || Elab.compatibleType c.st mt xTy
      | _ => false
    | none => false
  | _ => false

/-- The alignment a declaration of type `t` has without attributes. -/
partial def naturalAlign (c : Ctx) (t : CType) : Nat :=
  match layoutOf c t with
  | some l => l.align
  | none => match t with
    | .array e _ => naturalAlign c e.ty
    | _ => 1

/-- The alignment the elaborator gives an object of static storage of type
`t` declared without an alignment: its type's, or for an array of at
least the target's size, at least the target's minimum for arrays
(`Target.arrayObjectAlign`). An object of another alignment is printed
with `aligned`, so that elaborating the output gives it back. -/
def staticAlign (c : Ctx) (t : CType) : Nat :=
  let nat := naturalAlign c t
  let (minSize, arrAlign) := c.t.arrayObjectAlign
  match t, layoutOf c t with
  | .array .., some l => if l.size ≥ minSize then max nat arrAlign else nat
  | _, _ => nat

/-- A string as the contents of a string literal (in an attribute or an
`__asm__` label). A control character is a three-digit octal escape, so
that a digit after it is not read as part of it. -/
def strEscape (s : String) : String :=
  String.join (s.toList.map fun ch =>
    if ch == '"' then "\\\"" else if ch == '\\' then "\\\\"
    else if ch.toNat < 0x20 || ch.toNat == 0x7f then
      let u := ch.toNat
      "\\" ++ String.ofList ((Nat.toDigits 8 (u / 64 % 8)) ++ Nat.toDigits 8 (u / 8 % 8) ++ Nat.toDigits 8 (u % 8))
    else ch.toString)

/-- Whether a type is `void *` (with any qualifiers on `void`). -/
def isVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) => true
  | _ => false

/-- Identifiers of strict C that are keywords of the GNU dialects the
output is for. The output defines each one it uses as a macro for
`__lcf_kw_<name>` (`outputPrelude`), so a declaration with such a name gets
an `__asm__` label that keeps its symbol. -/
def outputKeywords : List String := ["asm", "typeof"]

/-- An `asm` operand name as printed: one of `outputKeywords` is spelled as
the macro would rename it, in the operand list and in the template's
references alike (the macro does not reach into the template). -/
def asmOperandName (n : String) : String :=
  if outputKeywords.contains n then "__lcf_kw_" ++ n else n

/-- Bytes in a string literal: as `strEscape`, and each byte that is not
ASCII as an octal escape (an `asm` template that is not UTF-8). -/
def bytesEscape (bs : Array UInt8) : String :=
  String.join (bs.toList.map fun b =>
    if b.toNat ≥ 0x80 then
      let u := b.toNat
      "\\" ++ String.ofList ((Nat.toDigits 8 (u / 64 % 8)) ++ Nat.toDigits 8 (u / 8 % 8) ++ Nat.toDigits 8 (u % 8))
    else strEscape (Char.ofNat b.toNat).toString)

/-- An `asm` template as the text of a string literal: its bytes when they
are not UTF-8, its text otherwise; in an extended `asm`, with the operand
names of its references as printed (`asmOperandName`). -/
def templateEscape (template : String) (bytes : Option (Array UInt8)) (extended : Bool) : String :=
  match bytes with
  | some bs => bytesEscape (if extended then asmRenameRefsBytes asmOperandName bs else bs)
  | none => strEscape (if extended then asmRenameRefs asmOperandName template else template)

def attrList (as : List String) : String :=
  if as.isEmpty then "" else " __attribute__((" ++ ", ".intercalate as ++ "))"

/-! ## Constants -/

/-- A nonnegative constant `a < 2^128` of a 128-bit kind `ty`, which C has
no literal for: a cast of an `unsigned long long` constant, or of the high
half shifted left by 64 and combined with the low half. -/
def lit128 (ty : String) (a : Nat) : String :=
  let hi := a / 2 ^ 64
  let lo := a % 2 ^ 64
  if hi == 0 then s!"(({ty}){lo}ULL)"
  else s!"(({ty})((((unsigned __int128){hi}ULL) << 64) | ((unsigned __int128){lo}ULL)))"

/-- An integer constant of a kind of rank at least that of `int`. A negative
value is a negation, and the most negative value `(-M) - 1`. A 128-bit
constant outside the range of `long long` is built by `lit128`. -/
def intLit (t : Target) (k : IntKind) (v : Int) : String × Bool :=
  let sfx := intSuffix k
  if (k == .int128 || k == .uint128) && (v ≥ 2 ^ 63 || v ≤ -(2 ^ 63)) then
    let ty := Elab.intKindSpelling k
    if v ≥ 0 then (lit128 ty v.toNat, true)
    else
      let a := (-v).toNat
      if a ≤ t.intMax k then (s!"(-{lit128 ty a})", true)
      else (s!"((-{lit128 ty (a - 1)}) - 1)", true)
  else if v ≥ 0 then (s!"{v}{sfx}", false)
  else
    let a := (-v).toNat
    if a ≤ t.intMax k then (s!"(-{a}{sfx})", true)
    else (s!"((-{a - 1}{sfx}) - 1{sfx})", true)

def intConstStr (c : Ctx) (ty : CType) (v : Int) : String × Bool :=
  match ty with
  | .int k =>
    -- A 128-bit constant in the range of `long long` is a cast of one, as
    -- the elaboration of the output prints it (there are no 128-bit
    -- integer constants).
    if (k == .int128 || k == .uint128) && v < 2 ^ 63 && v > -(2 ^ 63) then
      (s!"(({intKindName k}){(intLit c.t (if c.t.intMin .int ≤ v && v ≤ c.t.intMax .int then .int else .llong) v).1})", true)
    -- A constant of GCC's type of a width (`IntKind.bits`) is a cast of one
    -- of its carrier type.
    else if k.isBits then
      let lk : IntKind :=
        if c.t.intMin .int ≤ v && v ≤ c.t.intMax .int then .int
        else if c.t.intMin .long ≤ v && v ≤ c.t.intMax .long then .long
        else if 0 ≤ v && v ≤ c.t.intMax .ulong then .ulong
        else if v < 0 then .int128 else .uint128
      (s!"(({baseName c ty}){(intLit c.t lk v).1})", true)
    else if k.rank ≥ IntKind.int.rank then intLit c.t k v
    else (s!"(({intKindName k}){(intLit c.t .int v).1})", true)
  | .enum id =>
    let k := (c.p.enums[id]?.map (·.compatible)).getD .int
    (s!"(({baseName c ty}){(intLit c.t k v).1})", true)
  | .nullptr => ("nullptr", false)
  | _ => intLit c.t .int v

def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- `n` as exactly `w` hexadecimal digits, trailing zeros removed. -/
def hexFraction (n w : Nat) : String := Id.run do
  let mut ds : List Char := []
  let mut x := n
  for _ in [0:w] do
    ds := hexDigit (x % 16) :: ds
    x := x / 16
  let rev := (ds.reverse.dropWhile (· == '0')).reverse
  return String.ofList rev

/-- A floating constant as an exact hexadecimal floating constant of type
`ty`: `float` (suffix `F`), `double`, or `long double` (suffix `L`) in the
target's format: binary64, binary128, or x87 extended, whose explicit
integer bit is the leading digit. -/
def floatStr (v : FloatBits) (ty : FloatKind := v.kind) : String × Bool :=
  let bits := v.toNat
  -- Fraction bits, exponent bits, bias, and whether the integer bit is
  -- explicit (the x87 format's bit 63).
  let (mb, eb, bias, explicit) : Nat × Nat × Nat × Bool := match v with
    | .binary32 _ => (23, 8, 127, false)
    | .binary64 _ => (52, 11, 1023, false)
    | .binary128 _ => (112, 15, 16383, false)
    | .x87Extended _ => (63, 15, 16383, true)
  let ib := if explicit then 1 else 0
  let sfx := if v.format == .binary32 then "F" else if ty == .longDouble then "L" else ""
  let sign := bits / 2 ^ (mb + ib + eb) % 2 == 1
  let e := bits / 2 ^ (mb + ib) % 2 ^ eb
  let m := bits % 2 ^ mb
  let lead := if explicit then bits / 2 ^ mb % 2 else (if e == 0 then 0 else 1)
  let digits := (mb + 3) / 4
  let frac := hexFraction (m * 2 ^ (4 * digits - mb)) digits
  let frac := if frac.isEmpty then "" else "." ++ frac
  let (body, wrapped) :=
    if e == 2 ^ eb - 1 then
      -- A quiet NaN with an empty payload is `__builtin_nan("")`, whose
      -- sign is kept (`0.0 / 0.0` computed at run time would be the
      -- target's default NaN, negative on x86-64).
      -- (The call is not parenthesised: `top` would strip its first and
      -- last characters.)
      -- An infinity is the builtin, not a division (which would be an
      -- operation in the scope of `#pragma STDC FENV_ACCESS ON`).
      if m == 0 then
        (if v.format == .binary32 then "__builtin_inff()"
         else if ty == .longDouble then "__builtin_infl()" else "__builtin_inf()", false)
      else if m == 2 ^ (mb - 1) then
        (if v.format == .binary32 then "__builtin_nanf(\"\")"
         else if ty == .longDouble then "__builtin_nanl(\"\")" else "__builtin_nan(\"\")", false)
      else (s!"(0x0p+0{sfx} / 0x0p+0{sfx})", true)
    else if e == 0 then
      (if m == 0 && lead == 0 then s!"0x0p+0{sfx}" else s!"0x{lead}{frac}p-{bias - 1}{sfx}", false)
    else
      let ex : Int := (e : Int) - bias
      (s!"0x{lead}{frac}p{if ex ≥ 0 then "+" else "-"}{ex.natAbs}{sfx}", false)
  if sign then (s!"(-{body})", true) else (body, wrapped)

def octal3 (u : Nat) : String :=
  "\\" ++ String.ofList [hexDigit (u / 64 % 8), hexDigit (u / 8 % 8), hexDigit (u % 8)]

/-- A narrow string literal holding `units`. -/
def narrowLit (units : Array Nat) : String :=
  "\"" ++ String.join (units.toList.map fun u =>
    if 0x20 ≤ u && u < 0x7f && u != 34 && u != 92 && u != 63 then (Char.ofNat u).toString
    else octal3 u) ++ "\""

/-- A string literal of the program as a literal (without its terminating
null, which the literal adds), when C has one for its element type. -/
def stringLiteral (t : Target) (d : Dialect) (sd : StringData) : Option String :=
  let us := if sd.units.back? == some 0 then sd.units.pop else sd.units
  let wide (pre : String) : String :=
    pre ++ "\"" ++ String.join (us.toList.map fun u => "\\x" ++ String.ofList (Nat.toDigits 16 u)) ++ "\""
  if sd.elem == .char then some (narrowLit us)
  else if sd.elem == .uchar && d.std == .c23 then some ("u8" ++ narrowLit us)
  else if sd.elem == t.wcharT then some (wide "L")
  else if sd.elem == t.char16T then some (wide "u")
  else if sd.elem == t.char32T then some (wide "U")
  else none

/-- The code units a character array of length `n` is initialised with,
without the trailing zeros (which the literal or the zero fill supply). -/
def trimUnits (units : Array Nat) (n : Nat) : Array Nat :=
  let us := units.extract 0 n
  Id.run do
    let mut k := us.size
    while k > 0 && us[k - 1]! == 0 do k := k - 1
    return us.extract 0 k

/-! ## Expression helpers -/

def mkE (node : ExprNode) (ty : QualType) (cat : ValueCat := .rvalue) : Expr :=
  .mk node ty cat default

def ptrTo (q : QualType) : QualType := .ofType (.pointer q)

def voidPtr : QualType := ptrTo (.ofType .void)
def constVoidPtr : QualType := ptrTo (.mk .void { const := true } none)

/-- Qualify a type; qualifiers on an array apply to its elements. -/
partial def qualify (t : QualType) (q : Quals) : QualType :=
  if q.isNone then t
  else match t.ty with
    | .array e n => .mk (.array (qualify e q) n) {} none
    | _ => t.addQuals q

def memberOf (c : Ctx) (cid : CompositeId) (i : Nat) : Option Member :=
  c.p.composites[cid]? >>= (·.members[i]?)

/-- The lvalue at `path` from `root`. -/
def pathExpr (c : Ctx) (root : Expr) (path : Array SubobjectStep) : Expr := Id.run do
  let mut e := root
  for st in path do
    match st with
    | .member cid i =>
      let some m := memberOf c cid i | continue
      let ty := qualify (m.type.withQuals {}) (e.ty.quals.union m.type.quals)
      let node := if m.bitField.isSome then ExprNode.bitField e cid i else .member e cid i
      e := mkE node ty .lvalue
    | .element i =>
      let .array el _ := e.ty.ty | continue
      let sz := ((layoutOf c el.ty).map (·.size)).getD 0
      let ptr := mkE (.conv .arrayDecay e false false []) (ptrTo el)
      let sum := mkE (.ptrAdd ptr (mkE (.intConst i) (.ofType (.int .int))) sz false) (ptrTo el)
      e := mkE (.deref sum false) el .lvalue
  return e

def isBitFieldE (e : Expr) : Bool :=
  match e.node with
  | .bitField .. => true
  | _ => false

/-- The zero value of a scalar type, on the target `tg`. -/
def zeroOf (tg : Target) (t : QualType) : Expr :=
  let u := t.unqual
  match t.ty with
  | .float fk => mkE (.floatConst (.zero (tg.floatFormat fk))) u
  | .pointer _ => mkE (.conv .nullToPointer (mkE (.intConst 0) (.ofType (.int .int))) false false []) u
  | _ => mkE (.intConst 0) u

def unconst (x : Expr) : Expr :=
  let w := x.ty.withQuals { x.ty.quals with const := false }
  mkE (.deref (mkE (.conv .pointerToPointer (mkE (.addrOf x) (ptrTo x.ty)) false false []) (ptrTo w)) false) w .lvalue

/-- An assignment to `tgt`; a `const` target is written through a pointer
to its type without `const` (for a bit-field, through a pointer to the
object that contains it). -/
def assignTo (tgt v : Expr) : Expr :=
  let lhs :=
    if !tgt.ty.quals.const then tgt
    else match tgt.node with
      | .bitField x c i =>
        if x.ty.quals.const then
          let x' := unconst x
          mkE (.bitField x' c i) (tgt.ty.withQuals { tgt.ty.quals with const := false }) .lvalue
        else tgt
      | _ => unconst tgt
  mkE (.assign lhs v) tgt.ty.unqual

/-- `__builtin_memcpy(&tgt, src, n)`. -/
def memcpyTo (tgt src : Expr) (n : Nat) : Expr :=
  let dst := mkE (.conv .pointerToPointer (mkE (.addrOf tgt) (ptrTo tgt.ty)) false false []) voidPtr
  let src := mkE (.conv .pointerToPointer src false false []) constVoidPtr
  mkE (.builtin .memcpy #[dst, src, mkE (.intConst n) (.ofType (.int .ulong))] "__builtin_memcpy" false) voidPtr

def isAggregate (t : CType) : Bool :=
  match t with
  | .array .. | .composite _ => true
  | _ => false

def arithOpStr : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%" | .shl => "<<"
  | .shr => ">>" | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"

def cmpOpStr : CmpOp → String
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="

/-- Whether a type mentions `_Atomic`, a C11 keyword that `c99` accepts
only after `__extension__` (as GCC's `-pedantic` does). -/
partial def mentionsAtomicTree : CType → Bool
  | .atomic .. => true
  | .pointer q => mentionsAtomicTree q.ty
  | .array e _ => mentionsAtomicTree e.ty
  | .function f => mentionsAtomicTree f.ret.ty || f.params.any (mentionsAtomicTree ·.ty)
  | _ => false

/-- The `TypeNames.Info` of a type, through a memo of its own: in time
linear in the type's size in memory. -/
def bigInfo (t : CType) : TypeNames.Info := (TypeNames.query (m := .c) default t {}).2.1

/-- `mentionsAtomicTree`, for a type of more than `TypeNames.limit` nodes
as a tree through `bigInfo` (a chain of typedefs of function types is
exponentially larger as a tree). -/
def mentionsAtomic (t : CType) : Bool :=
  if TypeNames.big t then (bigInfo t).atomic else mentionsAtomicTree t

/-- Whether a declaration of type `t` needs `__extension__` in `c99` (and
not in `gnu99` or C11 and later): its type mentions `_Atomic`. -/
partial def needsC11Extension (c : Ctx) (t : CType) : Bool :=
  !c.dialect.hasC11 && !c.dialect.gnu && mentionsAtomic t

/-- Whether an object type uses a GNU extension that a strict dialect
accepts only after `__extension__`: an array of zero elements, or an array
of structures with a flexible array member. -/
partial def needsExtension (c : Ctx) : CType → Bool
  | .array e n =>
    n == .fixed 0 ||
    (match e.ty with
     | .composite id => (c.p.composites[id]?.map (·.hasFlexibleArray)).getD false
     | _ => false) ||
    needsExtension c e.ty || needsC11Extension c (.array e n)
  | t => needsC11Extension c t

/-- Whether a type name of `t` uses a GNU extension that a strict dialect
accepts only after `__extension__`, at any depth (through pointers and
function return types too: `sizeof (int (*)[0])`). -/
partial def typeNameNeedsExtension (c : Ctx) : CType → Bool
  | t@(.array e _) => needsExtension c t || typeNameNeedsExtension c e.ty
  | .pointer q => typeNameNeedsExtension c q.ty
  | .function f => typeNameNeedsExtension c f.ret.ty || needsC11Extension c (.function f)
  | t => needsExtension c t

/-- `__extension__ ` for a C11 construct that `c99` accepts only after it
(a `_Static_assert`, an anonymous member, `_Thread_local`). -/
def c11Ext (c : Ctx) : String :=
  if !c.dialect.hasC11 && !c.dialect.gnu then "__extension__ " else ""

/-- Whether a node needs `__extension__` in a strict dialect
(`needsExtension`): an array of zero elements or of structures with a
flexible array member, or an atomic type in `c99`. -/
def nodeNeedsExtension (c : Ctx) : CType → Bool
  | .array e n =>
    n == .fixed 0 ||
    (match e.ty with
     | .composite id => (c.p.composites[id]?.map (·.hasFlexibleArray)).getD false
     | _ => false)
  | .atomic .. => !c.dialect.hasC11
  | _ => false

/-- `needsExtension` at any depth of the tree of `t`: through pointers,
arrays, function types (their parameters too) and atomic types, all of
which a declaration spells (`int (*f)(int (*)[0])`). For a type of at most
`TypeNames.limit` nodes; `spellsExtension` decides the larger ones. -/
partial def needsExtensionDeep (c : Ctx) (t : CType) : Bool :=
  nodeNeedsExtension c t || (TypeNames.kids t {}).any fun (x, _) => needsExtensionDeep c x

/-- Whether what is printed for `t` met with `qs` needs `__extension__` in a
strict dialect (`nodeNeedsExtension`): its structure, through pointers,
arrays and function types, down to the classes it names (`tyDeclM`), whose
typedefs are decided for themselves (`typedefExt`). With `root`, `t` is
the class being defined, printed from its structure. -/
def spellsExtension (t : CType) (qs : Quals) (root : Bool) : M Bool := do
  let c ← read
  let mut stack : List (CType × Quals × Bool) := [(t, qs, root)]
  while true do
    match stack with
    | [] => break
    | (x, xq, r) :: more =>
      stack := more
      if TypeNames.fuelC x (TypeNames.limit + 1) != 0 then
        if needsExtensionDeep c x then return true
        continue
      if !r && (← typeInfo x xq).named false then continue
      if nodeNeedsExtension c x then return true
      stack := (TypeNames.kids x xq).map (fun (y, yq) => (y, yq, false)) ++ stack
  return false

/-- `__extension__ ` for a declaration of an object of type `t` that needs
it outside the GNU dialects. -/
def extFor (c : Ctx) (t : CType) : String :=
  if !c.dialect.gnu && (needsExtension c t ||
      (TypeNames.fuelC t (TypeNames.limit + 1) != 0 && needsExtensionDeep c t)) then "__extension__ "
  else ""

/-- `extFor`, for any type (`spellsExtension`). -/
def extForM (t : QualType) : M String := do
  let c ← read
  if c.dialect.gnu then return ""
  return if needsExtension c t.ty || (← spellsExtension t.ty t.quals.printed false) then "__extension__ " else ""

/-- `__extension__ ` before an expression that spells the type `t` (a cast,
a compound literal, `__builtin_va_arg`), when `t` mentions `_Atomic` in
`c99`. -/
def castExt (c : Ctx) (t : CType) : String :=
  if needsC11Extension c t then "__extension__ " else ""

/-- The `aligned` attribute of a local's declaration: its alignment, when
it has an explicit one (`LocalVar.explicitAlign`) or its alignment is more
than its type's. With an explicit one, the attribute is always of the
alignment itself, not of the alignment requested: GCC applies the
attribute of a definition as written, even below the type's alignment
(`int x __attribute__((aligned(2)))` is aligned to 2), while the object
may have its alignment from other declarations or its type. -/
def localAlignAttr (c : Ctx) (v : LocalVar) : String :=
  if v.explicitAlign.isSome || v.align > naturalAlign c v.type.ty then attrList [s!"aligned({v.align})"]
  else ""

/-- The declaration of a local, without its `;` or initialiser: an explicit
register variable is declared `register`, with its register as its `asm`
label. -/
def localDeclHead (c : Ctx) (v : LocalVar) : String :=
  let n := c.locals.getD v.name (mangle v.name)
  let al := localAlignAttr c v
  match v.asmRegister with
  | some r => extFor c v.type.ty ++ "register " ++ tyDecl c v.type n ++ s!" __asm__(\"{r}\")" ++ al
  | none => extFor c v.type.ty ++ tyDecl c v.type n ++ al

def localDecl (c : Ctx) (v : LocalVar) : String :=
  localDeclHead c v ++ ";"

/-- `localDeclHead`, with `tyDeclM`. -/
def localDeclHeadM (v : LocalVar) : M String := do
  let c ← read
  let n := c.locals.getD v.name (mangle v.name)
  let al := localAlignAttr c v
  match v.asmRegister with
  | some r => return (← extForM v.type) ++ "register " ++ (← tyDeclM v.type n) ++ s!" __asm__(\"{r}\")" ++ al
  | none => return (← extForM v.type) ++ (← tyDeclM v.type n) ++ al

def localDeclM (v : LocalVar) : M String := do
  return (← localDeclHeadM v) ++ ";"

/-! ## Static initialisers -/

def _root_.LeanCFrontend.Ast.StaticInit.isZero : StaticInit → Bool
  | .zero => true
  | _ => false

/-- The static initialiser of a named constant (C23 6.6p7) that `x`
designates: a const object with a static initialiser, or a member of one. -/
partial def namedInit (p : Program) (x : Expr) : Option StaticInit :=
  match x.node with
  | .var (.global s none) =>
    match p.globals.find? (·.symbol == s) with
    | some g => if g.type.quals.const then g.init.map (·.typed) else none
    | none => none
  | .member y _ i =>
    match namedInit p y with
    | some (.struct ms) => ms[i]?
    | some (.union j v) => if i == j then some v else none
    | some .zero => some .zero
    | _ => none
  | _ => none

/-- A static scalar initialiser with every named constant it reads (a
`constexpr` object, which C has no way to print as such) replaced by its
value, so that the printed initialiser is a constant expression. `fuel`
bounds the substitutions. -/
partial def foldNamed (p : Program) (fuel : Nat) (e : Expr) : Expr :=
  match fuel, e with
  | 0, e => e
  | n + 1, .mk node ty cat loc =>
    match node with
    | .conv .lvalue x _ _ _ =>
      match namedInit p x with
      | some (.scalar v) => foldNamed p n v
      | some .zero =>
        match ty.ty with
        | .pointer _ =>
          .mk (.conv .nullToPointer (.mk (.intConst 0) (.ofType (.int .int)) .rvalue loc) false false []) ty .rvalue loc
        | _ => .mk (.intConst 0) ty .rvalue loc
      | _ => e
    | .conv k x c fa rp => .mk (.conv k (foldNamed p n x) c fa rp) ty cat loc
    | .cond a b d => .mk (.cond (foldNamed p n a) (foldNamed p n b) (foldNamed p n d)) ty cat loc
    | .ptrAdd q k sz sub => .mk (.ptrAdd (foldNamed p n q) (foldNamed p n k) sz sub) ty cat loc
    | .ptrDiff a b sz => .mk (.ptrDiff (foldNamed p n a) (foldNamed p n b) sz) ty cat loc
    | .arith op k a b fa => .mk (.arith op k (foldNamed p n a) (foldNamed p n b) fa) ty cat loc
    | .cmp op k a b fa => .mk (.cmp op k (foldNamed p n a) (foldNamed p n b) fa) ty cat loc
    | .unary op k a => .mk (.unary op k (foldNamed p n a)) ty cat loc
    | .logNot a => .mk (.logNot (foldNamed p n a)) ty cat loc
    | .logAnd a b => .mk (.logAnd (foldNamed p n a) (foldNamed p n b)) ty cat loc
    | .logOr a b => .mk (.logOr (foldNamed p n a) (foldNamed p n b)) ty cat loc
    | .comma a b => .mk (.comma (foldNamed p n a) (foldNamed p n b)) ty cat loc
    | _ => e

/-! ## Expressions, statements and initialisation steps -/

/-- `head` followed by the lines `ls` (whose first line is not indented). -/
def attach (head : String) (ls : Array String) : Array String :=
  if h : 0 < ls.size then #[head ++ ls[0]] ++ ls.extract 1 ls.size else #[head]

def wrap (s : String) : M (String × Bool) := pure ("(" ++ s ++ ")", true)

/-- The GCC pragmas the output prints for `FENV_ACCESS` (`functionDef`,
`emitC`): `GCC push_options`, `GCC optimize ("O0", "rounding-math")`, `GCC
pop_options` and `GCC diagnostic ignored "-Wunknown-pragmas"`. -/
def fenvGccPragmas : Array String :=
  #["GCC push_options", "GCC optimize (\"O0\", \"rounding-math\")", "GCC pop_options",
    "GCC diagnostic ignored \"-Wunknown-pragmas\""]

/-- Whether a file-scope pragma is one the output prints from the flags,
not where it was read: `FENV_ACCESS` (`Pragma.EmitKind.fromFlags`), and,
in a program with flags (`fenv`), the GCC pragmas the output prints for
them (`fenvGccPragmas`, compared by their words), which the output, read
back, has there; so the output is a fixed point. -/
def pragmaFromFlags (fenv : Bool) (p : Pragma) : Bool :=
  Pragma.emitKind p.text == .fromFlags ||
    fenv && fenvGccPragmas.any (Pragma.words · == Pragma.words p.text)

/-- Whether a program has operations or parameters with the `fenvAccess`
flag, so that its output prints `FENV_ACCESS` pragmas (`functionDef`). -/
def fenvProgram (p : Program) : Bool :=
  p.functions.any fun f =>
    (f.body.map fun b => Elab.Fenv.anyFlagged #[b.body] || b.params.any (·.fenvAccess)).getD false

/-- The file-scope `#pragma STDC FENV_ROUND` changes between the default
(dynamic) mode and `FE_TONEAREST`, by their places in the order of the
translation unit (`SectionIndex.key` of `ord`), in increasing order:
whether each starts the scope of `FE_TONEAREST` (`roundNearestAt`).
Computed once for the program. -/
def roundTransitions (ord : SectionIndex) (pragmas : Array Pragma) : Array (UnitPlace × Bool) :=
  (pragmas.filterMap fun p => match Pragma.words p.text with
    | ["STDC", "FENV_ROUND", "FE_TONEAREST"] => some (ord.key p.loc, true)
    | ["STDC", "FENV_ROUND", "FE_DYNAMIC"] => some (ord.key p.loc, false)
    | _ => none).qsort (·.1 < ·.1)

/-- Whether a position (its place, `SectionIndex.key`) is in the scope of a file-scope
`#pragma STDC FENV_ROUND FE_TONEAREST`, not ended by a later `FENV_ROUND
FE_DYNAMIC`: the last of the transitions (`roundTransitions`) before it,
found by bisection. -/
def roundNearestAt (ts : Array (UnitPlace × Bool)) (off : UnitPlace) : Bool := Id.run do
  -- The number of transitions before `off`: `lo`, with `ts[i].1 < off`
  -- for `i < lo` and not for `i ≥ hi`.
  let mut lo := 0
  let mut hi := ts.size
  for _ in [0:ts.size.log2 + 2] do
    if lo < hi then
      let mid := (lo + hi) / 2
      let before : Bool := match ts[mid]? with
        | some (o, _) => decide (o < off)
        | none => false
      if before then lo := mid + 1 else hi := mid
  return if lo == 0 then false else (ts[lo - 1]?.map (·.2)).getD false

/-- The number of statements at the start of a block that are `STDC`
pragmas: the block prints them first (`blockLinesIn`), before its
declarations, and after the `FENV_ACCESS ON` of its state or before its
`FENV_ACCESS OFF` (`blockLines`), so that a `FENV_ROUND FE_DYNAMIC` there,
which ends the scope of a `FENV_ROUND FE_TONEAREST`, comes before
`FENV_ACCESS ON` (which may not be in that scope), and `FENV_ACCESS OFF`
before a `FENV_ROUND FE_TONEAREST` (which may not be in the scope of
`ON`), and all before any declaration. -/
def leadingStdc (body : Array Stmt) : Nat :=
  (body.toList.takeWhile fun
    | .pragma p => (Pragma.words p.text).head? == some "STDC"
    | _ => false).length

/-- The number of lines the leading `STDC` pragmas of a block print
(`leadingStdc`): `FENV_ACCESS` is printed from the flags. -/
def leadingStdcLines (body : Array Stmt) : Nat :=
  ((body.extract 0 (leadingStdc body)).filter fun
    | .pragma p => Pragma.emitKind p.text != .fromFlags
    | _ => false).size

/-- `#pragma STDC FENV_ACCESS` at the start of a block, as `_Pragma`. -/
def fenvPragma (on : Bool) : String :=
  "_Pragma(\"STDC FENV_ACCESS " ++ (if on then "ON" else "OFF") ++ "\")"

/-- The element kind of a character array, by size. -/
def charArrayInfo (c : Ctx) (t : QualType) : Option (QualType × Nat × Nat) :=
  match t.ty with
  | .array e (.fixed n) => (layoutOf c e.ty).map fun l => (e, n, l.size)
  | _ => none

/-- A label cannot label a declaration before C23: a null statement goes
between them. -/
def declGuard (c : Ctx) : Stmt → String
  | .init n _ => if c.declAtInit.contains n then "; " else ""
  | _ => ""

/-! ### Traversal

`foldE`, `foldI` and `foldS` are in `Ast/Expr.lean`. -/

/-! ### Initialisers of objects with `const` subobjects -/

/-- Whether a type is `const` or has a `const` subobject, or is atomic or
has an atomic subobject: an object of such a type is declared with its
initialiser, because assigning its subobjects would not initialise them
(an atomic structure's members cannot be accessed, and assigning an atomic
object is an atomic store). -/
partial def hasConst (c : Ctx) (t : QualType) : Bool :=
  t.quals.const || t.ty.isAtomic ||
  match t.ty with
  | .array e _ => hasConst c e
  | .composite id =>
    id != 0 && ((c.p.composites[id]?.map fun comp => comp.members.any (hasConst c ·.type)).getD false)
  | _ => false

/-- `{}`, or `{0}` in a dialect without empty initialiser braces. -/
def emptyInit (c : Ctx) : String :=
  if c.dialect.gnu || c.dialect.std == .c23 then "{}" else "{0}"

/-- The designator of the subobject at `path`; the members of an anonymous
member are designated directly (C11 6.7.2.1p13). -/
def designatorOf (c : Ctx) (path : Array SubobjectStep) : String :=
  String.join (path.toList.map fun st => match st with
    | .member cid i => match (memberOf c cid i).bind (·.name) with
      | some n => "." ++ n
      | none => ""
    | .element i => s!"[{i}]")

/-- An element of an initialiser printed from initialisation steps, with
its designator (empty for the whole object). -/
inductive InitItem where
  | value (desig : String) (v : Expr)
  | zero (desig : String) (aggregate : Bool)
  | str (desig : String) (t : QualType) (units : Array Nat)

def InitItem.desig : InitItem → String
  | .value d _ | .zero d _ | .str d _ _ => d

def pathsOverlap (a b : Array SubobjectStep) : Bool :=
  let n := min a.size b.size
  a.extract 0 n == b.extract 0 n

/-- The initialiser that performs `steps` on an object of type `t`: one
item for the whole object, or the designated elements of a braced list
(empty for an all-zero object). `none` when designators cannot express the
steps. A `zero` step is left implicit unless an earlier element overlaps
it. `braced`: the initialiser of a compound literal, which must be a braced
list. -/
def initPlan (c : Ctx) (t : QualType) (steps : Array InitStep) (braced : Bool) :
    Option (Array InitItem) := Id.run do
  let root := mkE (.var (.local "")) t .lvalue
  match steps with
  | #[.store #[] v] => return if braced && isAggregate t.ty then none else some #[.value "" v]
  | #[.string #[] us n] => return some #[.str "" t (us.extract 0 n)]
  | #[.zero #[]] => return some #[]
  | _ => pure ()
  let mut items : Array InitItem := #[]
  let mut prev : Array (Array SubobjectStep) := #[]
  for st in steps do
    match st with
    | .store path v =>
      let d := designatorOf c path
      if d.isEmpty then return none
      items := items.push (.value d v); prev := prev.push path
    | .zero path =>
      if prev.any (pathsOverlap path) then
        let d := designatorOf c path
        if d.isEmpty then return none
        items := items.push (.zero d (isAggregate (pathExpr c root path).ty.ty))
        prev := prev.push path
    | .string path us n =>
      let d := designatorOf c path
      if d.isEmpty then return none
      items := items.push (.str d (pathExpr c root path).ty (us.extract 0 n))
      prev := prev.push path
  return some items

/-- The object a `vmDecl` statement declares, through labels. -/
def vmDeclOf : Stmt → Option String
  | .vmDecl n => some n
  | .label _ s | .case _ _ s | .default s => vmDeclOf s
  | _ => none

/-- The hidden bound a statement sets, through labels. -/
def setsBound : Stmt → Option String
  | .vlaBound b _ => some b
  | .label _ s | .case _ _ s | .default s => setsBound s
  | _ => none

/-- The objects of a function body that are declared at their `init`
statement (`Ctx.declAtInit`): with an initialiser, when they have a `const`
part; without one (no steps), unless a `vmDecl` declares them. Reaching
the declaration of one without an initialiser again makes its value
indeterminate (C11 6.7.9p10), as it does in the AST. -/
def declaredAtInit (c : Ctx) (vars : Std.HashMap String LocalVar) (body : Stmt) :
    Std.HashSet String :=
  let vm := foldS (fun acc _ => acc) (fun acc s => match s with
      | .vmDecl n => acc.insert n
      | _ => acc) ({} : Std.HashSet String) body
  foldS (fun acc e => match e.node with
      | .compoundLit n steps =>
        if hasConst c e.ty && (initPlan c e.ty steps true).isSome then acc.insert n else acc
      | _ => acc)
    (fun acc s => match s with
      | .init n steps =>
        match vars[n]? with
        | some v =>
          if steps.isEmpty then (if vm.contains n then acc else acc.insert n)
          else if hasConst c v.type && (initPlan c v.type steps false).isSome then acc.insert n else acc
        | none => acc
      | _ => acc) {} body

def localDeclWith (c : Ctx) (v : LocalVar) (init : String) : String :=
  localDeclHead c v ++ " = " ++ init ++ ";"

def localDeclWithM (v : LocalVar) (init : String) : M String := do
  return (← localDeclHeadM v) ++ " = " ++ init ++ ";"

/-! ### Atomic operations -/

/-- The predefined macro of a memory order. -/
def orderMacro : MemOrder → String
  | .relaxed => "__ATOMIC_RELAXED" | .consume => "__ATOMIC_CONSUME" | .acquire => "__ATOMIC_ACQUIRE"
  | .release => "__ATOMIC_RELEASE" | .acqRel => "__ATOMIC_ACQ_REL" | .seqCst => "__ATOMIC_SEQ_CST"

/-- Whether the `_n` builtins take an object of this (non-atomic) type: an
integer or a pointer. The others are printed with the generic builtins,
through buffers. -/
def nForm (t : CType) : Bool := t.isInteger || t.isPointer

/-- `__sync_val_compare_and_swap(p, o, n)` as the elaborator gives it, the
comma `a, b` of the write-back compare-exchange of `*p` with a compound
literal holding `o` and the literal's value: the literal's name, `*p`, `o`
and `n`. The output prints the builtin, and does not declare the literal,
which elaborating the output adds again. -/
def syncValCas? (a b : Expr) : Option (String × Expr × Expr × Expr) :=
  match a.node, b.node with
  | .atomicCompareExchange obj (.mk (.compoundLit n #[.store #[] v]) _ _ _) d false .seqCst .seqCst false true,
    .conv .lvalue (.mk (.var (.local m)) _ _ _) _ _ _ => if n == m then some (n, obj, v, d) else none
  | _, _ => none

/-- Whether the value operand of a `buffer` form names a buffer whose
address the generic builtin can take (printed so, the bytes copied). -/
def isBufferOperand (v : Expr) : Bool :=
  match v.node with
  | .conv .lvalue l _ _ _ => !l.ty.quals.volatile
  | _ => false

/-- The value operand of a `_n` builtin as written: without the
conversion to the object's type `t` that the elaborator adds (as by a
cast), which elaborating the printed builtin adds again. -/
def valOperand (v : Expr) (t : CType) : Expr :=
  match v.node with
  -- (Not a cast as written, `fromCast`, which the output must keep.)
  | .conv _ x false _ _ => if v.ty.ty.same t then x else v
  | _ => v

/-- The operand of a read-modify-write builtin on an object of type `t` as
written: without the conversion to the compute type (the unsigned type of
the promoted type, or the address type `size_t` for a pointer, to which an
integer operand converts directly) and the one to `t`, which elaborating
the printed builtin adds again. -/
def rmwOperand (v : Expr) (t : CType) : Expr :=
  let v := match v.node with
    | .conv _ x false _ _ =>
      if (x.ty.ty.same t || (t.isPointer && x.ty.ty.isInteger)) && !v.ty.ty.same t then x else v
    | _ => v
  valOperand v t

/-- The suffix of the fetch builtin of a read-modify-write, if it has one. -/
def rmwBuiltinOp : AtomicRMWOp → Option String
  | .arith .add .. | .ptrAdd 1 false _ => some "add"
  | .arith .sub .. | .ptrAdd 1 true _ => some "sub"
  | .arith .bitAnd .. => some "and"
  | .arith .bitOr .. => some "or"
  | .arith .bitXor .. => some "xor"
  | .nand .. => some "nand"
  | _ => none

/-- The precedence class of a binary operator node (left-associative in C):
a left operand of the same class needs no parentheses, so that a long
chain such as `a + b + c` is printed flat rather than nested. -/
def binClass : ExprNode → Option Nat
  | .arith op _ _ _ _ => some (match op with
    | .mul | .div | .rem => 1 | .add | .sub => 2 | .shl | .shr => 3
    | .bitAnd => 6 | .bitXor => 7 | .bitOr => 8)
  | .ptrAdd .. | .ptrDiff .. | .vmPtrAdd .. | .vmPtrDiff .. => some 2
  | .cmp op _ _ _ _ => some (match op with
    | .eq | .ne => 5
    | _ => 4)
  | .logAnd .. => some 9
  | .logOr .. => some 10
  | .comma .. => some 11
  -- Printed as its size expression.
  | .vlaSizeof _ (.mk n _ _ _) => binClass n
  -- An infinity or a NaN printed as a division (`floatStr`), which
  -- elaborates to that division.
  | .floatConst b =>
    let (str, w) := floatStr b
    if w && !str.startsWith "(-" then some 1 else none
  | _ => none

/-- The function type a declaration is printed with: for a K&R or `()`
definition, the prototype of its incoming parameter types, unless the
function has a prototype (`Elab.knrKeepsPrototype`), which is kept. -/
def printedFunType (f : FunctionDecl) : FunType :=
  match f.body with
  | some b =>
    if Elab.knrKeepsPrototype f.type b then f.type
    else if b.knr || !f.type.prototyped then
      let kf := Elab.knrForm b
      .mk f.type.ret (b.params.toList.map (Elab.knrPrototypeParam kf)) false true
    else f.type
  | none => f.type

/-- The function a reference names: through another name of the symbol,
that name's entity (which `emitC` lists among the functions). -/
def refFunction (c : Ctx) (sym : String) (name : Option String) : Option FunctionDecl :=
  match name with
  | some n => c.p.functions.find? (·.name == c.n.builtinRenamed.getD n n)
  | none => c.p.functions.find? (·.symbol == sym)

/-- Whether a type has, through pointers, arrays and function types, an
atomic type whose base is variably modified (`int (*_Atomic *)[*]`). -/
partial def hasAtomicVMTree : CType → Bool
  | .atomic b _ _ => b.isVM || hasAtomicVMTree b
  | .pointer q => hasAtomicVMTree q.ty
  | .array e _ => hasAtomicVMTree e.ty
  | .function f => hasAtomicVMTree f.ret.ty || f.params.any (hasAtomicVMTree ·.ty)
  | _ => false

/-- The prototype the output declares a function with, when it is not the
type the designator `x` of the function has where it is (a K&R or `()`
definition, `printedFunType`; or a reference that sees an earlier `void
f();` before the composite of a later `void f(void) {}`, C11 6.2.7p4,
#438). A pointer to it is printed with a cast to the reference's type, and
a conversion of it to the pointer to the printed type without one, as
elaborating the output and printing it again does. Not when the
reference's type has an atomic type whose base is variably modified
(`_Atomic(int (*)[*])`), which GCC does not take in a cast (it warns `[*]`
not in a declaration), unless that is the function's own type. -/
def retypedFn (c : Ctx) (x : Expr) : Option FunType := do
  let .var (.global sym n) := x.node | none
  let fd ← refFunction c sym n
  let pt := printedFunType fd
  let .function rt := x.ty.ty | if pt.same fd.type then none else some pt
  if pt.same rt then none
  else if !rt.same fd.type && hasAtomicVMTree (.function rt) then none
  else some pt

/-- The function designator `x` decays to or whose address `x` is, if its
type is retyped (`retypedFn`). -/
def retypedFnPtr (c : Ctx) (x : Expr) : Option FunType :=
  match x.node with
  | .conv .functionDecay f _ _ _ | .addrOf f => retypedFn c f
  | _ => none

/-- The type of the function that the callee `fn` of a call designates or
points to in the output, when that is a declaration's type, which may not
be the type `fn` has in the program (#398): the function's declared type
(`printedFunType`) for its decay or address (also through `*`, and
`qualFnDecay`'s conversion), and the pointee of the declared type of an
object with linkage. -/
partial def printedCalleeFun? (c : Ctx) (fn : Expr) : Option FunType :=
  match fn.node with
  | .conv .functionDecay g _ _ _ | .addrOf g => designated g
  | .conv .lvalue (.mk (.var (.global sym n)) _ _ _) _ _ _ =>
    let g? : Option GlobalVar := match n with
      | some nm => c.p.sharedGlobals.find? (·.name == c.n.builtinRenamed.getD nm nm)
      | none => c.p.globals.find? (·.symbol == sym)
    match (g?.map (·.type.ty) : Option CType) with
    | some (.pointer (.mk (.function pt) _ _)) => some pt
    | _ => none
  | .conv .pointerToPointer d false _ _ => printedCalleeFun? c d
  | _ => none
where
  designated (g : Expr) : Option FunType :=
    match g.node with
    | .var (.global sym n) => (refFunction c sym n).map printedFunType
    | .deref x _ => printedCalleeFun? c x
    | _ => none

/-- The callee printed for a call (of type `ft`) whose callee `fn` the
output declares with another type than `ft` (`printedCalleeFun?`,
`TypeNames.calleeCast`: a call `f(1, 2)` or `f(1.0)` without a prototype
that the arguments do not fit, after `int f();`, where the prototype is
that of a declaration no longer in scope, `extern int f(char *);` in
another block, or of a later one; or a call of another type than the
declared one; #398): `fn` converted to the pointer to `ft`, which
elaborates to a call of the same type, with the same arguments, `((int
(*)())f)(1, 2)`. In C23, where `()` is a prototype, a call without one is
made through the prototype of its (promoted) arguments' types, which
passes the same values. When the designator is retyped (`retypedFn`), its
decay or address is printed as that cast already. -/
def castCallee? (c : Ctx) (fn : Expr) (args : Array Expr) (ft : FunType) : Option Expr := do
  let pt ← printedCalleeFun? c fn
  let argTys := args.map (·.ty.ty)
  let c23 := c.dialect.std == .c23
  let target : FunType :=
    if c23 && !ft.prototyped then .mk ft.ret (argTys.toList.map .ofType) false true else ft
  if c23 && !ft.prototyped then
    if target.params.any (TypeNames.varBound ·.ty) || (CType.function target).same (.function pt) then none
  else if !TypeNames.calleeCast ft pt argTys then none
  if (retypedFnPtr c fn).isSome && !c23 then return fn
  return .mk (.conv .pointerToPointer fn true false []) (.ofType (.pointer (.ofType (.function target)))) .rvalue fn.loc

/-- The arguments of a call without a prototype, as printed: when the
callee is a function (or a pointer to one, `printedCalleeFun?`) the output declares with a prototype (a K&R or `()`
definition, or a later prototype), an argument whose type is not the
parameter's is converted to it explicitly (C11 6.5.2.2p6 allows, say, a
`signed char *` argument for a `const unsigned char *` parameter, which a
prototype does not). Elaborating the output gives these conversions. -/
def callArgs (c : Ctx) (fn : Expr) (args : Array Expr) (ft : FunType) : Array Expr := Id.run do
  if ft.prototyped then return args
  let some pt := printedCalleeFun? c fn | return args
  if !pt.prototyped || pt.variadic || pt.params.length != args.size then return args
  -- (Not when the call is made through a cast: `castCallee?`.)
  if (castCallee? c fn args ft).isSome then return args
  -- (To the value type of an atomic parameter: a cast to an atomic type is
  -- one to its non-atomic type, and the call converts it on.)
  return (args.zip pt.params.toArray).map fun (a, q) =>
    let q := q.valueType
    if a.ty.ty.same q.ty then a else .mk (.conv .cast a true false []) q .rvalue a.loc

def visibilityName : Visibility → String
  | .default => "default" | .hidden => "hidden" | .protectedVis => "protected"
  | .internalVis => "internal"

def tlsName : TlsModel → String
  | .globalDynamic => "global-dynamic" | .localDynamic => "local-dynamic"
  | .initialExec => "initial-exec" | .localExec => "local-exec"

/-- Whether `e` names a symbol that the program declares weak. -/
def namesWeak (p : Program) (e : Expr) : Bool :=
  foldE (fun b x => b || match x.node with
    | .var (.global s _) =>
      p.globals.any (fun g => g.symbol == s && g.attrs.weak) ||
        p.functions.any fun f => f.symbol == s && f.attrs.weak
    | _ => false) (fun b _ => b) false e

def symAttrs (a : SymbolAttrs) : List String :=
  (match a.sectionName with
   | some s => [s!"section(\"{strEscape s}\")"]
   | none => []) ++
  (if a.weak then ["weak"] else []) ++
  (match a.visibility with
   | some v => [s!"visibility(\"{visibilityName v}\")"]
   | none => []) ++
  (if a.used then ["used"] else [])

def aliasAttr (a : SymbolAttrs) : List String :=
  match a.aliasOf with
  | some s => [s!"alias(\"{strEscape s}\")"]
  | none => []

def asmLabel (name symbol : String) : String :=
  if name == symbol && !outputKeywords.contains name then "" else s!" __asm__(\"{strEscape symbol}\")"

/-- The symbols a defined object's initial contents refer to. -/
def initSymbols (g : GlobalVar) : Std.HashSet String :=
  match g.init with
  | none => {}
  | some gi => gi.flat.foldl (fun acc d => match d with
      | .addr s _ => acc.insert s
      | _ => acc) {}

/-- Whether the lifted static `g` is declared in its block, at its
`vmStatic` statement: its type has `[*]` bounds, which only that block's
declaration can give it (`docs/AST.md`, *`--emit=c`*). -/
def blockStatic (g : GlobalVar) : Bool :=
  g.linkage == .none && Elab.hasUnspecifiedBound g.type.ty

/-- The objects declared in a block: the block statics (`blockStatic`) and
the lifted objects whose initialisers refer to one of them. -/
def blockObjects (gs : Array GlobalVar) : Std.HashSet String := Id.run do
  let mut inBlock : Std.HashSet String :=
    gs.foldl (fun acc d => if blockStatic d then acc.insert d.symbol else acc) {}
  let mut grow := true
  while grow do
    grow := false
    for d in gs do
      if d.linkage == .none && !inBlock.contains d.symbol &&
          (initSymbols d).toList.any inBlock.contains then
        inBlock := inBlock.insert d.symbol; grow := true
  return inBlock

/-- The object, function or string literal an expression node itself (not
its operands) refers to, by symbol: the step of `exprGlobals`, which
`foldE` and `foldS` apply to every node. -/
def nodeGlobals (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
  match e.node with
  | .var (.global s _) | .stringLit s => acc.insert s
  | _ => acc

/-- The objects, functions and string literals an expression refers to,
by symbol. -/
def exprGlobals (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
  foldE nodeGlobals (fun acc _ => acc) acc e

/-- The objects and functions an object's initialiser refers to. -/
def initGlobals (g : GlobalVar) : Std.HashSet String :=
  let rec go (acc : Std.HashSet String) : StaticInit → Std.HashSet String
    | .scalar e => exprGlobals acc e
    | .array es | .struct es => es.attach.foldl (fun a ⟨x, _⟩ => go a x) acc
    | .union _ v => go acc v
    | _ => acc
  match g.init with
  | some gi => go (initSymbols g) gi.typed
  | none => {}


/-- The dimensions of a type whose canonical size expression is `e`
(`docs/AST.md`, *Variably modified types*): each the bound it reads or a
constant length, outermost first, and the constant size of the innermost
element. -/
partial def sizeDims? (e : Expr) : Option (List (Sum String Nat) × Nat) :=
  match e.node with
  | .intConst c => if c ≥ 0 then some ([], c.toNat) else none
  | .vlaSizeof _ s => sizeDims? s
  | .arith .mul (.unsigned _) len el _ =>
    let d : Option (Sum String Nat) := match len.node with
      | .conv .lvalue (.mk (.var (.local b)) _ _ _) _ _ _ => some (.inl b)
      | .intConst k => if k ≥ 0 then some (.inr k.toNat) else none
      | _ => none
    match d, sizeDims? el with
    | some d, some (ds, c) => if ds.isEmpty && d matches .inr _ then none else some (d :: ds, c)
    | _, _ => none
  | _ => none

/-- The size expression of the bound `bn` in `e` (its `vlaBoundExpr`). -/
def boundSize? (e : Expr) (bn : String) : Option Expr :=
  foldE (fun acc y => match acc, y.node with
      | none, .vlaBoundExpr b sz _ => if b == bn then some sz else none
      | _, _ => acc) (fun acc _ => acc) none e

/-- The bounds a chain of `vlaBoundExpr`s starting at `e` sets. -/
partial def chainBounds (e : Expr) : List String :=
  match e.node with
  | .vlaBoundExpr bn _ r => bn :: chainBounds r
  | _ => []

/-- The rest of a chain of `vlaBoundExpr`s starting at `e`. -/
partial def chainRest (e : Expr) : Expr :=
  match e.node with
  | .vlaBoundExpr _ _ r => chainRest r
  | _ => e

/-- The dimensions `sizeDims?` gives for the canonical size expression of
the variable length array type `t`: each bound or constant length of `t`
and its elements while they are variable length arrays. -/
partial def vlaDims (t : CType) : List (Sum String Nat) :=
  match t with
  | .array e n =>
    if !t.isVLA then [] else
    let d : Sum String Nat := match n with
      | .variable b => .inl b
      | .fixed k => .inr k
      | _ => .inr 0
    d :: vlaDims e.ty
  | _ => []

/-- Whether `((void) x), b` is the elaborator's `sizeof x` for an operand
`x` of variable length array type: `x` is the decayed operand, and `b` the
canonical size of its type, reading its bounds (which a program cannot
name). A comma the program wrote, such as `((void) n++, 3)`, is not. -/
def sizeofComma (x b : Expr) : Bool :=
  match x.node with
  | .conv .arrayDecay y _ _ _ =>
    y.ty.ty.isVLA && match sizeDims? b with
      | some (ds, _) => ds == vlaDims y.ty.ty
      | none => false
  | _ => false

/-- The first clause of a `for` statement that its header can hold
(`forHead?`): an expression, or the declaration of one object, with its
initialiser (planned, or a single store) if any. -/
inductive ForHead where
  | expr (e : Expr)
  | decl (v : LocalVar) (init : Option (Array InitItem ⊕ Expr))

/-- A block that is a `for` statement with a first clause (`ForInit`) that
the loop's header can hold, and the clause: an expression, or the
declaration of one object of a type that is not variably modified, with
its initialiser when it is a single store (or the initialiser `declAtInit`
gives). The block's other objects must be compound literals printed in
place. Pure, so that whether a block is printed as its `for` statement can
be asked before printing it. -/
def forHead? (c : Ctx) (locals : Array String) (body : Array Stmt) : Option ForHead := do
  let some (.for _ _ _ init) := body.back? | none
  let pre := body.pop
  let inPlace (n : String) : Bool := c.declAtInit.contains n || (c.localVars[n]?).isNone
  match init with
  | .none => none
  | .expr =>
    let #[.expr e] := pre | none
    if !locals.all inPlace then none
    return .expr e
  | .decl objs =>
    let #[x] := objs | none
    let some v := c.localVars[x]? | none
    if v.type.ty.isVM || v.asmRegister.isSome || !(extFor c v.type.ty).isEmpty then none
    if !locals.contains x || !(locals.all fun n => n == x || inPlace n) then none
    match pre with
    | #[] => return .decl v none
    | #[.init y steps] =>
      if y != x then none
      if steps.isEmpty then return .decl v none
      if c.declAtInit.contains x then
        let items ← initPlan c v.type steps false
        return .decl v (some (.inl items))
      match steps with
      | #[.store path val] => if path.isEmpty then return .decl v (some (.inr val)) else none
      | _ => none
    | _ => none

/-- A block that is a `for` statement with a first clause (`ForInit`)
that the loop's header cannot hold (`forHead?`): printed in braces, the
clause's statements then the loop. A loop pragma before such a block is
printed inside it, before the loop (`movePragmas`). -/
def loopBlock (c : Ctx) (locals : Array String) (body : Array Stmt) : Bool :=
  (body.back? matches some (.for _ _ _ (.expr)) | some (.for _ _ _ (.decl _))) &&
    (forHead? c locals body).isNone

/-- A body with its loop pragmas (`Pragma.EmitKind.loop`) before a
`loopBlock` moved into the block, before its loop: GCC needs the loop
directly after the pragma. -/
def movePragmas (c : Ctx) (body : Array Stmt) : Array Stmt := Id.run do
  let mut out : Array Stmt := #[]
  let mut i := 0
  while h : i < body.size do
    match body[i], body[i + 1]? with
    | .pragma p, some (.block ls inner) =>
      if Pragma.emitKind p.text == .loop && loopBlock c ls inner then
        out := out.push (.block ls (inner.pop.push (.pragma p) |>.push inner.back!))
        i := i + 2
      else
        out := out.push body[i]
        i := i + 1
    | s, _ =>
      out := out.push s
      i := i + 1
  return out

/-- Whether lines start with a loop, which a loop pragma before them
applies to. -/
def startsLoop (ls : Array String) : Bool :=
  match ls[0]? with
  | some l => l.startsWith "for (" || l.startsWith "while (" || l.startsWith "do "
  | none => false

/-- The operand of `_Pragma` that destringizes (C11 6.10.9) to `t`: only
`\` and `"` are escaped. -/
def pragmaString (t : String) : String :=
  "\"" ++ String.join (t.toList.map fun ch =>
    if ch == '\\' then "\\\\" else if ch == '"' then "\\\"" else ch.toString) ++ "\""

/-- The line of a pragma: a `#pragma` directive, or in a statement
expression, which is printed on one line, a `_Pragma` operator. A pragma
is printed as written when `Pragma.emitKind` says so, or when `live` (a
loop pragma before a loop); otherwise inert, after `Pragma.inertPrefix`. -/
def pragmaLine (oneLine : Bool) (live : Bool) (p : Pragma) : String :=
  let live := live || Pragma.emitKind p.text == .asWritten
  let t := if live then p.text else Pragma.inertPrefix ++ p.text
  -- (A `U+0001` doubled, as it is not a placeholder, `typeToken`.)
  let t := t.replace "\x01" "\x01\x01"
  if oneLine then "_Pragma(" ++ pragmaString t ++ ")" else "#pragma " ++ t

/-- The block static `x` that the reference `*(T *)&x` (as the elaborator
refers to a block-scope static of variably modified type) designates. -/
def staticView? (e : Expr) : Option String :=
  match e.node with
  | .deref (.mk (.conv .pointerToPointer (.mk (.addrOf (.mk (.var (.global x _)) _ _ _)) _ _ _) _ _ _) _ _ _) _ => some x
  | _ => none

mutual

/-- The left operand of the binary operator node `parent`, without its
parentheses when it is an operator of the same class. -/
partial def peLeft (parent : ExprNode) (a : Expr) : M String := do
  let (s, w) ← pe a
  if w && (binClass a.node).isSome && binClass a.node == binClass parent then
    -- (The parentheses are one byte each: a copy of the bytes between, not
    -- a list of characters, which made long chains quadratic in time.)
    return String.Pos.Raw.extract s ⟨1⟩ ⟨s.utf8ByteSize - 1⟩
  return s

/-- An expression, printed. In the scope of `#pragma STDC FENV_ACCESS
ON`, a constant may be printed as a read of an object (`fenvConst?`). -/
partial def pe (e : Expr) : M (String × Bool) := do
  let c ← read
  if !c.fenvFn then return ← peNode e
  if c.fenvOn || c.fenvParent != 0 then
    if let some r ← fenvConst? e then return (r, false)
  let fl := Elab.Fenv.flagged e.node
  if fl && !c.fenvSafe && !(e.node matches .compoundAssign .. | .incDec .. | .atomicRMW ..) then
    return ← (if c.inDecl then fenvDeclSink e else fenvSink e)
  let fp := if fl then (if e.node matches .conv .. then 2 else 1) else 0
  let safe := fenvChildSafe c.fenvSafe e.node
  if fp != c.fenvParent || safe != c.fenvSafe then
    withReader ({ · with fenvParent := fp, fenvSafe := safe }) (peNode e)
  else peNode e

/-- An operation with the `fenvAccess` flag whose value is discarded, or
used by an operation GCC may fold without it (`x * 0`, `x || 1`, the left
operand of a comma), printed as `({ volatile T n; n = x; n; })`
(`Elab.Fenv.sinkOf?`), which GCC evaluates. -/
partial def fenvSink (e : Expr) : M (String × Bool) := do
  let c ← read
  let name ← freshGlobal Elab.Fenv.sinkPrefix
  let ty := e.ty.unqual
  let vty := ty.withQuals { volatile := true }
  let v : LocalVar := { name, source := name, type := vty, align := naturalAlign c ty.ty, loc := e.loc }
  let lv : Expr := .mk (.var (.local name)) vty .lvalue e.loc
  let se : Expr := .mk (.stmtExpr #[name] #[.init name #[], .expr (.mk (.assign lv e) ty .rvalue e.loc)]
    (some (.mk (.conv .lvalue lv false false []) ty .rvalue e.loc))) ty .rvalue e.loc
  let locals := c.locals.insert name name
  let localVars := c.localVars.insert name v
  let declAtInit := c.declAtInit.insert name
  withReader (fun c => { c with locals, localVars, declAtInit, fenvSafe := true, fenvParent := 0 }) (pe se)

/-- An operation with the `fenvAccess` flag that `fenvSink` would store,
in a parameter declarator, where a statement expression cannot be: an
assignment to a file-scope `volatile` object of its type, `(__lcf_fenv_s =
x)` (`Elab.Fenv.declSinkOf?`), which GCC evaluates too. Each operation
has its own object, so that two of them in unsequenced operands do not
write one object unsequenced, and the object is made with (and declared
before) the definition that uses it; it is thread-local, so that calls in
several threads do not race on it. Nothing reads it. -/
partial def fenvDeclSink (e : Expr) : M (String × Bool) := do
  let c ← read
  let ty := e.ty.unqual
  let vty := ty.withQuals { volatile := true }
  let name ← freshGlobal Elab.Fenv.declSinkPrefix
  let g : GlobalVar :=
    { name, symbol := name, type := vty, linkage := .internal, status := .tentative,
      threadLocal := true, align := staticAlign c vty.ty, init := none, loc := default }
  modify fun s => { s with extras := s.extras.push g }
  let lv : Expr := .mk (.var (.global name none)) vty .lvalue e.loc
  withReader (fun c => { c with fenvSafe := true, fenvParent := 0 }) (pe (.mk (.assign lv e) ty .rvalue e.loc))

/-- `Ctx.fenvSafe` for the operands of a node, printed where it is
`safe`: those of an operation with the flag, an assignment, a call or a
builtin are used; a conversion (but to `void`), a negation, the arms of a
conditional and the right operand of a comma (`peNode`) are used as the
node is; the others may be folded away. -/
partial def fenvChildSafe (safe : Bool) (n : ExprNode) : Bool :=
  if Elab.Fenv.flagged n then true else
  match n with
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .call .. | .builtin ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .vaArg _ | .compoundLit .. | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW ..
  | .atomicCompareExchange .. => true
  | .conv .toVoid _ _ _ _ => false
  | .conv .. | .unary .. | .logNot _ | .cond .. | .comma .. | .vlaBoundExpr .. | .stmtExpr .. => safe
  | _ => false

/-- In the scope of `#pragma STDC FENV_ACCESS ON`, GCC (even with
`-frounding-math`, at `-O0`) folds some operations on constants rounding to
nearest, or without their exceptions: a conversion of a constant, an
operation whose result is exact (`1.0 - 1.0` is `+0.0` in every mode, but
`-0.0` rounding downwards). So a floating constant operand of an
operation with the flag, an integer constant that a conversion with the
flag may round (one of magnitude at least 2^24), and an infinity or NaN
anywhere in the scope (printed as a division, `floatStr`, which the scope
would evaluate at run time) are printed as reads of `static const
volatile` objects initialised with them, which GCC does not fold. Static
initialisers are evaluated at translation time, rounding to nearest
(C11 F.8.2), whatever the scope. -/
partial def fenvConst? (e : Expr) : M (Option String) := do
  let c ← read
  -- A NaN printed as a division (`floatStr`).
  let divided (b : FloatBits) := (floatStr b).2 && b.isNaN
  let wanted := match e.node with
    | .floatConst b => c.fenvParent != 0 || divided b
    | .complexConst re im => c.fenvParent != 0 || divided re || divided im
    | _ =>
      -- An integer that a conversion might round (of magnitude at least
      -- 2^24), and any other constant expression, as an operand.
      c.fenvParent != 0 && Elab.Fenv.pureConst e &&
        match (Elab.evalArithV c.st (.ofAst e)).run false with
        | .ok (.int v, _) => 2 ^ 24 ≤ v.natAbs
        | .ok _ => true
        | .error _ => false
  if !wanted then return none
  let ty := e.ty.unqual
  let cty := ty.withQuals { const := true, volatile := true }
  -- The object is initialised with the expression's value (as the
  -- output's elaboration folds it).
  let node := match e.node with
    | .floatConst _ | .complexConst .. | .intConst _ => e.node
    | _ => match (Elab.evalArithV c.st (.ofAst e)).run false with
      | .ok (.int v, _) => .intConst v
      | .ok (.flt b, _) => .floatConst b
      | .ok (.cpx re im, _) => .complexConst re im
      | .error _ => e.node
  let e : Expr := .mk node ty .rvalue e.loc
  let text ← withReader ({ · with fenvOn := false, fenvParent := 0, inStaticInit := true }) (initStr cty (.scalar e))
  let key := (← typeNameM cty) ++ "=" ++ text
  -- In the body of an inline definition, the objects are its own; in a
  -- parameter declarator (`Ctx.inDecl`), which cannot see them, at file
  -- scope.
  let inBody := (c.inlineOnly || c.literalStrings) && !c.inDecl
  let st ← get
  if let some n := (if inBody then st.fenvLocalConsts else st.fenvConsts)[key]? then return some n
  let name ← freshGlobal "__lcf_fenv"
  if inBody then
    modify fun s => { s with fenvLocalConsts := s.fenvLocalConsts.insert key name }
  else
    modify fun s => { s with fenvConsts := s.fenvConsts.insert key name }
  if inBody then
    let d ← tyDeclM cty name
    modify fun s => { s with localStatics := s.localStatics.push ("static " ++ d ++ " = " ++ text ++ ";") }
  else
    let g : GlobalVar :=
      { name, symbol := name, type := cty, linkage := .internal, status := .definition,
        threadLocal := false, align := staticAlign c cty.ty,
        init := some { typed := .scalar e, flat := #[] }, loc := default }
    modify fun s => { s with extras := s.extras.push g }
  return some name

partial def peNode (e : Expr) : M (String × Bool) := do
  let c ← read
  match e.node with
  | .var (.local n) => return (c.locals.getD n (mangle n), false)
  -- Through another name of the symbol: that name, which the output
  -- declares (`Program.sharedGlobals`, `Program.sharedFunctions`).
  | .var (.global _ (some n)) => return (c.n.builtinRenamed.getD n n, false)
  | .var (.global s none) => return (c.n.sym.getD s (mangle s), false)
  | .stringLit s =>
    if c.inlineOnly || c.literalStrings then
      if let some sd := c.p.strings.find? (·.symbol == s) then
        if let some lit := stringLiteral c.t c.dialect sd then return (lit, false)
    return (c.n.sym.getD s (mangle s), false)
  | .intConst v => return intConstStr c e.ty.ty v
  | .labelAddr _ l => return ("&&" ++ l, false)
  -- `sizeof` and `_Alignof` of a type the output spells, else the value
  -- (`Elab.typeQuerySpelled`); `void` and function operands are GNU.
  | .sizeofType t v _ | .alignofType t v _ =>
    let al := e.node matches .alignofType ..
    if Elab.typeQuerySpelled al t then
      let ext := if (t.ty matches .void | .function _) || (!c.dialect.gnu && typeNameNeedsExtension c t.ty) ||
          needsC11Extension c t.ty then "__extension__ " else ""
      wrap (ext ++ (if al then "__alignof__ (" else "sizeof (") ++ (← typeNameM t) ++ ")")
    else return intConstStr c e.ty.ty v
  -- The size expression: `sizeof (T)` would make the bounds of `T` again.
  | .vlaSizeof _ sz => pe sz
  | .floatConst b =>
    return floatStr b (match e.ty.ty with | .float k => k | _ => b.kind)
  -- `__builtin_complex` keeps the parts exactly, signed zeros, infinities
  -- and NaNs included, which `re + im * 1.0i` would not.
  | .complexConst re im =>
    return (s!"__builtin_complex({(floatStr re).1}, {(floatStr im).1})", false)
  | .complexPart im x => wrap ((if im then "__imag__ " else "__real__ ") ++ (← pe x).1)
  | .conv k x fromCast _ _ =>
    -- The decay or the address of a designator of a qualified function
    -- type (`*p`, with `p` a `const FT *`, or a function declared `const
    -- FT f;`, `FunctionDecl.typeQuals`) converted to the pointer to that
    -- type (`Elab.qualFnDecay`): what the decay or address of the
    -- designator printed gives, so printed as it, not as a cast, which
    -- elaborating the output would keep and print again with the
    -- conversion of its own (#384).
    if let (.pointerToPointer, .pointer pt) := (k, e.ty.ty) then
      let d? := match x.node with
        | .conv .functionDecay d _ _ _ | .addrOf d => some d
        | _ => none
      if let some d := d? then
        let dq := match d.node with
          | .var (.global sym n) => ((refFunction c sym n).map (fun (fd : FunctionDecl) => fd.typeQuals)).getD d.ty.quals
          | _ => d.ty.quals
        if !fromCast && (retypedFn c d).isNone && pt.ty.same d.ty.ty &&
            pt.quals.const == (d.ty.quals.const || dq.const) &&
            pt.quals.volatile == (d.ty.quals.volatile || dq.volatile) then
          return ← pe x
    match k with
    | .arrayDecay =>
      -- A `const` string (`__func__`) printed as a literal in an inline
      -- definition: the literal's array is not `const` in C.
      match x.node, x.ty.ty with
      | .stringLit sym, .array el _ =>
        let lit := (c.p.strings.find? (·.symbol == sym)).bind (stringLiteral c.t c.dialect)
        if (c.inlineOnly || c.literalStrings) && el.quals.const && lit.isSome then
          return ← wrap (castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← pe x).1)
        pe x
      | _, _ => pe x
    | .functionDecay =>
      if (retypedFn c x).isSome then return ← wrap (castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← pe x).1)
      pe x
    | .lvalue => pe x
    -- GCC chooses the member again from the argument's type. The operand
    -- has the type of the values of the member the program records, which
    -- GCC takes for that type, or another member whose conversion from it
    -- keeps the value (a pointer member, or a member of a compatible type:
    -- `union { int *p; void *v; }` takes a `void *` argument as `p`). The
    -- operand converts the argument as written when the elaborator chose
    -- the member from that (an assignment or pointer conversion, or a
    -- null pointer constant's): that is printed instead, so that the
    -- output elaborates to the same conversion, when GCC chooses, for it,
    -- a member that receives the operand's value
    -- (`transparentStripsTo`). A conversion the argument itself has (a
    -- builtin's lowering) is kept.
    | .toTransparentUnion =>
      match x.node with
      | .conv k y false _ _ =>
        if (k == .assign || k == .nullToPointer || k == .pointerToPointer) &&
            transparentStripsTo c e.ty.ty x.ty.ty y (k == .nullToPointer) then pe y else pe x
      | _ => pe x
    | .toVoid =>
      -- The generic `__atomic_load` and `__atomic_exchange` into a buffer
      -- (of a type the `_n` forms do not take, or a `buffer` form).
      match x.node with
      | .assign rd (.mk (.atomicLoad obj o bf) vt _ _) =>
        if (bf || !nForm vt.ty) && rd.ty.ty.same vt.ty && !rd.ty.quals.volatile then
          return ← atomicCall "__atomic_load" [← addrE obj, ← addrE rd, orderMacro o]
        wrap ("(void)" ++ (← pe x).1)
      | .assign rd (.mk (.atomicExchange obj (.mk (.conv .lvalue l _ _ _) _ _ _) o bf) vt _ _) =>
        if (bf || !nForm vt.ty) && rd.ty.ty.same vt.ty && !rd.ty.quals.volatile then
          return ← atomicCall "__atomic_exchange" [← addrE obj, ← addrE l, ← addrE rd, orderMacro o]
        wrap ("(void)" ++ (← pe x).1)
      | _ => wrap ("(void)" ++ (← pe x).1)
    | _ =>
      -- A conversion to a parameter type with `[*]` bounds (an argument
      -- conversion: the bounds of a variably modified parameter type are
      -- erased in the function type) cannot be written as a cast outside a
      -- prototype; C converts the argument implicitly.
      -- In a static initialiser, such a conversion is a cast to a variably
      -- modified type whose bounds are not evaluated: printed through
      -- `void *`, which converts to it implicitly.
      -- The promotion of a bit-field's value to GCC's type of its width
      -- (`IntKind.bits`) is implicit in the output, as in the source; and
      -- so is a default argument promotion from such a type.
      -- In a parameter declarator, a null pointer constant's implicit
      -- conversion to a variably modified type (`a != 0`) stays implicit:
      -- a cast would print the type's bounds as size expressions, which
      -- set bounds of their own; and so does a pointer's (the value of a
      -- compound literal's initialiser, `(int (*)[(n)]){ p }` for a `void
      -- *p`, #510).
      if (k == .intPromotion && e.ty.ty matches .int (.bits ..)) ||
          (k == .defaultArgPromotion && x.ty.ty matches .int (.bits ..)) ||
          (c.inDecl && (k == .nullToPointer || k == .pointerToPointer) && !fromCast && e.ty.ty.isVM) then
        pe x
      else if Elab.hasUnspecifiedBound e.ty.ty then
        if c.inStaticInit && x.ty.ty.isPointer && !Elab.hasUnspecifiedBound x.ty.ty && !isVoidPtr x.ty.ty then
          return ← wrap ("(void *)" ++ (← pe x).1)
        -- (from an integer, `(void *)16`.)
        if c.inStaticInit && k matches .intToPointer then
          return ← wrap ("(void *)" ++ (← pe x).1)
        pe x
      -- ... and its conversion to `void *` is that cast.
      else if c.inStaticInit && isVoidPtr e.ty.ty && Elab.hasUnspecifiedBound x.ty.ty then pe x
      -- Between types that differ only in the alignments of aligned
      -- typedefs, which the output does not spell.
      else if !e.ty.ty.same x.ty.ty && TypeNames.sameNoAlign e.ty.ty x.ty.ty then pe x
      else match retypedFnPtr c x with
        | some pt =>
          if e.ty.ty.same (.pointer (.ofType (.function pt))) then
            match x.node with
            | .conv _ f _ _ _ => pe f
            | .addrOf f => wrap ("&" ++ (← pe f).1)
            | _ => pe x
          else wrap (castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← pe x).1)
        | none => wrap (castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← pe x).1)
  | .unary op _ x => wrap ((if op == .neg then "-" else "~") ++ (← pe x).1)
  | .logNot x => wrap ("!" ++ (← pe x).1)
  | .arith op _ a b _ =>
    -- The size of an earlier parameter's dimension, in a declarator.
    match op, a.node with
    | .mul, .conv .lvalue (.mk (.var (.local pb)) _ _ _) _ _ _ =>
      match c.sizeOfBound[pb]? with
      | some d => wrap ("sizeof " ++ d)
      | none => wrap ((← peLeft e.node a) ++ " " ++ arithOpStr op ++ " " ++ (← pe b).1)
    | _, _ => wrap ((← peLeft e.node a) ++ " " ++ arithOpStr op ++ " " ++ (← pe b).1)
  | .cmp op _ a b _ =>
    wrap ((← peLeft e.node (implicitNull a b.ty.ty)) ++ " " ++ cmpOpStr op ++ " " ++ (← pe (implicitNull b a.ty.ty)).1)
  | .ptrAdd p i _ sub => wrap ((← peLeft e.node p) ++ (if sub then " - " else " + ") ++ (← pe i).1)
  | .ptrDiff a b _ => wrap ((← peLeft e.node a) ++ " - " ++ (← pe b).1)
  -- C scales by the variably modified pointee's size itself.
  | .vmPtrAdd p i _ sub => wrap ((← peLeft e.node p) ++ (if sub then " - " else " + ") ++ (← pe i).1)
  | .vmPtrDiff a b _ => wrap ((← peLeft e.node a) ++ " - " ++ (← pe b).1)
  | .logAnd a b => wrap ((← peLeft e.node a) ++ " && " ++ (← pe b).1)
  | .logOr a b => wrap ((← peLeft e.node a) ++ " || " ++ (← pe b).1)
  | .cond x a b =>
    -- (At most one arm bare: both null pointers, `c ? (T)0 : (T)0`, as
    -- a folded static conditional may have, #367, would be `int`.)
    let a' := if b.ty.ty.same e.ty.ty then implicitNull a b.ty.ty else a
    let b' := if a'.ty.ty.same e.ty.ty then implicitNull b a'.ty.ty else b
    -- The kept pointer condition of a static initialiser's conditional
    -- (#367) that names a weak symbol is printed as its truth, 1 or 0: the
    -- output declares the symbol weak before the initialiser (a function
    -- defined weak later, `void f(void); int *p = f ? &x : 0; __attribute__((weak))
    -- void f(void) {}`), where GCC would not take its address as constant.
    let x : Expr :=
      if c.inStaticInit && (x.ty.ty.isPointer || x.ty.ty matches .nullptr) && namesWeak c.p x then
        match Elab.ptrConst c.st (.ofAst x) with
        | some (.int v) => .mk (.intConst (if v == 0 then 0 else 1)) (.ofType (.int .int)) .rvalue x.loc
        | some _ => .mk (.intConst 1) (.ofType (.int .int)) .rvalue x.loc
        | none => x
      else x
    wrap ((← withReader (Ctx.fenv ({ · with fenvSafe := false })) (pe x)).1 ++ " ? " ++ (← pe a').1 ++ " : " ++ (← pe b').1)
  -- The bound of a type name, as the assignment to its `__vla_bound`
  -- object in a comma, `((__vla_bound_N = e), rest)`, which elaborates to
  -- it again; in a parameter declarator, the type name with the bounds'
  -- expressions (`declTypeName`).
  | .vlaBoundExpr bn x r =>
    if c.inDecl then
      if let some s ← declTypeName e none then return s
    -- The size is stored, so used; `rest` is used as the node is
    -- (`fenvChildSafe`), as the right operand of a comma.
    let sz ← withReader (Ctx.fenv ({ · with fenvSafe := true })) (pe x)
    let asg ← wrap (c.locals.getD bn (mangle bn) ++ " = " ++ sz.1)
    wrap (asg.1 ++ ", " ++ (← pe r).1)
  | .comma a b =>
    if c.inDecl then
      if let some r ← declTypeName a (some b) then return r
    -- `__sync_val_compare_and_swap(p, o, n)`, as elaborated: the
    -- compare-exchange that writes back to its compound literal (holding
    -- `o`), then the literal's value.
    if let some (n, obj, v, d) := syncValCas? a b then
      if c.syncLits.contains n then
        let vt := obj.ty.ty.nonAtomic
        return ← atomicCall "__sync_val_compare_and_swap"
          [← addrE obj, ← argE (valOperand v vt), ← argE (valOperand d vt)]
    wrap ((← withReader (Ctx.fenv ({ · with fenvSafe := false })) (peLeft e.node a)) ++ ", " ++ (← pe b).1)
  | .deref x sub =>
    if let some v := staticView? e then
      if (← get).blockStatics.contains v then return (c.n.sym.getD v (mangle v), false)
    -- `*&` of a compound literal that is printed as `*&` of it (below), as
    -- the output elaborates: printed once, so that printing is idempotent.
    if let .addrOf y@(.mk (.compoundLit n _) _ _ _) := x.node then
      if c.declAtInit.contains n && hasVolatilePartIn c.p.composites y.ty then return ← pe y
    -- In a parameter declarator, a compound literal of variably modified
    -- type printed as a literal (`functionDef`, #510), `*(bounds, &lit)`
    -- as typing makes it: the literal, its type name printed with the
    -- bounds' expressions, `(int (*)[(n)]){ 0 }`, as the output
    -- elaborates to the same again.
    if c.inDecl && !(chainBounds x).isEmpty then
      if let .addrOf y@(.mk (.compoundLit n _) _ _ _) := (chainRest x).node then
        if c.declAtInit.contains n then
          let mut m := c.locals
          let mut z := x
          while true do
            match z.node with
            | .vlaBoundExpr bn sz r =>
              m := m.insert bn ("(" ++ (← top sz) ++ ")")
              z := r
            | _ => break
          return ← withReader (fun c => { c with locals := m }) (pe y)
    -- A subscript as written, `p[i]` (`i[p]` too).
    if sub then
      match x.node with
      | .ptrAdd p i _ false | .vmPtrAdd p i _ false => return ← wrap ((← pe p).1 ++ "[" ++ (← pe i).1 ++ "]")
      | _ => pure ()
    -- A volatile access to a local of variably modified type, `*(volatile
    -- T *)&v` (the split parameters' in later parameters' declarators): the
    -- type is spelled with `__typeof__`, which adds no bounds.
    if let .conv _ (.mk (.addrOf v@(.mk (.var (.local _)) vt _ _)) _ _ _) _ _ _ := x.node then
      if e.ty.quals.volatile && !vt.quals.volatile && vt.ty.isVM && e.ty.ty == vt.ty then
        let n := (← pe v).1
        return (s!"(*(__typeof__ ({n}) volatile *)&{n})", false)
    wrap ("*" ++ (← pe x).1)
  | .addrOf x =>
    -- `(T)(&f)`, as the cast of `&f` the output elaborates to prints.
    if (retypedFn c x).isSome then
      return ← wrap (castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← wrap ("&" ++ (← pe x).1)).1)
    wrap ("&" ++ (← pe x).1)
  | .member x cid i | .bitField x cid i =>
    match (memberOf c cid i).bind (·.name) with
    | some n => wrap ((← pe x).1 ++ "." ++ n)
    -- An anonymous member is reached implicitly in C.
    | none => pe x
  | .assign l r => wrap ((← pe l).1 ++ " = " ++ (← pe r).1)
  | .compoundAssign op _ l r _ _ _ _ =>
    wrap ((← pe l).1 ++ " " ++ arithOpStr op ++ "= " ++ (← pe r).1)
  | .ptrCompoundAssign l i _ sub | .vmPtrCompoundAssign l i _ sub =>
    wrap ((← pe l).1 ++ (if sub then " -= " else " += ") ++ (← pe i).1)
  -- As written: `x += p` is its own operation, with one evaluation of `x`.
  | .intPtrAddAssign l q _ _ =>
    modify fun s => { s with intPtrAdd := true }
    wrap ((← pe l).1 ++ " += " ++ (← pe q).1)
  | .incDec pre inc l _ _ _ | .ptrIncDec pre inc l _ | .vmPtrIncDec pre inc l _ =>
    let op := if inc then "++" else "--"
    let l := (← pe l).1
    wrap (if pre then op ++ l else l ++ op)
  -- `generated` is not written: the output's calls are the program's own
  -- (docs/AST.md, *Calls the lowering generates*).
  | .call f args ft _ =>
    let as ← (callArgs c f args ft).toList.mapM fun a => return (← pe a).1
    -- A direct call names the function, whatever its printed type, unless
    -- its arguments do not fit that type (`castCallee?`).
    let callee ← match castCallee? c f args ft, f.node with
      | some f', _ => pe f'
      | none, .conv .functionDecay g _ _ _ => pe g
      | none, _ => pe f
    wrap (callee.1 ++ "(" ++ ", ".intercalate as ++ ")")
  -- An elementwise builtin: a call of its helper (`_fenv` with the flag),
  -- whose definition the output prints (`Emit.Elementwise`).
  | .builtin (.elementwise op) args _ fe =>
    match e.ty.ty with
    | .float k =>
      let h : Elementwise.Helper := (op, k, fe)
      modify fun st => if st.elementwise.contains h then st else { st with elementwise := st.elementwise.push h }
      let as ← args.toList.mapM fun a => return (← pe a).1
      wrap (Elementwise.helperName h ++ "(" ++ ", ".intercalate as ++ ")")
    | _ => builtin (.elementwise op) args op.builtinName
  | .builtin b args n _ => builtin b args n
  | .vaArg ap => wrap (castExt c e.ty.ty ++ "__builtin_va_arg(" ++ (← vaOperand ap) ++ ", " ++ (← typeNameM e.ty) ++ ")")
  | .compoundLit name steps =>
    if c.declAtInit.contains name then
      if let some items := initPlan c e.ty steps true then
        let lit := "(" ++ castExt c e.ty.ty ++ "(" ++ (← typeNameM e.ty) ++ ")" ++ (← initFromPlan items true) ++ ")"
        -- With a volatile part, as `*&` of it, which GCC does not take
        -- as the braced list it holds when it initialises an object of
        -- its type (#342): it would drop the literal's accesses.
        if hasVolatilePartIn c.p.composites e.ty then return ("(*&" ++ lit ++ ")", true)
        return (lit, true)
    -- `(*(step, ..., &name))`: the steps, then the object as an lvalue.
    let root := mkE (.var (.local name)) e.ty .lvalue
    let mut acc : Option Expr := none
    for st in steps do
      for x in ← stepExprs root st do
        acc := some (match acc with
          | some a => mkE (.comma a x) x.ty
          | none => x)
    let addr := mkE (.addrOf root) (ptrTo e.ty)
    let whole := match acc with
      | some a => mkE (.comma a addr) addr.ty
      | none => addr
    pe (mkE (.deref whole false) e.ty .lvalue)
  | .atomicLoad obj o _ =>
    -- The lvalue conversion of an `_Atomic` object is a sequentially
    -- consistent load (C11 6.3.2.1p2).
    if obj.ty.ty.isAtomic && o == .seqCst then return ← pe obj
    if nForm e.ty.ty then return ← atomicCall "__atomic_load_n" [← addrE obj, orderMacro o]
    viaBuffer e.ty fun r => return ["__atomic_load", ← addrE obj, r, orderMacro o]
  | .atomicStore obj v o bf =>
    -- Assignment to an `_Atomic` object (6.5.16.1), whose value is the
    -- stored value.
    if !e.ty.ty.isVoid then return ← wrap ((← pe obj).1 ++ " = " ++ (← pe v).1)
    if nForm v.ty.ty && !(bf && isBufferOperand v) then
      return ← atomicCall "__atomic_store_n" [← addrE obj, ← argE (valOperand v v.ty.ty), orderMacro o]
    atomicCall "__atomic_store" [← addrE obj, ← bufferOf v, orderMacro o]
  | .atomicExchange obj v o _ =>
    if nForm e.ty.ty then
      return ← atomicCall "__atomic_exchange_n" [← addrE obj, ← argE (valOperand v e.ty.ty), orderMacro o]
    viaBuffer e.ty fun r => return ["__atomic_exchange", ← addrE obj, ← bufferOf v, r, orderMacro o]
  | .atomicCompareExchange obj ex d w sOrd fOrd bf wb =>
    if wb then
      -- Another write-back compare-exchange than `__sync_val_compare_and_swap`
      -- prints (above): on an integer or pointer object with `seq_cst`
      -- orders (the checker requires both), the builtin, which returns the
      -- old value, written to `expected` in either case; it is strong,
      -- which refines `weak`.
      let pfx := if c.dialect.gnu then "" else "__extension__ "
      -- Each operand is evaluated once, into a temporary (`__auto_type`:
      -- GCC evaluates the operand of a `__typeof__` of variably modified
      -- type), and `desired` before `expected` is read, as the node
      -- evaluates its operands before the operation.
      -- (The temporaries' names are fresh: no name of the program, which
      -- an operand may read, is hidden.)
      let tp ← freshGlobal "__lcf_cas_p"
      let te ← freshGlobal "__lcf_cas_e"
      let td ← freshGlobal "__lcf_cas_d"
      let to ← freshGlobal "__lcf_cas_o"
      let tr ← freshGlobal "__lcf_cas_r"
      return (pfx ++ "({ __auto_type " ++ tp ++ " = " ++ (← addrE obj) ++
        "; __auto_type " ++ te ++ " = " ++ (← addrE ex) ++
        "; __auto_type " ++ td ++ " = " ++ (← argE d) ++
        "; __auto_type " ++ to ++ " = *" ++ te ++ "; __auto_type " ++ tr ++ " = " ++
        "__sync_val_compare_and_swap(" ++ tp ++ ", " ++ to ++ ", " ++ td ++
        "); *" ++ te ++ " = " ++ tr ++ "; (_Bool)(" ++ tr ++ " == " ++ to ++ "); })", false)
    let w := if w then "1" else "0"
    if nForm d.ty.ty && !(bf && isBufferOperand d) then
      return ← atomicCall "__atomic_compare_exchange_n"
        [← addrE obj, ← addrE ex, ← argE (valOperand d d.ty.ty), w, orderMacro sOrd, orderMacro fOrd]
    atomicCall "__atomic_compare_exchange"
      [← addrE obj, ← addrE ex, ← bufferOf d, w, orderMacro sOrd, orderMacro fOrd]
  | .atomicFence o => atomicCall "__atomic_thread_fence" [orderMacro o]
  | .atomicSignalFence o => atomicCall "__atomic_signal_fence" [orderMacro o]
  | .atomicRMW op obj v fetchOld o => atomicRMW e op obj v fetchOld o
  | .stmtExpr locals body value =>
    let on := c.fenvOn
    let st := if !c.fenvFn || (Elab.Fenv.sinkOf? e.node).isSome then on
      else Elab.Fenv.scopeState on body value
    withReader (fun c => if c.fenvOn == st then c else { c with fenvOn := st }) do
    let c ← read
    let mut lines : Array String := #[]
    if st != on then lines := lines.push (fenvPragma st)
    -- Those of variably modified type are declared by their `vmDecl`.
    let declared := body.foldl (fun acc s => match vmDeclOf s with
      | some n => acc.insert n
      | none => acc) ({} : Std.HashSet String)
    -- Whether all the lines so far are items that reading the output back
    -- passes over to find the value (null statements and pragmas).
    let mut inertOnly := true
    for n in locals do
      if c.declAtInit.contains n || declared.contains n then continue
      if let some v := c.localVars[n]? then
        lines := lines.push ((← localDeclM v))
        inertOnly := false
    let body := movePragmas c body
    -- Without a value, a last expression statement of a type other than
    -- `void` (`({ f (); static int s; })`, whose declaration prints
    -- elsewhere) is printed in a block, `({ { f (); } ; })`: before the
    -- trailing null statement alone, it would read back as the value. So
    -- is one before null statements and pragmas (`({ f (); __attribute__((fallthrough)); })`,
    -- whose attribute statement is a null statement of the AST, #457).
    -- (Pragmas, which read back as inert items, are skipped too, and the
    -- labels of a labelled one, which reads back as the value as well:
    -- `({ L: f (); __attribute__((assume (1))); })`.)
    let lastShown : Option Nat := if value.isSome then none else
      (List.range body.size).reverse.find? fun i => !(body[i]! matches .vlaFree _ | .null | .pragma _)
    let rec labelledValue : Ast.Stmt → Bool
      | .expr e => !e.ty.ty.isVoid
      | .label _ s | .case _ _ s | .default s => labelledValue s
      | _ => false
    let wrapLast : Bool := match lastShown with
      | some i => labelledValue body[i]!
      | none => false
    let mut pending : Option Pragma := none
    for h : i in [0:body.size] do
      if let .pragma p := body[i] then
        if Pragma.emitKind p.text == .loop && i + 1 < body.size then
          pending := some p
          continue
      let wrap := wrapLast && lastShown == some i
      let ls ← withReader (fun c => { c with oneLine := true })
        (stmtLines "" (if wrap then .block #[] #[body[i]] else body[i]))
      if let some p := pending then
        lines := lines.push (pragmaLine true (startsLoop ls) p)
        pending := none
      if !(body[i] matches .null | .pragma _ | .vlaFree _) then inertOnly := false
      lines := lines ++ ls
    match value with
    | some v =>
      -- A statement expression of the AST is not an lvalue (lowering
      -- gives an lvalue one as its value), but one that is only its value
      -- (null statements and pragmas aside) may read back as the lvalue
      -- GCC folds it to (`({ p; struct Q; })`, `({ ; struct Q; p; })`,
      -- whose declarations print nothing, #447): a typedef declaration,
      -- which makes no code or type, keeps it a value. (Its name is one
      -- no identifier of the program has, `freshGlobal`.)
      if inertOnly then
        lines := lines.push ("typedef int " ++ (← rvalueTypedef) ++ ";")
      lines := lines.push ((← top v) ++ ";")
    | none =>
      -- A trailing null statement keeps the value `void` (one before the
      -- `vlaFree` statements at the end, which print nothing, is the
      -- output's own, read back: #181).
      let shown := body.toList.reverse.dropWhile (· matches .vlaFree _)
      if !(shown.head? matches some .null) then lines := lines.push ";"
    let se := "({ " ++ " ".intercalate (lines.toList.map LeanCFrontend.Str.trim) ++ " })"
    -- Outside the GNU dialects, a statement expression (and the GNU
    -- extensions inside it, such as case ranges) needs `__extension__`.
    if c.dialect.gnu then return (se, false) else wrap ("__extension__ " ++ se)

/-- In a parameter declarator (`Ctx.inDecl`), what the elaborator makes
of a type name with variable length arrays, printed as that type name: the
`vlaBoundExpr`s `a` setting the bounds of a cast or `sizeof` type (`b` is
`none`), whose innermost operand `x` is printed with the bounds printed as
their expressions, or as `sizeof (char[e1]...[c])` when `x` is the size of
such a type; and the comma `a, b` of `((void) x), s`, the size `s` of the
type of an evaluated operand `x`, as `sizeof (x)`. -/
partial def declTypeName (a : Expr) (b? : Option Expr) : M (Option (String × Bool)) := do
  let c ← read
  let dimsText (m : Std.HashMap String String) (ds : List (Sum String Nat)) (k : Nat) : Option String :=
    let parts := ds.map fun d => match d with
      | .inl bn => m[bn]?
      | .inr n => some (toString n)
    if parts.all (·.isSome) then
      some ("sizeof (char" ++ String.join (parts.map fun p => "[" ++ p.getD "" ++ "]") ++
        (if k == 1 then "" else s!"[{k}]") ++ ")")
    else none
  let some b := b? | do
    let mut m := c.locals
    let mut x := a
    while true do
      match x.node with
      | .vlaBoundExpr bn sz r =>
        m := m.insert bn ("(" ++ (← top sz) ++ ")")
        x := r
      | _ => break
    if let some (ds, k) := sizeDims? x then
      -- (Unless a bound is not among the dimensions, behind a pointer,
      -- `sizeof (int (*[n++])[m++])`: the type name itself, #207.)
      let bs := ds.filterMap fun d => match d with | .inl b => some b | .inr _ => none
      if chainBounds a |>.all bs.contains then
        if let some t := dimsText m ds k then return some (t, false)
      else if let .vlaSizeof t _ := x.node then
        if chainBounds a |>.all (Elab.vmBounds t.ty).contains then
          return some ("sizeof (" ++ typeName { c with locals := m } t ++ ")", false)
    return some (← withReader (fun c => { c with locals := m }) (pe x))
  match a.node with
  -- `sizeof (__typeof__ (y))` for a `typeof` operand `y` of variably
  -- modified type, which is evaluated (and sets the bounds its type reads).
  | .stmtExpr #[] #[.expr (.mk (.conv .toVoid y' _ _ _) _ _ _)] none =>
    let y := match y'.node with
      | .conv .arrayDecay y _ _ _ | .conv .lvalue y _ _ _ => y
      | _ => y'
    match sizeDims? b with
    | some (ds, _) =>
      -- An array of constant lengths of that type: `__typeof__ (y)[3]`.
      let vd := vlaDims y.ty.ty
      let outer := ds.take (ds.length - vd.length)
      let lens := outer.filterMap fun d => match d with | .inr k => some k | .inl _ => none
      if ds.drop outer.length == vd && lens.length == outer.length then
        let dims := String.join (lens.map fun k => s!"[{k}]")
        return some ("sizeof (__typeof__ (" ++ (← top y) ++ ")" ++ dims ++ ")", false)
      return none
    | none => return none
  | .conv .toVoid x _ _ _ =>
    if sizeofComma x b then return some ("sizeof (" ++ (← top x) ++ ")", false)
    return none
  | _ => return none

/-- `name(args)`. -/
partial def atomicCall (name : String) (args : List String) : M (String × Bool) :=
  wrap (name ++ "(" ++ ", ".intercalate args ++ ")")

/-- An argument of a builtin call: as `top` prints it, but a comma
expression keeps its parentheses, which make it one argument. -/
partial def argE (e : Expr) : M String := do
  if e.node matches .comma .. then return (← pe e).1 else top e

/-- The address of an object: `p` for `*p`, else `&x`. -/
partial def addrE (x : Expr) : M String := do
  if let some v := staticView? x then
    if (← get).blockStatics.contains v then return "&" ++ (← pe x).1
  match x.node with
  | .deref p _ => argE p
  | _ => return "&" ++ (← pe x).1

/-- A buffer holding the value `v` for a generic builtin: the address of
the object it reads, or of a compound literal holding it. -/
partial def bufferOf (v : Expr) : M String := do
  match v.node with
  | .conv .lvalue l _ _ _ => if !l.ty.quals.volatile then addrE l else literal
  | _ => literal
where
  literal : M String := do
    let c ← read
    return castExt c v.ty.ty ++ "&(" ++ (← typeNameM (.ofType v.ty.ty)) ++ "){" ++ (← argE v) ++ "}"

/-- A generic builtin whose result is written to a buffer, as a statement
expression yielding the buffer's value: `call` gives the builtin's name and
arguments for the buffer's address. -/
partial def viaBuffer (t : QualType) (call : String → M (List String)) : M (String × Bool) := do
  let c ← read
  let r := "__lcf_atomic_value"
  let args ← call ("&" ++ r)
  match args with
  | n :: as =>
    let se := "({ " ++ (← tyDeclM (.ofType t.ty) r) ++ "; " ++ n ++ "(" ++ ", ".intercalate as ++ "); " ++ r ++ "; })"
    if c.dialect.gnu then return (se, false) else wrap ("__extension__ " ++ se)
  | [] => return ("", false)

/-- An atomic read-modify-write: the operator on an `_Atomic` object
(compound assignment, `++` and `--`), which is sequentially consistent, or
the fetch builtin. -/
partial def atomicRMW (e : Expr) (op : AtomicRMWOp) (obj v : Expr) (fetchOld : Bool) (o : MemOrder) :
    M (String × Bool) := do
  let c ← read
  let vt := e.ty.ty
  let isOne := match v.node with
    | .intConst 1 => true
    | .conv _ (.mk (.intConst 1) ..) _ _ _ => true
    | _ => false
  let elemSize : Option Nat := match vt with
    | .pointer q => (layoutOf c q.ty).map (·.size)
    | _ => none
  let opForm := obj.ty.ty.isAtomic && o == .seqCst &&
    match op with
    | .arith _ _ _ .usualArith _ _ => !fetchOld || isOne
    -- Pointer arithmetic only: the builtins' address arithmetic is
    -- printed as a builtin, which elaborates to it again.
    | .ptrAdd sz _ false => elemSize == some sz && (!fetchOld || isOne)
    | _ => false
  let inc := match op with
    | .arith .add .. | .ptrAdd _ false _ => true
    | _ => false
  if opForm then
    let l := (← pe obj).1
    if fetchOld then return ← wrap (l ++ (if inc then "++" else "--"))
    let (opStr, ct) := match op with
      | .arith a _ ct _ _ _ => (arithOpStr a, ct.ty)
      | .ptrAdd _ sub _ => (if sub then "-" else "+", v.ty.ty)
      | _ => ("+", v.ty.ty)
    let r := match v.node with
      | .conv _ x false _ _ => if v.ty.ty.same ct then x else v
      | _ => v
    return ← wrap (l ++ " " ++ opStr ++ "= " ++ (← pe r).1)
  -- Pointer arithmetic on an atomic pointer to a variable length array
  -- (`p += n`, `p++`): its operand is the byte offset `n * sizeof *p`,
  -- converted to `ptrdiff_t` (`vmAtomicPtrAdd`);
  -- printed as the operator on `n`, which elaborates to it again (a
  -- builtin would be address arithmetic).
  if let .ptrAdd 1 sub false := op then
    if let .pointer q := vt then
      if q.ty.isVLA && obj.ty.ty.isAtomic && o == .seqCst then
        if let .conv _ (.mk (.arith .mul _ n _ _) ..) _ _ _ := v.node then
          let n := match n.node with
            | .conv _ x false _ _ => x
            | _ => n
          let isOneN := n.node matches .intConst 1
          let l := (← pe obj).1
          if fetchOld && isOneN then return ← wrap (l ++ (if sub then "--" else "++"))
          if !fetchOld then
            return ← wrap (l ++ (if sub then " -= " else " += ") ++ (← pe n).1)
  let name (n : String) := if fetchOld then s!"__atomic_fetch_{n}" else s!"__atomic_{n}_fetch"
  -- `x += p` on an atomic integer: only compound assignment makes it.
  if let .intPtrAdd .. := op then
    modify fun s => { s with intPtrAdd := true }
    return ← wrap ((← pe obj).1 ++ " += " ++ (← pe v).1)
  match op, rmwBuiltinOp op with
  | .ptrAdd sz sub _, _ =>
    -- The builtins add bytes; a scaled operand (Clang's `__c11_atomic`
    -- forms) is multiplied out, in `size_t`, where it wraps as the
    -- address arithmetic does.
    let n := if sub then "sub" else "add"
    if sz == 1 then return ← atomicCall (name n) [← addrE obj, ← argE (rmwOperand v vt), orderMacro o]
    let st := (← typeNameM (.ofType (.int c.t.sizeT)))
    atomicCall (name n) [← addrE obj, s!"({st})" ++ (← pe v).1 ++ s!" * {sz}", orderMacro o]
  | _, some n => atomicCall (name n) [← addrE obj, ← argE (rmwOperand v vt), orderMacro o]
  | .arith a .., none => wrap ((← pe obj).1 ++ " " ++ arithOpStr a ++ "= " ++ (← pe v).1)
  | .nand .., none => wrap ((← pe obj).1 ++ " &= " ++ (← pe v).1)
  | .intPtrAdd .., none => wrap ((← pe obj).1 ++ " += " ++ (← pe v).1)

/-- An expression with its outermost parentheses removed (by slicing:
through a list of its characters, each of nested statement expressions
took time in all those inside it, #658). -/
partial def top (e : Expr) : M String := do
  let (s, w) ← pe e
  if w then return ((s.drop 1).dropEnd 1).toString else return s

/-- The `va_list` operand: a pointer to the structure on x86-64 (where
`va_list` is an array, so the pointer is what an array operand decays to),
the structure itself where `va_list` is not an array. -/
partial def vaOperand (ap : Expr) : M String := do
  let c ← read
  match c.t.vaList with
  | .sysvX86_64 => return (← pe ap).1
  | .aapcs64 =>
    -- The `va_list` structure itself: `ap` for `&ap`, which elaborating
    -- `ap` gives back (a fixed point).
    match ap.node with
    | .addrOf x => return (← pe x).1
    | _ => return "(*" ++ (← pe ap).1 ++ ")"

/-- The builtin `b` is printed with its recorded spelling `n` when that is
one of the spellings that elaborate to `b` (`__builtin_clzl` and
`__builtin_clzll` are both `clz 64` on LP64), and otherwise with one chosen
from its operand. An embedder's builtin is printed as `n(args)`. -/
partial def builtin (b : Builtin) (args : Array Expr) (n : String) : M (String × Bool) := do
  let c ← read
  -- Printing is stateful (it creates objects), so each operand is printed
  -- once: the `va_*` operands by `vaOperand`, the others here.
  let as : List String ← match b with
    | .vaStart | .vaEnd | .vaCopy => pure []
    | _ => args.toList.mapM fun a => return (← pe a).1
  let call (n : String) (xs : List String) : M (String × Bool) :=
    wrap (n ++ "(" ++ ", ".intercalate xs ++ ")")
  let sfx (w : Nat) : String :=
    if w == 32 then "" else
    match args[0]? with
    | some a => if a.ty.ty == .int .ullong then "ll" else "l"
    | none => "l"
  -- `base`, `basel` and `basell` for a builtin on `unsigned int`, `long`
  -- or `long long` of width `w`: the recorded spelling if it is one of
  -- these, of that width.
  let sized (base : String) (w : Nat) : String :=
    let ok := [("", IntKind.uint), ("l", .ulong), ("ll", .ullong)].any fun (s, k) =>
      n == base ++ s && c.t.intWidth k == w
    if ok then n else base ++ sfx w
  match b with
  | .embedder => call n as
  -- Without a named parameter (C23 `f(...)`), `0`, as in `<stdarg.h>`.
  | .vaStart => call "__builtin_va_start" [← vaOperand args[0]!, if c.lastParam.isEmpty then "0" else c.lastParam]
  | .vaEnd => call "__builtin_va_end" [← vaOperand args[0]!]
  | .vaCopy => call "__builtin_va_copy" [← vaOperand args[0]!, ← vaOperand args[1]!]
  | .unreachable => call "__builtin_unreachable" []
  | .trap => call "__builtin_trap" []
  | .bswap w => call s!"__builtin_bswap{w}" as
  | .clz w => call (sized "__builtin_clz" w) as
  | .ctz w => call (sized "__builtin_ctz" w) as
  | .popcount w => call (sized "__builtin_popcount" w) as
  -- The variant of the operand's type: `__builtin_floorf` of a `float`.
  | .fabs | .toIntegral _ | .copysign =>
    let sfx := match args[0]? with
      | some a => match a.ty.ty with
        | .float k => k.mathSuffix
        | _ => ""
      | none => ""
    -- A binary64 `long double` (`Target.longDouble64`): GCC may lower the
    -- `l` variant of a rounding to a call of the C library's function
    -- (`roundl`, at every optimisation level), which on x86-64 glibc
    -- takes the x87 format; so the `double` one, on the operand converted
    -- exactly. The normalisation equates the two (`Normal.simp`).
    if sfx == "l" && c.t.longDouble64 && b matches .toIntegral _ then
      let (r, _) ← call b.defaultName (as.map fun a => "(double)" ++ a)
      return ← wrap ("(long double)" ++ r)
    call (b.defaultName ++ sfx) as
  | .sqrt => call "__builtin_sqrt" as
  | .complex => call "__builtin_complex" as
  | .memcpy => call "__builtin_memcpy" as
  -- A typed form (`__builtin_sadd_overflow`) keeps its spelling: its
  -- operands already have the fixed types.
  | .overflow op => call (if Ast.overflowSpellings op |>.contains n then n else b.defaultName) as
  | .overflowP .. => call b.defaultName as
  | .objectSize t _ => call b.defaultName (as ++ [toString t])
  -- `__builtin_alloca` for the `alloca` spelling too (#365); the constant
  -- arguments as `size_t` constants.
  | .alloca a m => call b.defaultName (as ++ (a.toList ++ m.toList).map (s!"{·}UL"))
  | .vaArgPack | .vaArgPackLen => call b.defaultName []
  -- (Printed as calls of the helpers, `peNode`.)
  | .elementwise _ => call b.defaultName as

/-- The expressions that perform one initialisation step. -/
partial def stepExprs (root : Expr) (st : InitStep) : M (Array Expr) := do
  let c ← read
  match st with
  | .store path v => return #[assignTo (pathExpr c root path) v]
  | .zero path =>
    let tgt := pathExpr c root path
    if isBitFieldE tgt || !isAggregate tgt.ty.ty then return #[assignTo tgt (zeroOf (← read).t tgt.ty)]
    let size := ((layoutOf c tgt.ty.ty).map (·.size)).getD 0
    if volatileAtPath c.p.composites root.ty path then
      return volatileByteStores tgt (Array.replicate size 0)
    let z ← if c.inlineOnly || c.literalStrings then do
        let z ← freshGlobal "__lcf_zeros"
        modify fun s => { s with localStatics := s.localStatics.push s!"static const unsigned char {z}[{max size 1}];" }
        pure z
      else zeroObject size
    return #[memcpyTo tgt (mkE (.conv .arrayDecay (mkE (.var (.global z)) (.ofType .void) .lvalue) false false [])
      (ptrTo (.ofType (.int .uchar)))) size]
  | .string path units count =>
    let tgt := pathExpr c root path
    let some (el, n, es) := charArrayInfo c tgt.ty | return #[]
    if n == 0 then return #[]
    if volatileAtPath c.p.composites root.ty path then
      return volatileByteStores tgt (stringStepBytes units count n es)
    let arrTy : QualType := .ofType (.array el.unqual (.fixed n))
    let name ← freshGlobal "__lcf_init"
    let us := units.extract 0 count
    if c.inlineOnly || c.literalStrings then
      let cty : QualType := .ofType (.array (el.unqual.withQuals { const := true }) (.fixed n))
      let line := "static " ++ (← tyDeclM cty name) ++ " = " ++ (← initStr cty (.string us)) ++ ";"
      modify fun s => { s with localStatics := s.localStatics.push line }
      return #[memcpyTo tgt (mkE (.conv .arrayDecay (mkE (.var (.global name)) cty .lvalue) false false [])
        (ptrTo (el.unqual.withQuals { const := true }))) (n * es)]
    let g : GlobalVar :=
      { name, symbol := name, type := arrTy, linkage := .internal, status := .definition,
        threadLocal := false, align := staticAlign c arrTy.ty,
        init := some { typed := .string us, flat := #[] }, loc := default }
    modify fun s => { s with extras := s.extras.push g }
    return #[memcpyTo tgt (mkE (.conv .arrayDecay (mkE (.var (.global name)) arrTy .lvalue) false false [])
      (ptrTo el.unqual)) (n * es)]

/-- The all-zero object, at least `size` bytes long. -/
partial def zeroObject (size : Nat) : M String := do
  modify fun s => { s with zeroUses := s.zeroUses + 1 }
  match (← get).zeroName with
  | some z =>
    modify fun s => { s with zeroSize := max s.zeroSize size }
    return z
  | none =>
    let z ← freshGlobal "__lcf_zeros"
    modify fun s => { s with zeroName := some z, zeroSize := max s.zeroSize size }
    return z

/-- A block: `{`, declarations of `locals`, `body`, `}`. The first line is
not indented; the others are indented for depth `ind`. -/
partial def blockLines (ind : String) (locals : Array String) (body : Array Stmt)
    (pre : Array String := #[]) (preStmts : Array String := #[])
    (after : Array (Nat × String) := #[]) (state : Option Bool := none) : M (Array String) := do
  -- A block whose `#pragma STDC FENV_ACCESS` state (`state`, if given) is
  -- not the enclosing scope's starts with the pragma (as `_Pragma`, since
  -- a statement expression is printed on one line).
  let c ← read
  let on := c.fenvOn
  let st := state.getD (if c.fenvFn then Elab.Fenv.scopeState on body else on)
  let ls ← if st == on then blockLinesIn ind locals body pre preStmts after
    else withReader ({ · with fenvOn := st }) (blockLinesIn ind locals body pre preStmts after)
  if st == on || ls.size == 0 then return ls
  -- (`ON` after the block's leading `STDC` pragmas, so after a
  -- `FENV_ROUND FE_DYNAMIC` there; `OFF` before them, so before a
  -- `FENV_ROUND FE_TONEAREST`, which may not be in the scope of `ON`.)
  let at0 := if st then 1 + leadingStdcLines body else 1
  return ls.extract 0 at0 ++ #[ind ++ "  " ++ fenvPragma st] ++ ls.extract at0 ls.size

partial def blockLinesIn (ind : String) (locals : Array String) (body : Array Stmt)
    (pre : Array String) (preStmts : Array String)
    (after : Array (Nat × String)) : M (Array String) := do
  let c ← read
  let body := if after.isEmpty then movePragmas c body else body
  let ind2 := ind ++ "  "
  let mut out : Array String := #["{"]
  -- The leading `STDC` pragmas first (`leadingStdc`).
  let lead := leadingStdc body
  for s in body.extract 0 lead do
    out := out ++ (← stmtLines ind2 s).map (ind2 ++ ·)
  for l in pre do out := out.push (ind2 ++ l)
  -- C fixes a variably modified type when its declaration is reached: an
  -- object whose type refers to bounds set in this block is declared
  -- after the last of them is set.
  let mut boundAt : Std.HashMap String Nat := {}
  for h : i in [0:body.size] do
    if let some b := setsBound body[i] then boundAt := boundAt.insert b i
  let mut later : Array (Nat × String) := after
  let declared := body.foldl (fun acc s => match vmDeclOf s with
    | some n => acc.insert n
    | none => acc) ({} : Std.HashSet String)
  for n in locals do
    if c.declAtInit.contains n || declared.contains n then continue
    if let some v := c.localVars[n]? then
      let pos := (Elab.vmBounds v.type.ty).foldl (fun m b =>
        match boundAt[b]? with
        | some i => some (max i (m.getD 0))
        | none => m) none
      match pos with
      | some i => later := later.push (i, (← localDeclM v))
      | none => out := out.push (ind2 ++ (← localDeclM v))
  for l in preStmts do out := out.push (ind2 ++ l)
  -- A loop pragma, printed as written when a loop follows it.
  let mut pending : Option Pragma := none
  for h : i in [0:body.size] do
    if i < lead then
      for (j, l) in later do
        if j == i then out := out.push (ind2 ++ l)
      continue
    if let .pragma p := body[i] then
      if Pragma.emitKind p.text == .loop && i + 1 < body.size && !later.any (·.1 == i) then
        pending := some p
        continue
    let ls ← stmtLines ind2 body[i]
    if let some p := pending then
      out := out.push (ind2 ++ pragmaLine c.oneLine (startsLoop ls) p)
      pending := none
    if h : 0 < ls.size then
      out := out.push (ind2 ++ ls[0]) ++ ls.extract 1 ls.size
    for (j, l) in later do
      if j == i then out := out.push (ind2 ++ l)
  return out.push (ind ++ "}")

/-- A sub-statement, always printed as a block. -/
partial def subBlock (ind : String) (s : Stmt) : M (Array String) := do
  match s with
  | .block locals body =>
    -- A `for` statement whose first clause its header holds is printed as
    -- the statement, in braces.
    if (forHead? (← read) locals body).isSome then return ← blockLines ind #[] #[s]
    blockLines ind locals body
  | s => blockLines ind #[] #[s]

/-- The header's first clause of a `for` statement with a first clause
(`forHead?`), with its `;`. -/
partial def forHeader (h : ForHead) : M String := do
  match h with
  | .expr e => return (← withReader (Ctx.fenv ({ · with fenvSafe := false })) (top e)) ++ ";"
  | .decl v none => return (← localDeclM v)
  | .decl v (some (.inl items)) => return (← localDeclWithM v (← initFromPlan items false))
  | .decl v (some (.inr val)) => return (← localDeclWithM v (← top val))

/-- `head` and the statement `s` it labels (`L: `, `case 1: `): a
statement whose first line is a directive (a pragma) goes on the next line,
after a null statement. -/
partial def labelled (ind head : String) (s : Stmt) : M (Array String) := do
  let ls ← stmtLines ind s
  if h : 0 < ls.size then
    if ls[0].startsWith "#" then return #[head ++ ";", ind ++ ls[0]] ++ ls.extract 1 ls.size
  return attach head ls

/-- The lines of a statement. The first line is not indented. -/
partial def stmtLines (ind : String) (s : Stmt) : M (Array String) :=
  -- The value of an expression statement is discarded (`Ctx.fenvSafe`).
  withReader (Ctx.fenv fun c => { c with fenvSafe := true, fenvParent := 0 }) do
  let c ← read
  let discarded (x : Expr) : M String := withReader (Ctx.fenv ({ · with fenvSafe := false })) (top x)
  match s with
  | .expr e => return #[(← discarded e) ++ ";"]
  | .init name steps =>
    let some v := c.localVars[name]? | return #[]
    -- A declaration without an initialiser, where it was (its `vmDecl`
    -- declares a variably modified object).
    if steps.isEmpty then
      if c.declAtInit.contains name then return #[← localDeclM v] else return #[]
    if c.declAtInit.contains name then
      if let some items := initPlan c v.type steps false then
        return #[(← localDeclWithM v (← initFromPlan items false))]
    let root := mkE (.var (.local name)) v.type .lvalue
    let mut out : Array String := #[]
    for st in steps do
      for x in ← stepExprs root st do
        out := out.push ((if out.isEmpty then "" else ind) ++ (← top x) ++ ";")
    return if out.isEmpty then #[";"] else out
  | .block locals body =>
    -- A `for` statement with its first clause (`ForInit`), when the header
    -- can hold it.
    if let some h := forHead? c locals body then
      if let some (.for cnd step b _) := body.back? then return ← forLines ind (← forHeader h) cnd step b
    -- The block of a selection or iteration statement (C11 6.8.4p3,
    -- 6.8.5p5) whose objects are all compound literals printed in place is
    -- printed as the statement, whose elaboration makes the block again
    -- (printed in braces, it would gain a block each time).
    if h : body.size = 1 then
      if !locals.isEmpty && (body[0] matches .while .. | .doWhile .. | .for .. | .ite .. | .switch ..) &&
          locals.all (fun n => c.declAtInit.contains n || (c.localVars[n]?).isNone) then
        return ← stmtLines ind body[0]
    blockLines ind locals body
  | .ite cnd t e =>
    let tl ← subBlock ind t
    let head := "if (" ++ (← top cnd) ++ ") "
    match e with
    | .null => return attach head tl
    | _ =>
      let el ← subBlock ind e
      let tl := attach head tl
      return tl.pop ++ attach (ind ++ "} else ") el
  | .while cnd b => return attach ("while (" ++ (← top cnd) ++ ") ") (← subBlock ind b)
  | .doWhile b cnd =>
    let bl ← subBlock ind b
    return (attach "do " bl).pop.push (ind ++ "} while (" ++ (← top cnd) ++ ");")
  | .for cnd step b _ => forLines ind ";" cnd step b
  | .switch e b =>
    let k := (Elab.intKindOf? c.st e.ty.ty).getD .int
    let head := "switch (" ++ (← top e) ++ ") "
    let bl ← withReader (fun c => { c with switchKind := k }) (subBlock ind b)
    return attach head bl
  | .case lo hi s =>
    -- A `bits` type's values are printed as constants of its carrier.
    let k := c.switchKind.carrier
    let l := "case " ++ (intLit c.t k lo).1 ++ (if lo == hi then "" else " ... " ++ (intLit c.t k hi).1) ++ ": "
    labelled ind (l ++ declGuard c s) s
  | .default s => labelled ind ("default: " ++ declGuard c s) s
  | .label n s => labelled ind (n ++ ": " ++ declGuard c s) s
  | .pragma p =>
    -- `FENV_ACCESS` is printed from the flags (`fenvPragma`), not here.
    if Pragma.emitKind p.text == .fromFlags then return #[]
    return #[pragmaLine c.oneLine false p]
  | .goto n => return #["goto " ++ n ++ ";"]
  | .computedGoto e => return #["goto *" ++ (← pe e).1 ++ ";"]
  | .break => return #["break;"]
  | .continue => return #["continue;"]
  | .ret none => return #["return;"]
  | .ret (some e) => return #["return " ++ (← top e) ++ ";"]
  | .null => return #[";"]
  | .vlaBound b e =>
    let rhs ← match c.boundText[b]? with
      | some x => pure x
      | none => pure (← pe e).1
    return #[(c.locals.getD b (mangle b)) ++ " = " ++ rhs ++ ";"]
  | .vlaAlloc n _ _ =>
    let some v := c.localVars[n]? | return #[";"]
    return #[(← localDeclM v)]
  -- C frees variable length arrays when their scope is left.
  | .vlaFree _ => return #[]
  | .vlaExit _ j => stmtLines ind j
  -- A variably modified object is declared where its scope begins: C
  -- fixes its type there.
  | .vmDecl n =>
    let some v := c.localVars[n]? | return #[]
    if c.declAtInit.contains n then return #[]
    return #[(← localDeclM v)]
  -- A block-scope static whose type only its declaration can give (one
  -- with `[*]` bounds in the program) is declared in its block, followed by
  -- the lifted objects whose initialisers refer to it, each once all the
  -- block-scope objects it refers to are declared (those it refers to
  -- first).
  | .vmStatic x t =>
    let some g := c.p.globals.find? (·.symbol == x) | return #[]
    if !blockStatic g then return #[]
    -- The objects declared in a block: the block statics and the lifted
    -- objects whose initialisers refer to one of them.
    let inBlock := blockObjects c.p.globals
    modify fun s => { s with blockStatics := s.blockStatics.insert x }
    let mut out := #[]
    if let (_, some l) ← globalLines g (some t) then out := out.push l
    for _ in [0:c.p.globals.size] do
      let declared := (← get).blockStatics
      let ready := c.p.globals.filter fun d =>
        inBlock.contains d.symbol && !blockStatic d && !declared.contains d.symbol &&
          (initSymbols d).toList.all fun s => !inBlock.contains s || declared.contains s || s == d.symbol
      if ready.isEmpty then break
      modify fun s => { s with blockStatics := ready.foldl (·.insert ·.symbol) s.blockStatics }
      for d in ready do
        if let (_, some l) ← globalLines d then out := out.push (if out.isEmpty then l else ind ++ l)
    return out
  | .asm a outs ins =>
    if a.basic then return #["__asm__ (\"" ++ templateEscape a.template a.bytes false ++ "\");"]
    let tmpl := "\"" ++ templateEscape a.template a.bytes true ++ "\""
    let name (n : Option String) := match n with | some n => "[" ++ asmOperandName n ++ "] " | none => ""
    let mut os := #[]
    for (o, x) in a.outputs.zip outs do
      os := os.push (name o.name ++ "\"" ++ o.constraint.renderOutput o.mode ++ "\" (" ++ (← top x) ++ ")")
    let mut is := #[]
    for (i, x) in a.inputs.zip ins do
      is := is.push (name i.name ++ "\"" ++ i.constraint.renderInput ++ "\" (" ++ (← top x) ++ ")")
    -- The clobbers as written, with their `%`.
    let cl := (a.clobbers.toList.zipIdx).map fun (cl, i) =>
      "\"" ++ (if a.percentClobbers.contains i then "%" else "") ++ strEscape cl ++ "\""
    return #["__asm__ " ++ (if a.volatile then "__volatile__ " else "") ++ "(" ++ tmpl ++ " : " ++
      ", ".intercalate os.toList ++ " : " ++ ", ".intercalate is.toList ++ " : " ++ ", ".intercalate cl ++ ");"]

/-- A `for` statement: its header, whose first clause `init` (with its
`;`) is given, and its body. -/
partial def forLines (ind init : String) (cnd step : Option Expr) (b : Stmt) : M (Array String) := do
  let cs ← match cnd with
    | some x => pure (" " ++ (← top x))
    | none => pure ""
  -- The step's value is discarded (`Ctx.fenvSafe`).
  let ss ← match step with
    | some x => pure (" " ++ (← withReader (Ctx.fenv ({ · with fenvSafe := false })) (top x)))
    | none => pure ""
  return attach ("for (" ++ init ++ cs ++ ";" ++ ss ++ ") ") (← subBlock ind b)

/-- An initialiser from `initPlan`. -/
partial def initFromPlan (items : Array InitItem) (braced : Bool) : M String := do
  let c ← read
  let one (it : InitItem) : M String := match it with
    | .value _ v => return (← pe v).1
    | .zero _ agg => return if agg then emptyInit c else "0"
    | .str _ t us => initStr t (.string us)
  if items.isEmpty then return emptyInit c
  if h : items.size = 1 then
    if items[0].desig.isEmpty then
      let s ← one items[0]
      return if braced && !s.startsWith "{" then "{ " ++ s ++ " }" else s
  let mut out : Array String := #[]
  for it in items do out := out.push (it.desig ++ " = " ++ (← one it))
  return "{ " ++ ", ".intercalate out.toList ++ " }"

partial def initStr (t : QualType) (si : StaticInit) : M String := do
  let c ← read
  -- An atomic object is initialised as an object of its non-atomic type.
  let t := match t.ty with
    | .atomic b _ _ => QualType.mk b t.quals none
    | _ => t
  match si with
  | .zero =>
    -- A null pointer is printed as the conversion elaborating `0` gives.
    if isAggregate t.ty then return emptyInit c
    else if t.ty matches .pointer _ && !Elab.hasUnspecifiedBound t.ty then
      return "(" ++ castExt c t.ty ++ "(" ++ (← typeNameM t.unqual) ++ ")0)"
    else return "0"
  | .scalar e => return (← pe (foldNamed c.p 10000 e)).1
  | .string units =>
    -- A flexible array member (#214): every unit, so that the output has
    -- as many elements: a narrow literal with its last unit, a zero, as
    -- its terminating null, or the units by index, the last one included.
    if let .array el .incomplete := t.ty then
      let es := ((layoutOf c el.ty).map (·.size)).getD 1
      if es == 1 && units.back? == some 0 then return narrowLit units.pop
      let elem (u : Nat) : StaticInit :=
        let v : Int := match el.ty with
          | .int k => Elab.wrapTo c.t k u
          | _ => Int.ofNat u
        .scalar (mkE (ExprNode.intConst v) el.unqual)
      return ← initStr t (.array (units.map elem))
    let some (el, n, es) := charArrayInfo c t | return emptyInit c
    let us := trimUnits units n
    if es == 1 then return narrowLit us
    let items := (List.range us.size).filterMap fun i =>
      let u : Nat := us[i]!
      if u == 0 then none
      else
        let v : Int := match el.ty with
          | .int k => Elab.wrapTo c.t k u
          | _ => (u : Int)
        some s!"[{i}] = {(intConstStr c el.ty v).1}"
    return if items.isEmpty then emptyInit c else "{ " ++ ", ".intercalate items ++ " }"
  | .array elems =>
    let et := match t.ty with
      | .array e _ => e
      | _ => t
    let mut items : Array String := #[]
    for h : i in [0:elems.size] do
      -- A flexible array member's last element is printed even when zero,
      -- as it gives the number of elements (#214).
      if !elems[i].isZero || (t.ty matches .array _ .incomplete && i + 1 == elems.size) then
        items := items.push s!"[{i}] = {← initStr et elems[i]}"
    return if items.isEmpty then emptyInit c else "{ " ++ ", ".intercalate items.toList ++ " }"
  | .struct _ | .union .. =>
    let .composite cid := t.ty | return emptyInit c
    let items ← designators cid si
    return if items.isEmpty then emptyInit c else "{ " ++ ", ".intercalate items.toList ++ " }"

/-- The designated initialisers of a structure or union initialiser. The
members of an anonymous member are designated directly (C11 6.7.2.1p13). -/
partial def designators (cid : CompositeId) (si : StaticInit) : M (Array String) := do
  let c ← read
  -- The member a union initialiser selects is kept even when it is zero.
  let isUnion := (c.p.composites[cid]?.map (·.isUnion)).getD false
  let one (i : Nat) (v : StaticInit) : M (Array String) := do
    let some m := memberOf c cid i | return #[]
    if v.isZero && !isUnion then return #[]
    match m.name with
    | some n => return #[s!".{n} = {← initStr m.type v}"]
    | none =>
      match m.type.ty, m.bitField with
      | .composite sub, none =>
        let ds ← designators sub v
        -- A zero anonymous member selected in a union: its first named
        -- member, as a zero initialiser.
        if ds.isEmpty && isUnion then
          match (c.p.composites[sub]?.map (·.members.toList)).getD [] |>.find? (·.name.isSome) with
          | some fm => return #[s!".{fm.name.getD ""} = {← initStr fm.type .zero}"]
          | none => return #[]
        return ds
      | _, _ => return #[]
  match si with
  | .struct members =>
    let mut out := #[]
    for h : i in [0:members.size] do out := out ++ (← one i members[i])
    return out
  | .union idx v => one idx v
  | _ => return #[]

/-- The forward declaration and the definition (if any) of an object. -/
partial def globalLines (g : GlobalVar) (ty? : Option QualType := none) : M (String × Option String) := do
  let c ← read
  -- A block-scope static of variably modified type is declared with its
  -- own type (`ty?`), in its block.
  let gty := ty?.getD g.type
  let cname := if g.linkage == .none then c.n.sym.getD g.symbol (mangle g.symbol) else g.name
  let label := if g.linkage == .none then "" else asmLabel g.name g.symbol
  let attrs := symAttrs g.attrs ++
    -- An explicit alignment as `localAlignAttr`: the object's own.
    (if g.explicitAlign.isSome || g.align != staticAlign c g.type.ty then [s!"aligned({g.align})"]
     else []) ++
    (match g.tlsModel with
     | some m => [s!"tls_model(\"{tlsName m}\")"]
     | none => [])
  let core := (if g.threadLocal then "_Thread_local " else "") ++ (← tyDeclM gty cname) ++ label
  let ext := if needsExtension c g.type.ty || !(← extForM g.type).isEmpty then "__extension__ "
    else if g.threadLocal then c11Ext c else ""
  let storage := ext ++ if g.linkage == .external then "" else "static "
  let alias := attrList (attrs ++ aliasAttr g.attrs)
  let fwd := ext ++ (if g.linkage == .external then "extern " else "static ") ++ core ++ attrList attrs ++ ";"
  -- An alias defines its symbol as the target's; it has no initialiser.
  if g.attrs.aliasOf.isSome && g.status != .declaration then
    let st := if g.linkage == .external then ext ++ "extern " else storage
    return (fwd, some (st ++ core ++ alias ++ ";"))
  match g.status with
  | .definition =>
    -- All zero (`.zero`, as for a block-scope static without an
    -- initialiser, or an aggregate printed as `emptyInit`): an object of
    -- internal or no linkage is printed without an initialiser, which
    -- zero-initialises it all the same (C11 6.7.9p10, and 6.9.2p2 at file
    -- scope) and elaborates to `.zero` again, where `= 0` would elaborate
    -- to a conversion of `0`, printed otherwise (`0U`), and `{0}` (in a
    -- dialect without `{}`) to an explicit zero first element (`{ [0] = 0
    -- }`). An external object keeps an initialiser, so that it stays a
    -- strong definition (a tentative one is a common symbol under
    -- `-fcommon`): a scalar's zero as the conversion prints, an aggregate's
    -- `{}`, under `__extension__` in a dialect without it.
    let zeroInit : M (String × Bool) := do
      if g.linkage != .external then return ("", false)
      let t := match g.type.ty with
        | .atomic b _ _ => QualType.mk b g.type.quals none
        | _ => g.type
      if isAggregate t.ty then
        return (" = {}", !(c.dialect.gnu || c.dialect.std == .c23))
      match t.ty with
      | .int _ | .float _ | .pointer _ => return (" = " ++ (← top (zeroOf (← read).t t)), false)
      | _ => return (" = " ++ (← withReader ({ · with inStaticInit := true }) (initStr g.type .zero)), false)
    let (init, needsExt) ← match g.init with
      | some { typed := .zero, .. } => zeroInit
      | some gi => do
        let i ← withReader ({ · with inStaticInit := true }) (initStr g.type gi.typed)
        -- An initialised flexible array member is a GNU extension (#214).
        if i == emptyInit c then zeroInit else pure (" = " ++ i, gi.flexCount != 0 && !c.dialect.gnu)
      | none => zeroInit
    let storage := if needsExt && ext.isEmpty then "__extension__ " ++ storage else storage
    return (fwd, some (storage ++ core ++ alias ++ init ++ ";"))
  | .tentative =>
    -- A common symbol has the attribute on its tentative definition, the
    -- last declaration of it the output has (GCC decides by that one), and
    -- so has `nocommon` (`GlobalVar.nocommon`), so that the output means
    -- the same with and without `-fcommon`.
    let alias := if g.common then attrList (attrs ++ aliasAttr g.attrs ++ ["common"])
      else if g.nocommon then attrList (attrs ++ aliasAttr g.attrs ++ ["nocommon"]) else alias
    return (fwd, some (storage ++ core ++ alias ++ ";"))
  | .declaration =>
    if g.attrs.aliasOf.isSome then return (fwd, some (ext ++ "extern " ++ core ++ alias ++ ";"))
    return (fwd, none)

end

/-! ## Declarations -/


/-- Identifiers of strict C that are macros (`1`) in the GNU dialects. -/
def outputMacros : List String := ["linux", "unix"]

/-- Whether a byte can be part of an identifier (ASCII, as
`Char.isAlphanum` and `_`). -/
def isIdentByte (b : UInt8) : Bool :=
  (b ≥ 48 && b ≤ 57) || (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || b == 95

/-- `close found start stop` on each identifier `bytes[start:stop]` from
position `i`, where the identifier being read starts at `start` (not on the
empty ones between two bytes that are not of identifiers). Specialised for
its `close`. -/
@[specialize] def preludeScan (bytes : ByteArray) (close : Std.HashSet String → Nat → Nat → Std.HashSet String)
    (i start : Nat) (found : Std.HashSet String) : Std.HashSet String :=
  if h : i < bytes.size then
    if isIdentByte bytes[i] then preludeScan bytes close (i + 1) start found
    else preludeScan bytes close (i + 1) (i + 1) (if start < i then close found start i else found)
  else if start < bytes.size then close found start bytes.size else found
termination_by bytes.size - i

/-- The lines that make the identifiers of `outputKeywords` and
`outputMacros` that `text` uses ordinary identifiers again: `#undef` for a
macro, a macro renaming a keyword. Uses in string literals are counted too,
which is harmless. -/
def outputPrelude (text : String) : Array String := Id.run do
  let words : Std.HashSet String := Std.HashSet.ofList (outputKeywords ++ outputMacros)
  -- The lengths of the words, as the bits of a number.
  let lens : Nat := (outputKeywords ++ outputMacros).foldl (fun m w => m ||| 1 <<< w.length) 0
  let bytes := text.toUTF8
  -- Over the bytes (an identifier is ASCII: `Char.isAlphanum` is), with
  -- the start of the identifier being read; a String is built only for an
  -- identifier as long as one of the words.
  let close (found : Std.HashSet String) (start stop : Nat) : Std.HashSet String :=
    if lens.testBit (stop - start) then
      match String.fromUTF8? (bytes.extract start stop) with
      | some w => if words.contains w then found.insert w else found
      | none => found
    else found
  let found := preludeScan bytes close 0 0 {}
  let mut out := #[]
  for w in outputMacros do
    if found.contains w then out := out.push s!"#undef {w}"
  for w in outputKeywords do
    if found.contains w then out := out.push s!"#define {w} __lcf_kw_{w}"
  return out

/-- The typedefs of the atomic types of composites that have the
composite's own alignment (`Names.compAtomic`) that the lines `text` use:
`typedef _Atomic(struct S) __lcf_atomic_S;`, after the forward declaration
of `struct S` and before its definition, so that the atomic type is formed
while `S` is incomplete and gets its layout (`docs/AST.md`, *Atomic
types*). -/
def atomicTypedefs (c : Ctx) (text : Array String) : Array String := Id.run do
  let names := c.n.compAtomic
  if names.all (·.isEmpty) then return #[]
  let mut want : Std.HashSet String := {}
  for n in names do
    if !n.isEmpty then
      for (a, b) in [(false, false), (true, false), (false, true), (true, true)] do
        want := want.insert (atomicTypedefName n a b)
  let needle := "__lcf_atomic_".toUTF8
  -- Identifier bytes: letters, digits, `_` and those of UTF-8 sequences
  -- (identifiers may have other characters).
  let idByte (x : UInt8) : Bool := (Char.ofNat x.toNat).isAlphanum || x == 95 || x ≥ 128
  let mut used : Std.HashSet String := {}
  for line in text do
    let b := line.toUTF8
    if b.size < needle.size then continue
    let mut i := 0
    while i + needle.size ≤ b.size do
      let mut ok := true
      for j in [0:needle.size] do
        if b.get! (i + j) != needle.get! j then ok := false; break
      if ok && (i == 0 || !idByte (b.get! (i - 1))) then
        let mut k := i + needle.size
        while k < b.size && idByte (b.get! k) do k := k + 1
        if let some w := String.fromUTF8? (b.extract i k) then
          if want.contains w then used := used.insert w
        i := k
      else i := i + 1
  let mut out := #[]
  for h : i in [0:names.size] do
    if names[i].isEmpty then continue
    for (a, b) in [(false, false), (true, false), (false, true), (true, true)] do
      let n := atomicTypedefName names[i] a b
      if used.contains n then
        let qs := " ".intercalate (qualWords { const := a, volatile := b })
        -- The qualifier form, which (unlike `_Atomic(T)`) forms only the
        -- type with all the qualifiers, as GCC keeps them.
        out := out.push s!"typedef {if qs.isEmpty then "" else qs ++ " "}_Atomic {compKeyword c i} {c.n.compTag[i]!} {n};"
  return out

/-- Whether `needle` occurs in `hay`. -/
def bytesContain (hay needle : ByteArray) : Bool := Id.run do
  if needle.size == 0 then return true
  if hay.size < needle.size then return false
  for i in [0:hay.size - needle.size + 1] do
    if hay.get! i == needle.get! 0 then
      let mut ok := true
      for j in [1:needle.size] do
        if hay.get! (i + j) != needle.get! j then ok := false; break
      if ok then return true
  return false

/-- `s` with the identifiers `__lcf_kw_<w>`, for `w` among
`outputKeywords`, spelled `w`. -/
def unKeywordName (s : String) : String :=
  outputKeywords.foldl (fun acc w => acc.replace ("__lcf_kw_" ++ w) w) s

/-- The output text with every identifier `__lcf_kw_<w>` outside string and
character literals spelled `w`, which the prelude's macro turns back into
`__lcf_kw_<w>`: so an identifier of the program that `--emit=c` renamed
this way is printed as it was in the original, and the output of the
output is the same (a fixed point). -/
def unKeywordText (text : String) : String := Id.run do
  if !bytesContain text.toUTF8 "__lcf_kw_".toUTF8 then return text
  let mut out : String := ""
  let mut ident : String := ""
  -- 0: code; 1: in a string literal; 2: in a character literal.
  let mut mode : Nat := 0
  let mut esc := false
  for ch in text.toList do
    if mode == 0 then
      if ch.isAlphanum || ch == '_' then ident := ident.push ch; continue
      if !ident.isEmpty then
        out := out ++ (if outputKeywords.any (ident == "__lcf_kw_" ++ ·) then ident.drop 9 |>.toString else ident)
        ident := ""
      if ch == '"' then mode := 1 else if ch == '\'' then mode := 2
      out := out.push ch
    else
      out := out.push ch
      if esc then esc := false
      else if ch == '\\' then esc := true
      else if (mode == 1 && ch == '"') || (mode == 2 && ch == '\'') then mode := 0
  if !ident.isEmpty then
    out := out ++ (if outputKeywords.any (ident == "__lcf_kw_" ++ ·) then ident.drop 9 |>.toString else ident)
  return out

/-- Whether a K&R parameter is declared in the body, from an incoming one. -/
def knrConverted (p : Param) : Bool :=
  (!p.incoming.same p.var.type || p.var.type.ty.isVM) && !Elab.knrQualifiedArray p


/-- `hasAtomicVMTree`, which is false for a type without atomic and variable
length array types: for a type of more than `TypeNames.limit` nodes as a
tree, decided through `bigInfo` first. -/
def hasAtomicVM (t : CType) : Bool :=
  if TypeNames.big t then
    let i := bigInfo t
    i.atomic && i.vm && hasAtomicVMTree t
  else hasAtomicVMTree t

/-- Whether a type has an array of unknown length (`[]`), through
pointers, arrays, function types and atomic types. -/
partial def hasIncompleteArray : CType → Bool
  | .array e n => n matches .incomplete || hasIncompleteArray e.ty
  | .pointer q => hasIncompleteArray q.ty
  | .function f => hasIncompleteArray f.ret.ty || f.params.any (hasIncompleteArray ·.ty)
  | .atomic b _ _ => hasIncompleteArray b
  | _ => false

/-- Whether a parameter type is its own default argument promotion
(C11 6.5.2.2p6), as a parameter of a function also declared without a
prototype must be (6.7.6.3p15): conservatively, a pointer, a structure
or union, `double`, `long double`, or an integer type of at least the rank
of `int`. -/
def promotionFixed : CType → Bool
  | .pointer _ | .composite _ | .float .double | .float .longDouble | .complex .double => true
  | .complex .longDouble => true
  | .int .int | .int .uint | .int .long | .int .ulong | .int .llong | .int .ullong => true
  | .int .int128 | .int .uint128 => true
  | _ => false

/-- Whether a defined function is declared before its definition without a
prototype, `int f();`, rather than with its own (#226): GCC 14 drops the
`_Atomic` of an atomic pointer to a variably modified type in a parameter
from the composite type of a prototype and the definition (it gives
`int (**)[0]` for `int (*_Atomic *)[n]`), so that a later call with the
address of such an atomic pointer does not compile. The composite type of
a declaration without a prototype and the definition is the definition's
type (6.2.7p3). It is done when that declaration is compatible
(6.7.6.3p15: not variadic, every parameter of a type that the default
argument promotions leave unchanged), before C23 (where `()` is a
prototype), and only when nothing printed before the definition refers to
the function (`emitC`), so that no call is made through the declaration
without a prototype. -/
def unprototypedFwd (d : Dialect) (f : FunctionDecl) : Bool :=
  d.std != .c23 && f.type.prototyped && !f.type.variadic &&
  f.type.params.any (hasAtomicVM ·.ty) && f.type.params.all (promotionFixed ·.ty) &&
  -- (Only when the definition alone gives the function's type: the
  -- composite type with an earlier prototype may have more, `int (*)[3]`
  -- for the definition's `int (*)[n]`, or a length for a return type's
  -- `[]`, which the declaration without a prototype would lose.)
  !hasIncompleteArray f.type.ret.ty &&
  match f.body with
  | some b =>
    !b.knr && b.params.size == f.type.params.length &&
      (b.params.toList.zip f.type.params).all fun (p, q) => (Elab.eraseBounds p.var.type).ty.same q.ty
  | none => false

def functionDeclLine (f : FunctionDecl) (unproto : Bool := false) : M String := do
  let c ← read
  let cname := f.name
  let storage := if f.linkage == .internal then "static " else ""
  -- (An inline definition, and a declaration only that is `inline`, as
  -- another name of a symbol may be: `inline` on the declaration of a
  -- function defined here would make the definition inline.)
  let inl := if f.definition == .inlineOnly || (f.definition == .none && f.isInline) then "inline " else ""
  let attrs := (if f.noreturn then ["noreturn"] else []) ++ (if f.noinline then ["noinline"] else []) ++
    (if f.alwaysInline then ["always_inline"] else []) ++
    (match f.align with
     | some a => [s!"aligned({a})"]
     | none => []) ++ symAttrs f.attrs ++ aliasAttr f.attrs
  let ext := if needsC11Extension c (.function (printedFunType f)) then "__extension__ " else ""
  let ft := if unproto then .mk f.type.ret [] false false else printedFunType f
  -- A function declared with a qualified function type (`const FT f;`) is
  -- declared with it, `const __typeof__(int (int)) f;` (#384).
  let fq : Quals := { const := f.typeQuals.const, volatile := f.typeQuals.volatile }
  return ext ++ storage ++ inl ++ (← tyDeclM (.mk (.function ft) fq none) cname) ++
    asmLabel f.name f.symbol ++ attrList attrs ++ ";"

/-- The value of bound `b` of the type `t` of object `x`, as C computes
it from `x`'s type: `sizeof (D) / sizeof (*D)` for the dimension `D` it
bounds (`dimDesignator`, through null pointers). The element is `*D`, not
`D[0]`: when it is a variable length array, `sizeof` evaluates its
operand, and the subscript would be arithmetic on a null pointer (which
Clang's sanitizer reports), where `*D` only designates (#219 review). -/
partial def dimOf (t : CType) (b : String) (x : String) (arg? : Option (QualType → String) := none) :
    Option String :=
  (dimDesignator t b x arg?).map fun d => s!"sizeof {d} / sizeof (*{d})"
where
  /-- The dimension bound `b` is the length of, designated through null
  pointers only: `*(0 ? x : 0)` for `*x`, `*(0 ? *(0 ? x : 0) : 0)` for
  `**x`, `(*(*(0 ? x : 0)))` for `(*x)[0]` (through an array, its first
  element as `*D`, without a subscript). The elaborator does not
  evaluate such a `sizeof` operand (`Elab.trivialSizeofOperand`), so the
  output reads nothing that the original did not: not `x` itself, whose
  read `sizeof (*x)` would evaluate (decision 55, #219), nor a pointer `x`
  points to, which may not be valid (#182).
  With `arg?` (which prints an argument of a parameter type that is not a
  scalar, `(*(struct S *)0)`), the dimension is also found behind an
  atomic pointer, which is not read either, `*(0 ? x : 0)`, and behind a
  function type, through a call in the branch that is not evaluated,
  `*(0 ? (*x)(0) : 0)` (#217). -/
  dimDesignator (t : CType) (b : String) (x : String) (arg? : Option (QualType → String) := none) :
      Option String :=
    match t with
    | .pointer q =>
      dimDesignator q.ty b ("(*(0 ? " ++ x ++ " : 0))") arg?
    | .atomic (.pointer q) _ _ =>
      if arg?.isNone then none
      else dimDesignator q.ty b ("(*(0 ? " ++ x ++ " : 0))") arg?
    | .function (.mk ret ps _ proto) =>
      match arg? with
      | none => none
      | some arg =>
        let args := if !proto then [] else ps.map fun q => match q.ty with
          | .pointer _ | .int _ | .enum _ | .float _ | .complex _ | .atomic _ _ _ => "0"
          | _ => arg q
        dimDesignator ret.ty b (x ++ "(" ++ ", ".intercalate args ++ ")") arg?
    | .array e n =>
      if n == .variable b then some x
      else dimDesignator e.ty b ("(*" ++ x ++ ")") arg?
    | _ => none

/-- The array type with bound `b` in the type `t` of an object `x`, and
a designator of an lvalue of that type that reads nothing: `*(0 ? x : 0)`
through each pointer, `(*D)` through each array, which does no pointer
arithmetic (the elaborator
evaluates neither `__typeof__` operand, `Elab.VLA.nullDesignator`).
`none` behind a function type. -/
partial def sharedDesignator (t : CType) (b : String) (x : String) : Option (CType × String) :=
  match t with
  | .pointer q | .atomic (.pointer q) _ _ => sharedDesignator q.ty b ("(*(0 ? " ++ x ++ " : 0))")
  | .array e n =>
    if n == .variable b then some (t, x)
    else sharedDesignator e.ty b ("(*" ++ x ++ ")")
  | _ => none

/-- Whether objects of type `t` have size 0 (a GNU zero-length array, or
an empty structure): a dimension of an array of them cannot be computed
as `sizeof (D) / sizeof (D)[0]`. -/
partial def zeroSized (c : Ctx) : CType → Bool
  | .array _ (.fixed 0) => true
  | .array e _ => zeroSized c e.ty
  | t => (layoutOf c t).any (·.size == 0)

/-- The array type with bound `b` in `t`, when one is reached through
pointers and arrays only. -/
partial def arrayWithBound (t : CType) (b : String) : Option CType :=
  match t with
  | .pointer q | .atomic (.pointer q) _ _ => arrayWithBound q.ty b
  | .array e n => if n == .variable b then some t else arrayWithBound e.ty b
  | _ => none

/-- The qualifiers of the innermost element type of an array type. -/
partial def innerElemQuals : CType → Quals
  | .array e _ => match e.ty with
    | .array .. => innerElemQuals e.ty
    | _ => e.quals
  | _ => {}

/-- The array type `t` with `qs` added to its innermost element type (as
qualifying `__typeof__` of an array type does, C11 6.7.3p9). -/
partial def withInnerElemQuals (t : CType) (qs : Quals) : CType :=
  match t with
  | .array e n => match e.ty with
    | .array .. => .array (.mk (withInnerElemQuals e.ty qs) e.quals e.written) n
    | _ => .array (e.addQuals qs) n
  | t => t

/-- Where the type `t` of a parameter can be printed with `__typeof__` of
an operand of the variably modified type `x` (a `typeof` operand that the
entry evaluates, #207): the type reached through pointers and arrays that
is `x`, or `x` with qualifiers added to its elements (`const __typeof__
(*p) *q`), and those qualifiers. -/
partial def typeofSite (t x : CType) (depth : Nat := 0) : Option (CType × Quals × Nat) :=
  let qs := innerElemQuals t
  if t.same x then some (t, {}, depth)
  else if (match t with | .array .. => true | _ => false) && t.same (withInnerElemQuals x qs) then
    some (t, qs, depth)
  else match t with
    | .pointer q => typeofSite q.ty x (depth + 1)
    | .array e _ => typeofSite e.ty x (depth + 1)
    | _ => none

/-- The depth (in pointers and arrays, as `typeofSite` counts) of the
array type with bound `b` in `t` that `arrayWithBound` finds. -/
partial def boundDepth (t : CType) (b : String) (depth : Nat := 0) : Option Nat :=
  match t with
  | .pointer q | .atomic (.pointer q) _ _ => boundDepth q.ty b (depth + 1)
  | .array e n => if n == .variable b then some depth else boundDepth e.ty b (depth + 1)
  | _ => none

/-- Whether the array type with bound `b` in `t` (through pointers, atomic
pointers, arrays and function return types) has elements of size 0, whose
dimension `dimOf` cannot compute: `sizeof (D) / sizeof (D)[0]` is 0 / 0. -/
partial def zeroDim (c : Ctx) (t : CType) (b : String) : Bool :=
  match t with
  | .pointer q | .atomic (.pointer q) _ _ => zeroDim c q.ty b
  | .function (.mk r _ _ _) => zeroDim c r.ty b
  | .array e n => if n == .variable b then zeroSized c e.ty else zeroDim c e.ty b
  | _ => false

def isMainReturn (f : FunctionDecl) (s : Stmt) : Bool :=
  f.name == "main" && f.type.ret.ty == .int .int &&
    (match s with
     | .ret (some e) | .vlaExit _ (.ret (some e)) => (match e.node with
       | .intConst 0 => true
       | _ => false)
     | _ => false)

/-- A local initialised on entry from an incoming parameter, as elaborating
the output and printing it again does (so that the output is a fixed
point): its declaration, unless it has a `const` part, and its
initialisation, an assignment or (with a `const` part) the declaration
with its initialiser. -/
def entryInitParts (v : LocalVar) (e : Expr) : M (Array String × Array String) := do
  let c ← read
  let steps := #[InitStep.store #[] e]
  let atInit := hasConst c v.type && (initPlan c v.type steps false).isSome
  let d ← if atInit then pure #[] else pure #[← localDeclM v]
  let ls ← withReader (fun c => { c with
      declAtInit := if atInit then c.declAtInit.insert v.name else c.declAtInit,
      localVars := c.localVars.insert v.name v })
    (stmtLines "  " (.init v.name steps))
  return (d, ls)

def entryInit (v : LocalVar) (e : Expr) : M (Array String) := do
  let (d, ls) ← entryInitParts v e
  return d ++ ls

/-- Whether `declTypeName` prints the type name whose bounds a chain of
`vlaBoundExpr`s starting at `e` sets with every one of them: a cast to a
type with all of them, or a size whose dimensions have all of them. -/
partial def declTypeNameKeeps (e : Expr) : Bool :=
  let x := chainRest e
  let inType : List String := match x.node with
    | .conv _ _ _ _ _ => Elab.vmBounds x.ty.ty
    | .vlaSizeof t _ => Elab.vmBounds t.ty
    | _ => []
  (chainBounds e).all inType.contains

/-- Whether every conversion to a variably modified type in `e` (other
than lvalue conversions and decays) is the rest of a chain of
`vlaBoundExpr`s that sets every bound of its type, so that a declarator
prints it as a type name with the bounds' expressions: an implicit
conversion of another operand to such a type, `(int (*)[m (1)]) p != (int
(*)[m (2)]) p`, has no names for the bounds in a declarator. -/
def vmConvsCovered (e : Expr) : Bool :=
  let covered := foldE (fun (acc : Array Expr) y => match y.node with
      | .vlaBoundExpr .. =>
        let x := chainRest y
        if (Elab.vmBounds x.ty.ty).all (chainBounds y).contains then acc.push x else acc
      | _ => acc) (fun acc _ => acc) #[] e
  !foldE (fun acc y => acc || match y.node with
      | .conv .lvalue _ _ _ _ | .conv .arrayDecay _ _ _ _ | .conv .functionDecay _ _ _ _ => false
      | .conv _ _ _ _ _ => y.ty.ty.isVM && !covered.contains y
      | _ => false) (fun acc _ => acc) false e

/-- Whether a parameter's size expression can be printed in its
declarator with every evaluation it makes (`functionDef`): no statement
expression, compound literal or conversion to a variably modified type
other than to a type name whose bounds it sets (`(int (*)[(m (n))]) p`,
which the declarator prints with the bounds' expressions, as it does the
type names with bounds, `sizeof (int[(n)])`, #227). An operation with
the `fenvAccess` flag is printed as in the body, with its constants read
from `volatile` objects and, where its value is discarded, stored to one
(`fenvDeclSink`, #227); but not in the scope of a file-scope `FENV_ROUND
FE_TONEAREST` (`roundNearest`), where `FENV_ACCESS ON` cannot be printed
before the definition, for its declarators. -/
def declaratorSafe (c : Ctx) (lits : Std.HashSet String) (s : Stmt) (e : Expr) : Bool :=
  let own := Elab.VLA.boundsIn #[.expr e]
  !(c.fileRoundNearest && Elab.Fenv.anyFlagged #[s]) &&
  !foldE (fun acc x => acc || match x.node with
      -- (A compound literal that the declarator prints as a literal,
      -- `printableLits`, #510.)
      | .compoundLit n _ => !lits.contains n
      | .stmtExpr .. | .vaArg _ => true
      -- (The bounds of a type name, printed as that type name by
      -- `declTypeName`: every bound must be in the printed type, a cast's
      -- or the dimensions of a size, `sizeof (char[(n)][4])`, which has
      -- no bound behind a pointer, `sizeof (int (*[n++])[m++])`.)
      | .vlaBoundExpr .. => !(declTypeNameKeeps x)
      | .conv .lvalue _ _ _ _ | .conv .arrayDecay _ _ _ _ | .conv .functionDecay _ _ _ _ => false
      | .conv _ _ _ _ _ => x.ty.ty.isVM && !(Elab.vmBounds x.ty.ty).all own.contains
      | _ => false) (fun acc _ => acc) false e && vmConvsCovered e

/-- The printed name of the bound `outerBound` links to parameter `k`:
`__vla_bound_paramK`, or `__vla_bound_paramK_static`, which the elaborator
reads back as the link (`Elab.outerLinkName`). -/
def outerLinkName (k : Nat) (static : Bool) : String :=
  s!"__vla_bound_param{k}" ++ (if static then "_static" else "")

def functionDef (fi : Nat) (f : FunctionDecl) (b : FunctionBody) : M (Array String) := do
  let c ← read
  -- The variable outermost bounds of the parameters, which the body sets
  -- when they are not printed in the declarator, have names that the
  -- elaborator reads back as the link.
  let names := (List.range b.params.size).foldl (fun (m : Std.HashMap String String) k =>
      match (b.params[k]?.bind (·.outerBound) : Option OuterBound) with
      | some ⟨.variable bn, static⟩ => m.insert bn (outerLinkName k static)
      | _ => m) (c.n.fnLocals[fi]?.getD {})
  let mut vars : Std.HashMap String LocalVar := {}
  for p in b.params do vars := vars.insert p.var.name p.var
  for v in b.locals do vars := vars.insert v.name v
  -- The compound literals of `__sync_val_compare_and_swap` are not
  -- printed (`syncValCas?`), so not declared: those that nothing else
  -- refers to (the pattern's literal and its one read), whose storage
  -- nothing else can observe.
  let (pats, uses) := foldS (fun (acc : Array String × Std.HashMap String Nat) x =>
      let (pats, uses) := acc
      let bump (n : String) := uses.insert n (uses.getD n 0 + 1)
      match x.node with
      | .comma a b' => match syncValCas? a b' with
        | some (n, _) => (pats.push n, uses)
        | none => acc
      | .var (.local n) | .compoundLit n _ => (pats, bump n)
      | _ => acc) (fun acc _ => acc) (#[], {}) b.body
  let syncLits : Std.HashSet String :=
    pats.foldl (fun s n => if uses.getD n 0 == 2 then s.insert n else s) {}
  for n in syncLits do vars := vars.erase n
  let cn (n : String) : String := names.getD n (mangle n)
  -- Variably modified parameters: their bounds are set by the leading
  -- `vlaBound` statements of the body, from expressions printed in the
  -- declarators. A parameter whose bounds the body refers to is declared
  -- in the body, after them, from an incoming parameter, and the body sets
  -- its bounds from the incoming parameter's type (as C saved them).
  -- A K&R definition with a variably modified parameter is printed in K&R
  -- form, each parameter declared with its declared type (`int a[2][(n)];`),
  -- in the order of the entry's evaluations, which elaborates to the same
  -- parameters again: an incoming pointer to an incomplete array cannot
  -- keep the outermost bound (#216).
  let knrForm := Elab.knrForm b
  -- The compound literals that a declarator can print as literals, as
  -- written (#510): those `initPlan` prints, whose object nothing else
  -- names (a split read of a literal with a volatile part reads the rest
  -- of it by its name, which the body would then not declare).
  let named : Std.HashSet String := foldS (fun acc x => match x.node with
      | .var (.local n) => acc.insert n
      | _ => acc) (fun acc _ => acc) {} b.body
  let litsOK : Std.HashSet String := foldS (fun acc x => match x.node with
      | .compoundLit n steps =>
        if !named.contains n && (initPlan c x.ty steps true).isSome then acc.insert n else acc
      | _ => acc) (fun acc _ => acc) {} b.body
  let vmParam (p : Param) : Bool := p.var.type.ty.isVM && (!b.knr || knrForm)
  let topBody := match b.body with
    | .block _ ss => ss
    | s => #[s]
  -- The variable outermost bounds of the parameters (`Param.outerBound`)
  -- printed in their declarators, `int a[(n)]`, like the bounds of a
  -- variably modified parameter: those whose size the declarator prints
  -- with all its evaluations (`declaratorSafe`), and when that keeps the
  -- order of the entry's evaluations: no statement of the entry before it
  -- stays in the body (not even a declaration, which the output's own
  -- bounds have, so that printing the output again keeps them in the
  -- body). The others stay in the body, `__vla_bound_paramK = e;`, as the
  -- elaborator set them.
  -- The plan of the declarators, given the entry statements that the
  -- outermost bounds may be moved past (`transparent`): the `typeof`
  -- operands expected to be printed in declarators (below).
  let plan (transparent : Std.HashSet Nat) := Id.run do
    let hoisted : Std.HashSet String := Id.run do
      if b.knr && !knrForm then return {}
      let mut outers : Std.HashMap String Nat := {}
      let mut inner : Std.HashSet String := {}
      for h : k in [0:b.params.size] do
        let p := b.params[k]
        if p.var.type.ty.isVM then
          for bn in Elab.vmBounds p.var.type.ty do inner := inner.insert bn
        if let some { len := .variable bn, .. } := p.outerBound then outers := outers.insert bn k
      if outers.isEmpty then return {}
      -- The bounds the body (or a local's type) refers to.
      let viaType (acc : Std.HashSet String) (t : CType) := (Elab.vmBounds t).foldl (·.insert ·) acc
      let refs := foldS (fun acc x => match x.node with
          | .var (.local n) => acc.insert n
          | _ => viaType acc x.ty.ty) (fun acc _ => acc)
        (b.locals.foldl (fun acc v => viaType acc v.type.ty) {}) b.body
      let mut out : Std.HashSet String := {}
      for h : i in [0:topBody.size] do
        if transparent.contains i then continue
        match topBody[i] with
        | .vlaBound bn e =>
          if inner.contains bn then continue
          if outers.contains bn && !refs.contains bn && declaratorSafe c litsOK topBody[i] e then
            out := out.insert bn
            continue
        | _ => pure ()
        -- A statement before the others stays in the body.
        break
      return out
    let outerVar (p : Param) : Option String := match p.outerBound with
      | some { len := .variable bn, .. } => if hoisted.contains bn then some bn else none
      | _ => none
    let declLater (p : Param) : Bool := vmParam p || (outerVar p).isSome
    -- The order the parameters are declared in: in a prototype, theirs; in
    -- K&R form, that of the entry's statements setting their bounds (those
    -- without bounds, which evaluate nothing, first), so that the
    -- declarators set them in the same order (C11 6.9.1p9, 6.7.6.2p5). Of
    -- two sharing the first bound, the one whose bounds end first, then the
    -- one an entry statement refers to first (`__typeof__ (p[m()]) *q`
    -- shares `p`'s bound and evaluates `p[m()]`: `p` is declared first).
    let order : Array Nat := Id.run do
      if !knrForm then return (List.range b.params.size).toArray
      let mut firstAt : Std.HashMap String Nat := {}
      let mut lastAt := 0
      for h : i in [0:topBody.size] do
        if let .vlaBound bn _ := topBody[i] then
          if !firstAt.contains bn then firstAt := firstAt.insert bn i
          lastAt := i
      let mut firstRef : Std.HashMap String Nat := {}
      for h : i in [0:topBody.size] do
        if i > lastAt then break
        firstRef := foldS (fun (m : Std.HashMap String Nat) y => match y.node with
            | .var (.local n) => if m.contains n then m else m.insert n i
            | _ => m) (fun m _ => m) firstRef topBody[i]
      let refKey (k : Nat) : Nat := ((b.params[k]?).bind (firstRef[·.var.name]?)).getD topBody.size
      let key (k : Nat) : Nat × Nat := Id.run do
        let some p := b.params[k]? | return (0, 0)
        if !declLater p then return (0, 0)
        let bs : List String := (if vmParam p then Elab.vmBounds p.var.type.ty else []) ++ (outerVar p).toList
        let is : List Nat := bs.filterMap (firstAt[·]?)
        match is with
        | [] => return (0, 0)
        | i :: rest => return (rest.foldl min i + 1, rest.foldl max i + 1)
      return (List.range b.params.size).toArray.qsort fun x y =>
        let (a, a') := key x
        let (c, c') := key y
        a < c || (a == c && (a' < c' || (a' == c' && (refKey x < refKey y || (refKey x == refKey y && x < y)))))
    -- The position of each parameter in `order`.
    let pos : Std.HashMap Nat Nat := (List.range order.size).foldl (fun m i =>
      match order[i]? with
      | some k => m.insert k i
      | none => m) {}
    let posOf (k : Nat) : Nat := pos.getD k k
    let mut owner : Std.HashMap String Nat := {}
    for k in order do
      let some p := b.params[k]? | continue
      -- (A bound that a later parameter's type shares, `__typeof__ (*p) *q`,
      -- is the earlier parameter's, #164.)
      if vmParam p then
        for bn in Elab.vmBounds p.var.type.ty do
          if !owner.contains bn then owner := owner.insert bn k
      if let some bn := outerVar p then
        if !owner.contains bn then owner := owner.insert bn k
    let mut entry : Std.HashMap String (Nat × Expr) := {}
    -- Bounds set from a parameter's dimension (`sizeof (*(0 ? p : 0)) /
    -- sizeof (*(*(0 ? p : 0)))`, as printed below), by their parameter bound.
    let mut quotient : Std.HashMap String String := {}
    let mut skip : Std.HashSet Nat := {}
    for h : i in [0:topBody.size] do
      match topBody[i] with
      | .vlaBound bn e =>
        if owner.contains bn then
          entry := entry.insert bn (i, e); skip := skip.insert i
        else if let some pb := Elab.VLA.dimQuotient e then
          if owner.contains pb then
            quotient := quotient.insert bn pb; skip := skip.insert i
      | _ => pure ()
    -- The evaluations of `typeof` operands of variably modified type among
    -- the parameters' bounds (`(void) (*p);` for `__typeof__ (*p) *q`), by
    -- the parameter whose declarator prints them as `__typeof__` of the
    -- operand, so that it is evaluated where the original evaluated it, after
    -- the bounds of the earlier parameters and before those of the later
    -- ones (#207): an evaluation that comes after the last such bound is
    -- in the right place in the body. Only the simple cases: one operand
    -- per parameter, whose type is a node of the parameter's type that no
    -- shared bound's `__typeof__` encloses (`tyDecl` prints the outermost
    -- match), that refers to earlier parameters only, and whose evaluation a
    -- declarator keeps (`declaratorSafe`: no type name with bounds, which
    -- would set new ones). From the first evaluation that is not such a
    -- case on, the evaluations stay in the body, as before, so that their
    -- order is kept.
    let outerBounds : Std.HashSet String := b.params.foldl (fun acc p => match p.outerBound with
        | some { len := .variable bn, .. } => acc.insert bn
        | _ => acc) {}
    let typeofEvals : Std.HashMap Nat (Nat × Expr × CType × Quals) := Id.run do
      let np := order.size
      -- Per position in `order`: the first and last entry statement setting
      -- a bound its parameter owns.
      let mut ownMin : Array (Option Nat) := Array.replicate np none
      let mut ownMax : Array (Option Nat) := Array.replicate np none
      let mut lastBound := 0
      for (bn, (i, _)) in entry.toList do
        if let some k := owner[bn]? then
          let q := posOf k
          -- (Read before the update, so that the arrays stay unshared.)
          let lo := (ownMin[q]?.join.map (min i ·)).getD i
          let hi := (ownMax[q]?.join.map (max i ·)).getD i
          ownMin := ownMin.set! q (some lo)
          ownMax := ownMax.set! q (some hi)
          lastBound := max lastBound i
      -- The positions a statement at `i` may go to are `(L, U]`: `U` the
      -- first whose parameter sets a bound after `i`, `L` the last setting
      -- one before it. Both only grow with `i`: computed by two pointers
      -- over the positions sorted by their last and first bounds.
      let byMax := ((List.range np).filterMap fun q => (ownMax[q]?.join).map (·, q)).toArray.qsort
        (fun a b => a.1 < b.1)
      let byMin := ((List.range np).filterMap fun q => (ownMin[q]?.join).map (·, q)).toArray.qsort
        (fun a b => a.1 < b.1)
      -- Suffix minima of positions over `byMax`, prefix maxima over `byMin`.
      let mut sufMin : Array Nat := Array.replicate (byMax.size + 1) np
      for h : r in [0:byMax.size] do
        let a := byMax.size - 1 - r
        let v := min (sufMin[a + 1]?.getD np) (byMax[a]?.map (·.2) |>.getD np)
        sufMin := sufMin.set! a v
      let mut preMax : Array Int := #[-1]
      for (_, q) in byMin do
        let v := max (preMax.back?.getD (-1)) q
        preMax := preMax.push v
      let params : Std.HashMap String Nat := (List.range b.params.size).foldl (fun m k =>
        match b.params[k]? with
        | some p => m.insert p.var.name k
        | none => m) {}
      let mut out : Std.HashMap Nat (Nat × Expr × CType × Quals) := {}
      let mut minJ := 0
      let mut pa := 0
      let mut pc := 0
      for h : i in [0:topBody.size] do
        if i ≥ lastBound then break
        if skip.contains i then continue
        let st := topBody[i]
        let some x := (match st with
          | .expr e => match e.node with
            | .conv .toVoid x _ _ _ =>
              -- (The operand, under its lvalue conversion or decay, `boundStmts`.)
              some (match x.node with
                | .conv .lvalue y _ _ _ | .conv .arrayDecay y _ _ _ => y
                | _ => x)
            | _ => none
          | _ => none) | break
        -- (As `declaratorSafe`, but the operand's own reads of variably
        -- modified objects, lvalue conversions and decays, are fine, and so
        -- are type names with bounds, which the declarator prints with their
        -- size expressions, `sizeof (int[(n)])`, and so the casts to them,
        -- `(int (*)[(m (n))]) p`, when the operand sets every bound of the
        -- cast's type (#207): a cast to a type with another bound, which
        -- would be printed by its size expression, would set a new one.)
        let ownBounds := Elab.VLA.boundsIn #[.expr x]
        let bad := foldE (fun acc y => acc || match y.node with
            | .compoundLit n _ => !litsOK.contains n
            | .stmtExpr .. | .vaArg _ => true
            | .conv .lvalue _ _ _ _ | .conv .arrayDecay _ _ _ _ | .conv .functionDecay _ _ _ _ => false
            | .conv _ _ _ _ _ => y.ty.ty.isVM && !(Elab.vmBounds y.ty.ty).all ownBounds.contains
            | .vlaBoundExpr .. => !(declTypeNameKeeps y)
            | _ => false) (fun acc _ => acc) false x || !vmConvsCovered x
        if !x.ty.ty.isVM || bad || (c.fileRoundNearest && Elab.Fenv.anyFlagged #[st]) then break
        -- (An operand that sets bounds of its own stays in the body when an
        -- outermost bound after it does, so that their order is kept: the
        -- operand would be evaluated in a declarator before it.)
        if !ownBounds.isEmpty && (topBody.extract (i + 1) topBody.size).any (fun st => match st with
            | .vlaBound bn _ => outerBounds.contains bn && !hoisted.contains bn
            | _ => false) then break
        while h : pa < byMax.size do
          if byMax[pa].1 ≤ i then pa := pa + 1 else break
        while h : pc < byMin.size do
          if byMin[pc].1 < i then pc := pc + 1 else break
        let U := sufMin[pa]?.getD np
        let L := preMax[pc]?.getD (-1)
        -- The parameters the operand refers to.
        let refs := foldE (fun (acc : Array Nat) y => match y.node with
            | .var (.local n) => match params[n]? with
              | some k => acc.push (posOf k)
              | none => acc
            | _ => acc) (fun acc _ => acc) #[] x
        let mut site := none
        let mut q := max minJ (L + 1).toNat
        while q ≤ U && q < np do
          let j := order[q]!
          let some p := b.params[j]? | break
          -- (A parameter whose outermost bound the operand sets, and whose
          -- declared type is the operand's, `__typeof__ (*(int (*)[n++]) p)
          -- a`, #227: printed so, when its pointer is not qualified.)
          let outerSite := !declLater p && refs.all (· < q) && match p.outerBound, p.var.type, x.ty.ty with
            | some { len := .variable bn, static := false }, .mk (.pointer e) pq _, .array e' (.variable bn') =>
              bn == bn' && pq.printed == Quals.none && e.ty.same e'.ty && e.quals.printed == e'.quals.printed &&
                (Elab.VLA.boundsIn #[.expr x]).contains bn
            | _, _, _ => false
          -- (Nor, for the outermost bound, one the rest of the body refers
          -- to, which it would no longer declare. A parameter with a bound
          -- of elements of size 0, which a split parameter's body could not
          -- recompute, is not split, `zeroShared`, #207.)
          let elsewhere := (Elab.vmBounds x.ty.ty).any fun bn =>
            (List.range topBody.size).any fun i' => i' != i && (topBody[i']?.any fun st =>
              foldS (fun acc y => acc || (match y.node with
                | .var (.local n) => n == bn
                | _ => (Elab.vmBounds y.ty.ty).contains bn)) (fun acc _ => acc) false st)
          if outerSite then
            if !elsewhere && !(b.locals.any fun v => (Elab.vmBounds v.type.ty).any (Elab.vmBounds x.ty.ty).contains) then
              site := some (q, j, x.ty.ty, Quals.none)
          else if declLater p && refs.all (· < q) then
            if let some (t, qs, d) := typeofSite p.var.type.ty x.ty.ty then
              -- (No `__typeof__` of a shared bound outside it, nor behind a
              -- function type, where the whole type is printed so.)
              let enclosed := (Elab.vmBounds p.var.type.ty).any fun bn =>
                owner[bn]? != some j && ((boundDepth p.var.type.ty bn).all (· < d))
              if !enclosed then site := some (q, j, t, qs)
          if site.isSome then break
          q := q + 1
        let some (sq, j, t, qs) := site | break
        out := out.insert j (i, x, t, qs)
        minJ := sq + 1
      return out
    return (hoisted, order, owner, entry, quotient, skip, typeofEvals)
  -- A `typeof` operand that sets a bound of a later parameter's type, when
  -- an outermost bound comes after it (`__typeof__ (*(int (*)[m (1)]) p)
  -- a[m (2)]`, #207): the bound can be printed in its declarator only if
  -- the operand is too, as it comes first. So the operands of the shape
  -- that `typeofEvals` moves are first taken as moved; if one of those
  -- before a moved outermost bound is not, the plan without them is used.
  let cands : Std.HashSet Nat := (List.range topBody.size).foldl (fun acc i =>
      match topBody[i]? with
      | some (Stmt.expr e) => match e.node with
        | .conv .toVoid x _ _ _ =>
          if x.ty.ty.isVM || (match x.node with
              | .conv .lvalue y _ _ _ | .conv .arrayDecay y _ _ _ => y.ty.ty.isVM
              | _ => false) then acc.insert i else acc
        | _ => acc
      | _ => acc) {}
  let (hoisted, order, owner, entry, quotient, skip, typeofEvals) := Id.run do
    let p0 := plan {}
    if cands.isEmpty then return p0
    let p1 := plan cands
    let (h1, _, _, entry1, _, _, ev1) := p1
    let at1 : Std.HashSet Nat := ev1.fold (fun acc _ x => acc.insert x.1) {}
    let lastMoved := h1.fold (fun m bn => match entry1[bn]? with
      | some (i, _) => max m (i + 1)
      | none => m) 0
    if (cands.toList.all fun i => i ≥ lastMoved || at1.contains i) then return p1
    return p0
  let outerVar (p : Param) : Option String := match p.outerBound with
    | some { len := .variable bn, .. } => if hoisted.contains bn then some bn else none
    | _ => none
  let declLater (p : Param) : Bool := vmParam p || (outerVar p).isSome
  let pos : Std.HashMap Nat Nat := (List.range order.size).foldl (fun m i =>
    match order[i]? with
    | some k => m.insert k i
    | none => m) {}
  let posOf (k : Nat) : Nat := pos.getD k k
  let evalAt : Std.HashSet Nat := typeofEvals.fold (fun acc _ x => acc.insert x.1) {}
  let referenced : Std.HashSet String :=
    if owner.isEmpty then {} else
    let viaType (acc : Std.HashSet String) (t : CType) :=
      (Elab.vmBounds t).foldl (·.insert ·) acc
    let acc := b.locals.foldl (fun acc v => viaType acc v.type.ty) {}
    let fe (acc : Std.HashSet String) (e : Expr) := match e.node with
      | .var (.local n) => acc.insert n
      | .conv .lvalue _ _ _ _ | .conv .arrayDecay _ _ _ _ | .conv .functionDecay _ _ _ _ | .conv .toVoid _ _ _ _ => acc
      | .conv _ _ _ _ _ | .compoundLit _ _ | .vaArg _ => viaType acc e.ty.ty
      | _ => acc
    let rec go (acc : Std.HashSet String) (i : Nat) (fuel : Nat) : Std.HashSet String :=
      match fuel with
      | 0 => acc
      | fuel + 1 =>
        if h : i < topBody.size then
          -- (Not the `typeof` operands the declarators print.)
          go (if skip.contains i || evalAt.contains i then acc else foldS fe (fun acc _ => acc) acc topBody[i])
            (i + 1) fuel
        else acc
    go acc 0 topBody.size
  -- A parameter with a bound the body refers to over elements of size 0
  -- is not split: the body could not recompute it
  -- from an incoming parameter's type (their dimensions are 0 / 0), and no
  -- object of the function's can hold them from the declarator, which sets
  -- them, to the body (#207, Codex review). They are used only through
  -- types and sizes, so the body refers to them through the parameter's
  -- own type: a type with one is printed as `__typeof__` of a designator of
  -- the parameter's dimension through null pointers (`sharedDesignator`,
  -- `__typeof__ (*(0 ? q : 0))`), and a size `b * s` as `sizeof` of it
  -- (`Ctx.sizeOfBound`); neither reads anything. Only when every read in
  -- the body of each of its bounds that it refers to is such a size (its
  -- other bounds are then referred to so too).
  let bodyReads : Std.HashMap String (Nat × Nat) := Id.run do
    let mut m : Std.HashMap String (Nat × Nat) := {}
    for h : i in [0:topBody.size] do
      if skip.contains i || evalAt.contains i then continue
      m := foldS (fun (m : Std.HashMap String (Nat × Nat)) x => match x.node with
          | .var (.local n) => let (r, s) := m.getD n (0, 0); m.insert n (r + 1, s)
          | .arith .mul _ (.mk (.conv .lvalue (.mk (.var (.local n)) _ _ _) _ _ _) _ _ _) _ _ =>
            let (r, s) := m.getD n (0, 0); m.insert n (r, s + 1)
          | _ => m) (fun m _ => m) m topBody[i]
    return m
  let zeroShared (k : Nat) : List (String × CType × String) := match b.params[k]? with
    | some p => Id.run do
      if !vmParam p then return []
      let bs := (Elab.vmBounds p.var.type.ty).filter referenced.contains
      if bs.isEmpty then return []
      if !bs.any (zeroDim c p.var.type.ty) then return []
      let mut out := []
      for bn in bs do
        let (r, sz) := bodyReads.getD bn (0, 0)
        if r != sz then return []
        let some (t, d) := sharedDesignator p.var.type.ty bn (cn p.var.name) | return []
        out := out ++ [(bn, t, d)]
      return out
    | none => []
  let split (k : Nat) : Bool := match b.params[k]? with
    | some p => vmParam p && (Elab.vmBounds p.var.type.ty).any referenced.contains && (zeroShared k).isEmpty
    | none => false
  let (bodyTypeofs, bodySizes) := (List.range b.params.size).foldl (fun (ts, ss) k =>
      (zeroShared k).foldl (fun (ts, (ss : Std.HashMap String String)) (bn, t, d) =>
        ((t, s!"__typeof__ ({d})") :: ts, ss.insert bn d)) (ts, ss))
    (([] : List (CType × String)), ({} : Std.HashMap String String))
  -- An argument of a call that is not evaluated, in a dimension behind a
  -- function type (`dimOf`): an lvalue through a null pointer.
  let nullArg (q : QualType) : String := s!"(*({typeName c (.ofType (.pointer q))})0)"
  let printedName (k : Nat) : String := match b.params[k]? with
    | some p => if split k then cn s!"{p.var.name}#in" else cn p.var.name
    | none => ""
  let mut ps : Array String := #[]
  -- A K&R parameter whose type changes: the declared parameter is a local
  -- initialised (not assigned, since it may be `const`) from the incoming one.
  let mut conv : Array (LocalVar × Expr) := #[]
  -- Those of variably modified type, declared after the bounds are set.
  let mut vmConv : Array (LocalVar × Expr) := #[]
  let mut alignTypedefs := ""
  for p in b.params do
    if b.knr && !knrForm && knrConverted p then
      let inName := s!"{p.var.name}#in"
      let inc := Elab.knrIncoming p
      ps := ps.push ((← tyDeclM inc (cn inName)))
      let x := (p.var,
        -- (An atomic incoming parameter is read by an atomic load, and the
        -- conversion is to the declared type's value type, as elaborating
        -- the output gives them; `Normal.bodyLines` lists them so.)
        let inV := mkE (.var (.local inName)) inc .lvalue
        let rd := if inc.ty.isAtomic then mkE (.atomicLoad inV .seqCst false) inc.valueType
          else mkE (.conv .lvalue inV false false []) inc.unqual
        mkE (.conv .cast rd true p.fenvAccess [])
          (if p.var.type.ty.isAtomic then p.var.type.valueType else p.var.type.unqual))
      if p.var.type.ty.isVM then vmConv := vmConv.push x else conv := conv.push x
    else if declLater p then
      ps := ps.push ""
    else if p.var.align > naturalAlign c p.var.type.ty then
      -- A parameter of an aligned type (`Quals.align`): a parameter takes
      -- no `aligned`, so it is declared with a typedef that has it.
      let t := s!"__lcf_param_align_{f.name}_{ps.size}"
      alignTypedefs := alignTypedefs ++
        s!"{castExt c p.var.type.ty}typedef {(← tyDeclM (if b.knr && !knrForm then p.incoming else p.var.type) t)} __attribute__((aligned({p.var.align})));\n"
      ps := ps.push s!"{t} {cn p.var.name}"
    else
      ps := ps.push (← paramDeclM p (if b.knr && !knrForm && !Elab.knrQualifiedArray p then p.incoming else p.var.type)
        (cn p.var.name) (fixedOuter p))
  let storage := if f.linkage == .internal then "static " else ""
  let inl := if f.isInline then "inline " else ""
  let cname := f.name
  let lastParam := if b.params.isEmpty then "" else printedName (b.params.size - 1)
  -- The compound literals of the parameters' bounds are printed as
  -- literals, as written (#510; those `litsOK` has): those of the bounds
  -- and `typeof` operands the declarators print (`skip`, `evalAt`: `int
  -- (*a)[(int){n}]`, of a K&R definition or of a prototype's, `int
  -- a[(int){n}]`, `declaratorSafe`), as the declarator comes before the body that would
  -- declare them (their statements left in the body, of a split
  -- parameter, set the bounds from the incoming parameter's type,
  -- `replace`, without them); and those of the outermost bounds the body
  -- sets (`__vla_bound_param1 = (int){n};` for `int a[(int){n}]`), as
  -- the entry of the elaborated output sets the bound only with the
  -- objects it makes itself (`Check.entryBounds`), so that the link to
  -- the parameter is kept.
  let outerBs : Std.HashSet String := b.params.foldl (fun acc p => match p.outerBound with
      | some { len := .variable bn, .. } => acc.insert bn
      | _ => acc) {}
  let litsOf (acc : Std.HashSet String) (st : Stmt) : Std.HashSet String :=
    foldS (fun acc x => match x.node with
      | .compoundLit n _ => if litsOK.contains n then acc.insert n else acc
      | _ => acc) (fun acc _ => acc) acc st
  let declLits : Std.HashSet String := (List.range topBody.size).foldl (fun acc i => match topBody[i]? with
      | some st => if skip.contains i || evalAt.contains i || (match st with
          | .vlaBound bn _ => outerBs.contains bn
          | _ => false) then litsOf acc st else acc
      | none => acc) {}
  let declAtInit := declLits.fold (·.insert ·) (declaredAtInit c vars b.body)
  let inlineOnly := f.definition == .inlineOnly
  -- The lifted block-scope statics an inline definition refers to.
  let refs := foldS (fun acc e => match e.node with
      | .var (.global s _) => acc.insert s
      | _ => acc) (fun acc _ => acc) ({} : Std.HashSet String) b.body
  -- An inline definition prints the lifted statics it refers to, and
  -- those their initialisers refer to (`static const _Bool b = (_Bool)&a;`
  -- needs `a`), which may not be at file scope (6.7.4p3). With file-scope
  -- asm, the lifted block-scope statics are printed in their function, as
  -- inline definitions print them: GCC outputs a block-scope static at the
  -- end of the translation unit (at -O0), not where a file-scope
  -- declaration would put it (`fileScopeOrder`). Those it refers to first.
  let ownsLabelStatics := c.labelOwner.fold (fun b _ i => b || i == fi) false
  let lifted := if !inlineOnly && c.p.fileAsms.isEmpty && !ownsLabelStatics then #[] else Id.run do
      let inBlock := blockObjects c.p.globals
      let mut byName : Std.HashMap String GlobalVar := {}
      for g in c.p.globals do
        if g.linkage == .none && (if inlineOnly then !blockStatic g else !inBlock.contains g.symbol) then
          byName := byName.insert g.symbol g
      let mut out : Array GlobalVar := #[]
      let mut done : Std.HashSet String := {}
      -- Depth-first, deps before users; `(symbol, expanded)`.
      let mut stack : Array (String × Bool) :=
        (c.p.globals.filter fun g => refs.contains g.symbol ||
          (!inlineOnly && (c.staticOwner[g.symbol]? == some fi || c.labelOwner[g.symbol]? == some fi))).reverse.map
            (·.symbol, false)
      let mut fuel := 4 * c.p.globals.size + stack.size + 1
      while h : 0 < stack.size do
        if fuel == 0 then break
        fuel := fuel - 1
        let (sym, expanded) := stack[stack.size - 1]
        stack := stack.pop
        if done.contains sym then continue
        let some g := byName[sym]? | continue
        if expanded then
          done := done.insert sym; out := out.push g
        else
          stack := stack.push (sym, true)
          for r in initGlobals g do
            if !done.contains r && byName.contains r then stack := stack.push (r, false)
      return out
  -- (Without operations with the `fenvAccess` flag, the body is printed
  -- without the pragma's state; `Ctx.fenvFn`.)
  let fenvFn := c.fenvFn && (Elab.Fenv.anyFlagged #[b.body] || b.params.any (·.fenvAccess))
  withReader (fun c => { c with locals := names, localVars := vars, lastParam, declAtInit, inlineOnly, fenvFn, syncLits }) do
    let c ← read
    let (locals, body) := match b.body with
      | .block ls ss => (ls, ss)
      | s => (#[], #[s])
    -- The declarators of variably modified parameters: their own bounds
    -- are their expressions, those of earlier parameters their dimensions.
    let mut subst := c.locals
    let mut sizes : Std.HashMap String String := {}
    let mut ps := ps
    -- Lines declaring parameters in the body, each after the statement
    -- (by index in `topBody`) setting the last of its bounds, or (`none`)
    -- after all those of the split parameters.
    let mut inBody : Array (Option Nat × String) := #[]
    let mut lastEntry := 0
    let mut dropped : Std.HashSet Nat := {}
    let mut droppedBounds : Std.HashSet String := {}
    let mut replace : Std.HashMap String String := {}
    -- The statements printed in place of a dropped one (`typeofEvals`).
    let mut recompute : Std.HashMap Nat (Array Stmt) := {}
    for k in order do
      let some p := b.params[k]? | continue
      -- A parameter whose outermost bound a `typeof` operand sets, printed
      -- as `__typeof__` of the operand (`typeofEvals`, #227).
      if !declLater p then
        if let some (i, x, _, _) := typeofEvals[k]? then
          let xs ← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top x)
          ps := ps.set! k s!"__typeof__ ({xs}) {printedName k}"
          dropped := dropped.insert i
          for nb in Elab.VLA.boundsIn #[.expr x] do droppedBounds := droppedBounds.insert nb
        continue
      -- Its own bounds: those it shares with an earlier parameter are
      -- printed as that parameter's dimension (`subst`), and set by its
      -- declarator.
      let bs := (Elab.vmBounds p.var.type.ty).filter (owner[·]? == some k)
      -- The outermost bound, in the declarator (`hoisted`).
      let mut len := fixedOuter p
      if let some bo := outerVar p then
        if let some (i, e) := entry[bo]? then
          if owner[bo]? == some k && !referenced.contains bo then
            len := some ("(" ++ (← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top e)) ++ ")")
            dropped := dropped.insert i
            droppedBounds := droppedBounds.insert bo
            for nb in Elab.VLA.boundsIn #[.expr e] do droppedBounds := droppedBounds.insert nb
      -- (The texts of its own bounds, for its declarator only.)
      let mut own : Array (String × String) := #[]
      for bn in bs do
        if let some (_, e) := entry[bn]? then
          own := own.push (bn, "(" ++ (← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top e)) ++ ")")
      -- The bounds it shares with an earlier parameter (`__typeof__ (*p)
      -- *q`): the array type with the bound, when the earlier parameter's
      -- type has the same one, as `__typeof__` of a designator of it, so
      -- that the bound is shared again (#164). Otherwise the bound is
      -- printed as the earlier parameter's dimension (`subst`), or, where
      -- it has none that can be computed (behind a function type, or of
      -- elements of size 0), as its size expression again.
      let mut typeofs : List (CType × String) := []
      -- (The `typeof` operands this declarator evaluates, #207, which
      -- take precedence.)
      let mut evalTypeofs : List (CType × String) := []
      let mut evalBounds : Std.HashMap String Nat := {}
      for (i, x, t, qs) in (typeofEvals[k]?).toList do
        for nb in Elab.VLA.boundsIn #[.expr x] do evalBounds := evalBounds.insert nb i
        let xs ← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top x)
        let qw := " ".intercalate (qualWords qs)
        evalTypeofs := evalTypeofs ++ [(t, (if qw.isEmpty then "" else qw ++ " ") ++ s!"__typeof__ ({xs})")]
        dropped := dropped.insert i
        -- (The bounds of type names in it, which the declarator prints as
        -- those type names; but not, for a split parameter, those of its
        -- type, which the body sets from the incoming one's, below.)
        let keep := if split k then Elab.vmBounds p.var.type.ty else []
        for nb in Elab.VLA.boundsIn #[.expr x] do
          if !keep.contains nb then droppedBounds := droppedBounds.insert nb
      let inTyQuals := if split k then { p.var.type.quals with volatile := false } else p.var.type.quals
      for bn in Elab.vmBounds p.var.type.ty do
        let some k' := owner[bn]? | continue
        if k' == k then continue
        let some p' := b.params[k']? | continue
        match sharedDesignator p'.var.type.ty bn (printedName k'), arrayWithBound p.var.type.ty bn with
        | some (t', d), some t =>
          let zero := match t' with
            | .array e _ => zeroSized c e.ty
            | _ => false
          if t.same t' then typeofs := (t, s!"__typeof__ ({d})") :: typeofs
          else if !subst.contains bn || zero then
            if let some (_, e) := entry[bn]? then
              own := own.push (bn, "(" ++ (← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top e)) ++ ")")
        | _, _ =>
          -- (The earlier parameter's whole type, `__typeof__ (p) q` for
          -- `int (*(*p)(void))[n]`, which the elaborator does not evaluate.)
          let inQ := if split k' then { p'.var.type.quals with volatile := false } else p'.var.type.quals
          if p.var.type.ty.same p'.var.type.ty && inTyQuals == inQ then
            typeofs := (p.var.type.ty, s!"__typeof__ ({printedName k'})") :: typeofs
          else if !subst.contains bn then
            if let some (_, e) := entry[bn]? then
              own := own.push (bn, "(" ++ (← withReader (fun c => { c with locals := subst, sizeOfBound := sizes, inDecl := true }) (top e)) ++ ")")
      -- A split parameter's incoming copy is not volatile (the body's
      -- `sizeof (*(0 ? a_in : 0))`, which sets its bounds, reads nothing
      -- either way, #141, #219); the parameter itself, declared in the
      -- body, is.
      let inTy := if split k then
          match p.var.type with | .mk t q w => QualType.mk t { q with volatile := false } w
        else p.var.type
      -- (The declarator names only the bounds of its type: a map of those,
      -- rather than `subst` itself, which giving to the declarator would
      -- share, so that each later insertion copied it, #207 review.)
      let mut declLocals : Std.HashMap String String := {}
      for bn in Elab.vmBounds p.var.type.ty do
        match (own.find? (·.1 == bn)).map (·.2) <|> subst[bn]? with
        | some x => declLocals := declLocals.insert bn x
        | none => pure ()
      ps := ps.set! k (← withReader (fun c => { c with locals := declLocals, typeofs := evalTypeofs ++ typeofs })
        (paramDeclM p inTy (printedName k) len))
      for bn in bs do
        if let some d := dimOf.dimDesignator p.var.type.ty bn (printedName k) then
          sizes := sizes.insert bn d
        if let some x := dimOf p.var.type.ty bn (printedName k) then
          subst := subst.insert bn ("(" ++ x ++ ")")
        -- (A split parameter's bounds are recomputed behind a function
        -- type or an atomic pointer too, #217.)
        -- (Not of elements of size 0: the body evaluates the size
        -- expression again, as for a bound no dimension gives, #217
        -- review.)
        if split k && !zeroDim c p.var.type.ty bn then
          if let some x := dimOf p.var.type.ty bn (printedName k) (some nullArg) then
            replace := replace.insert bn x
        if let some (i, _) := entry[bn]? then
          if split k then lastEntry := max lastEntry (i + 1)
          else
            dropped := dropped.insert i
            droppedBounds := droppedBounds.insert bn
        else if split k && replace.contains bn then
          -- A bound that a `typeof` operand its declarator prints sets
          -- (`__typeof__ (*(int (*)[(m (n))]) p) *q`, #207): the body sets
          -- it from the incoming parameter's type (`replace`), as for the
          -- others, where the operand was evaluated.
          if let some i := evalBounds[bn]? then
            recompute := recompute.insert i ((recompute.getD i #[]).push (.vlaBound bn (mkE (.intConst 0) (.ofType (.int .ulong)) .rvalue)))
            lastEntry := max lastEntry (i + 1)
        -- The bounds of type names in the size expression, which the
        -- declarator prints as those type names.
        if let some (_, e) := entry[bn]? then
          for nb in Elab.VLA.boundsIn #[.expr e] do droppedBounds := droppedBounds.insert nb
      if split k then
        -- In the declarators of later parameters, the parameter is the
        -- incoming one; a volatile one is read through a volatile lvalue,
        -- so that the access stays volatile (`Normal.simp` reads it back
        -- as the parameter).
        let pin := printedName k
        subst := subst.insert p.var.name
          (if p.var.type.quals.volatile then s!"(*(__typeof__ ({pin}) volatile *)&{pin})" else pin)
        let inc := mkE (.var (.local s!"{p.var.name}#in")) p.var.type .lvalue
        -- (An atomic one is read by an atomic load, and converted to the
        -- value type, as elaborating the output gives it, #217.)
        let rd := if p.var.type.ty.isAtomic then mkE (.atomicLoad inc .seqCst false) p.var.type.valueType
          else mkE (.conv .lvalue inc false false []) p.var.type.unqual
        let tgt := if p.var.type.ty.isAtomic then p.var.type.valueType else p.var.type.unqual
        inBody := inBody ++ (← entryInit p.var (mkE (.conv .cast rd true false []) tgt)).map (none, ·)
    -- K&R parameters of variably modified type: after the statements
    -- setting their bounds, and before those of later parameters' bounds,
    -- which may read them.
    for (v, e) in vmConv do
      let bs := Elab.vmBounds v.type.ty
      let mut own : Option Nat := none
      for h : i in [0:topBody.size] do
        if let .vlaBound bn _ := topBody[i] then
          if bs.contains bn then own := some (max i (own.getD 0))
      inBody := inBody ++ (← entryInit v e).map (own, ·)
    for (bn, pb) in quotient.toList do
      if let some k := owner[pb]? then
        if let some p := b.params[k]? then
          if !zeroDim c p.var.type.ty pb then
            if let some x := dimOf p.var.type.ty pb (printedName k) (some nullArg) then replace := replace.insert bn x
    let plist := if ps.isEmpty && !f.type.variadic then "void"
      else ", ".intercalate (ps.toList ++ (if f.type.variadic then ["..."] else []))
    let ext := if needsC11Extension c (.function f.type) then "__extension__ " else ""
    -- (In K&R form, the identifiers, then the declarations in `order`.)
    let plist := if knrForm then ", ".intercalate ((List.range b.params.size).map printedName) else plist
    let knrList := if knrForm then String.join (order.toList.map fun k => ps.getD k "" ++ "; ") else ""
    let head := alignTypedefs ++ ext ++ storage ++ inl ++ (← tyDeclM f.type.ret (cname ++ "(" ++ plist ++ ")")) ++ " " ++ knrList
    let locals := locals.filter fun n => !droppedBounds.contains n
    let mut body' : Array Stmt := #[]
    let mut lastKept := 0
    -- Per statement, the number of statements kept up to it.
    let mut keptTo : Array Nat := #[]
    for h : i in [0:body.size] do
      if !dropped.contains i then body' := body'.push body[i]
      else body' := body' ++ recompute.getD i #[]
      keptTo := keptTo.push body'.size
      if i < lastEntry then lastKept := body'.size
    lastEntry := lastKept
    let body := body'
    let body := match body.back? with
      | some (.vlaFree _) => body.pop
      | _ => body
    let body := match body.back? with
      | some s => if isMainReturn f s then body.pop else body
      | none => body
    -- Printed as elaborating the output and printing it again does: the
    -- declared parameter is a local declared at the start of the body and
    -- assigned (or, if it has a `const` part, declared with its
    -- initialiser) first, so that the output is a fixed point.
    let mut knrDecls := #[]
    let mut knrInits := #[]
    for (v, e) in conv do
      let (d, ls) ← entryInitParts v e
      knrDecls := knrDecls ++ d
      knrInits := knrInits ++ ls
    modify fun s => { s with localStatics := #[] }
    let mut statics := #[]
    for g in lifted do
      -- Their string literals are printed as literals, as in an inline
      -- definition: GCC outputs those with the static, at the end.
      if let (_, some d) ← withReader ({ · with inlineOnly := true }) (globalLines g) then
        statics := statics.push d
      modify fun s => if inlineOnly then { s with moved := s.moved.insert g.symbol }
        else { s with inFunction := s.inFunction.insert g.symbol }
    -- A bound with side effects is evaluated once, in the declarator; the
    -- body reads it from the parameter's type.
    -- `#pragma STDC FENV_ACCESS`: the state of the parameters' size
    -- expressions (the statements of the function's entry, `skip`) is set
    -- by a pragma at file scope before the definition, and reset after it;
    -- that of the body, if it differs, by a pragma at its start. Without
    -- evidence in the entry, the file's pragma takes the body's state.
    -- (The `typeof` operands the declarators print, `dropped`, are the
    -- entry's too.)
    let entrySs := (List.range topBody.size).toArray.filterMap fun i =>
      if skip.contains i || dropped.contains i then topBody[i]? else none
    let bodySs := (List.range topBody.size).toArray.filterMap fun i =>
      if skip.contains i || dropped.contains i then none else topBody[i]?
    -- (Off throughout without operations with the flag: `Ctx.fenvFn`.)
    let bodyEv := fenvFn && Elab.Fenv.scopeState false bodySs
    -- (A K&R parameter's conversion with the flag is in the entry's scope,
    -- printed as the first statements of the body.)
    -- (Not in the scope of a file-scope `FENV_ROUND FE_TONEAREST`, where
    -- `FENV_ACCESS ON` may not be printed: there the body's own pragma,
    -- after its `FENV_ROUND FE_DYNAMIC`, sets its state.)
    let topOn := if !fenvFn || c.fileRoundNearest then false else if b.params.any (·.fenvAccess) then true
      else if Elab.Fenv.scopeState false entrySs == Elab.Fenv.scopeState true entrySs
      then Elab.Fenv.scopeState false entrySs else bodyEv
    let bodyOn := fenvFn && Elab.Fenv.scopeState topOn bodySs
    -- (Objects of the body, in an inline definition, are not shared.)
    modify fun s => { s with fenvLocalConsts := {} }
    let ls ← withReader (fun c =>
        { c with boundText := replace, fenvOn := topOn, typeofs := bodyTypeofs, sizeOfBound := bodySizes }) do
      blockLines "" locals body knrDecls knrInits (after := inBody.map fun (o, l) =>
        ((match o with | some i => keptTo.getD i lastEntry | none => lastEntry) - 1, l)) (state := some bodyOn)
    let pre := (statics ++ (← get).localStatics).map ("  " ++ ·)
    -- (After the body's pragma, which comes before any declaration.)
    let at0 := 1 + leadingStdcLines body + (if bodyOn != topOn then 1 else 0)
    let ls := if (inlineOnly || !pre.isEmpty) && at0 ≤ ls.size then ls.extract 0 at0 ++ pre ++ ls.extract at0 ls.size else ls
    let out := attach head ls
    -- A definition with operations in the scope of `#pragma STDC
    -- FENV_ACCESS ON` (docs/AST.md, *The floating-point environment*) is
    -- compiled by GCC, which ignores the pragma, with `-frounding-math` and
    -- without optimisation (which would move and remove operations across
    -- calls of `fesetround` and `fetestexcept`).
    if !fenvFn then return out
    let (on, off) := if topOn then (#["#pragma STDC FENV_ACCESS ON"], #["#pragma STDC FENV_ACCESS OFF"]) else (#[], #[])
    return #["#pragma " ++ fenvGccPragmas[0]!, "#pragma " ++ fenvGccPragmas[1]!] ++ on ++ out ++
      off ++ #["#pragma " ++ fenvGccPragmas[2]!]

/-! ## Composites and enums -/

/-- The attributes printed on a member. -/
structure MemberAttrs where
  packed : Bool := false
  aligned : Option Nat := none
  deriving Inhabited

def MemberAttrs.list (a : MemberAttrs) : List String :=
  (if a.packed then ["packed"] else []) ++
  (match a.aligned with
   | some n => [s!"aligned({n})"]
   | none => [])

def memberSpec (c : Ctx) (m : Member) : Layout.FieldSpec :=
  let (size, al) := match layoutOf c m.type.ty with
    | some l => (l.size, l.align)
    | none => (0, naturalAlign c m.type.ty)
  { size, natAlign := max al 1, bitWidth := m.bitField.map (·.width), named := m.name.isSome,
    flexible := m.type.ty matches .array _ .incomplete }

def memberStart (m : Member) : Nat :=
  match m.bitField with
  | some bf => 8 * bf.unitOffset + bf.bitPos
  | none => 8 * m.offset

/-- The member attributes (`packed`, `aligned`) that make the layout
algorithm place every member where the composite table says, with the
alignment the table gives it, and the alignment attribute of the composite
(1 for none). The table records neither attribute, so they are searched
for: for each member the first of no attribute, then `packed`, each with no
`aligned` and then `aligned(1)`, `aligned(2)`, ..., that gives the member's
start and alignment (`Member.align`). `aligned(1)` matters on a bit-field:
it starts it on a byte boundary. -/
def inferAlignments (c : Ctx) (comp : Composite) : Array MemberAttrs × Nat := Id.run do
  let mut attrs : Array MemberAttrs := #[]
  let mut specs : Array Layout.FieldSpec := #[]
  let mut pos := 0
  for m in comp.members do
    let base := memberSpec c m
    let actual := memberStart m
    let places (f : Layout.FieldSpec) : Bool :=
      comp.isUnion || Layout.placeField (f.isPacked comp.packed) pos f == actual
    let aligns : List (Bool × Nat) := (false, 1) :: (List.range 29).map fun k => (true, 2 ^ k)
    let packs := if comp.packed then [false] else [false, true]
    let cands := packs.flatMap fun pk => aligns.map fun (g, a) =>
      { base with packed := pk, alignGiven := g, explicitAlign := a }
    let chosen := match cands.find? (fun f => places f && f.effAlign (f.isPacked comp.packed) == m.align) with
      | some f => f
      | none => (cands.find? places).getD base
    attrs := attrs.push
      { packed := chosen.packed,
        aligned := if chosen.alignGiven && (chosen.explicitAlign > 1 || m.bitField.isSome)
          then some chosen.explicitAlign else none }
    specs := specs.push chosen
    if !comp.isUnion then pos := actual + chosen.bits
  let al := Layout.compositeAlign { isUnion := comp.isUnion, packed := comp.packed, fields := specs.toList }
  return (attrs, if al < comp.align then comp.align else 1)

def compAttrs (c : Ctx) (comp : Composite) : String × Array MemberAttrs :=
  let (attrs, ca) := inferAlignments c comp
  -- The alignment of a typedef-aligned composite goes on the typedef.
  let ca := if typedefAligned comp then 1 else ca
  let as := (if comp.packed then ["packed"] else []) ++ (if ca > 1 then [s!"aligned({ca})"] else []) ++
    (if comp.transparentUnion then ["transparent_union"] else []) ++
    (if comp.mayAlias then ["may_alias"] else [])
  (if as.isEmpty then "" else "__attribute__((" ++ ", ".intercalate as ++ ")) ", attrs)

/-- The lines of the body of a composite: `{`, members, `}`. -/
partial def compBody (id : CompositeId) (ind : String) : M (Array String) := do
  let c ← read
  let comp := c.p.composites[id]!
  let (_, aligns) := compAttrs c comp
  let ind2 := ind ++ "  "
  let mut out : Array String := #["{"]
  for h : i in [0:comp.members.size] do
    let m := comp.members[i]
    let al := attrList (aligns[i]?.getD {}).list
    match m.bitField, m.name with
    | some bf, n =>
      out := out.push (ind2 ++ (← tyDeclM m.type (n.getD "")) ++ s!" : {bf.width}" ++ al ++ ";")
    | none, some n => out := out.push (ind2 ++ (← extForM m.type) ++ (← tyDeclM m.type n) ++ al ++ ";")
    | none, none =>
      match m.type.ty with
      | .composite sub =>
        let sc := c.p.composites[sub]!
        let (attrs, _) := compAttrs c sc
        let qs := " ".intercalate (qualWords m.type.quals)
        let ext := if sc.members.isEmpty then "__extension__ " else c11Ext c
        let head := ext ++ (if qs.isEmpty then "" else qs ++ " ") ++ compKeyword c sub ++ " " ++ attrs
        let body ← compBody sub ind2
        out := out.push (ind2 ++ head ++ body[0]!) ++ (body.extract 1 body.size).pop
        out := out.push (body.back! ++ al ++ ";")
      | _ => out := out.push (ind2 ++ (← tyDeclM m.type "") ++ al ++ ";")
  return out.push (ind ++ "}")

/-- The `offsetof` paths and offsets of the ordinary members, through
anonymous members. -/
partial def ordinaryMembers (c : Ctx) (id : CompositeId) (base : Nat) : Array (String × Nat) := Id.run do
  let comp := c.p.composites[id]!
  let mut out := #[]
  for m in comp.members do
    match m.bitField, m.name with
    | some _, _ => pure ()
    | none, some n => out := out.push (n, base + m.offset)
    | none, none =>
      if let .composite sub := m.type.ty then out := out ++ ordinaryMembers c sub (base + m.offset)
  return out

/-- `typedefRefs` of a type of more than `TypeNames.limit` nodes as a tree:
a node that prints as one met before (`TypeNames.samePrint`, among those
with its hash, `TypeNames.Info.classHex`) is not walked again. -/
partial def typedefRefsBig (c : Ctx) (t : QualType) : Array CompositeId := Id.run do
  if !c.p.composites.any typedefAligned then return #[]
  let mut S : Squash (TypeNames.Memo .c) := default
  let mut P : Squash (TypeNames.PMemo false) := default
  let mut seen : Std.HashMap String (Array (CType × Quals)) := {}
  let mut stack : List (CType × Quals) := [(t.ty, t.quals.printed)]
  let mut out := #[]
  while true do
    match stack with
    | [] => break
    | (x, qs) :: rest =>
      stack := rest
      let (S', i) := TypeNames.query S x qs
      S := S'
      -- (A node that prints as one met before names the same composites;
      -- one with the same hash may not, `TypeNames.samePrint`.)
      let h := i.1.classHex
      let reps := seen.getD h #[]
      let mut met := false
      for (y, yq) in reps do
        let (P', r) := TypeNames.samePrint P y yq x qs
        P := P'
        if r.1 then met := true; break
      if met then continue
      seen := seen.insert h (reps.push (x, qs))
      match x with
      | .composite d => if (c.p.composites[d]?.map typedefAligned).getD false then out := out.push d
      | x => stack := TypeNames.kids x qs ++ stack
  return out

/-- The typedef-aligned composites a type names (through pointers, arrays
and function types), whose typedefs must be declared before it. -/
partial def typedefRefs (c : Ctx) (t : QualType) : Array CompositeId :=
  if TypeNames.big t.ty then typedefRefsBig c t else
  match t.ty with
  | .pointer q | .array q _ => typedefRefs c q
  | .function (.mk r ps _ _) => ps.foldl (fun a q => a ++ typedefRefs c q) (typedefRefs c r)
  | .composite d =>
    if (c.p.composites[d]?.map typedefAligned).getD false then #[d] else #[]
  | _ => #[]

/-- The composites a composite contains by value, and the typedef-aligned
ones it names. -/
partial def byValueDeps (c : Ctx) (id : CompositeId) : Array CompositeId := Id.run do
  let comp := c.p.composites[id]!
  let mut out := #[]
  for m in comp.members do
    out := out ++ typedefRefs c m.type
    let rec strip (t : CType) : CType := match t with
      | .array e _ => strip e.ty
      | t => t
    if let .composite d := strip m.type.ty then
      if c.n.inlineComp[d]! then out := out ++ byValueDeps c d
      else out := out.push d
  return out

/-- The definitions of the composites, in dependency order, each with its
static assertions. -/
partial def compositeDefs : M (Array (Array String)) := do
  let c ← read
  let n := c.p.composites.size
  let mut done : Array Bool := Array.replicate n false
  let mut order : Array CompositeId := #[]
  -- The composites with a tag in the output first, in the order of the
  -- table (and of their forward declarations), then those named by a
  -- typedef: elaborating the output creates the latter at their
  -- definitions, after every forward declaration, so this order is the
  -- output's own (a fixed point).
  let roots := (List.range n).filter (fun i => i != 0 && ((c.n.compTypedef[i]?).getD "").isEmpty) ++
    (List.range n).filter (fun i => i != 0 && !((c.n.compTypedef[i]?).getD "").isEmpty)
  for root in roots do
    if c.n.inlineComp[root]! || done[root]! then continue
    -- Iterative depth-first search, post-order.
    let mut stack : Array (CompositeId × Bool) := #[(root, false)]
    while 0 < stack.size do
      let (x, expanded) := stack.back!
      stack := stack.pop
      if done[x]! then continue
      if expanded then
        done := done.set! x true
        order := order.push x
      else
        stack := stack.push (x, true)
        for d in (byValueDeps c x).reverse do
          if d != 0 && !done[d]! then stack := stack.push (d, false)
  let mut defs := #[]
  for id in order do
    let comp := c.p.composites[id]!
    if !comp.complete then continue
    let mut out := #[]
    let (attrs, _) := compAttrs c comp
    let kw := compKeyword c id
    let tag := c.n.compTag[id]!
    let body ← compBody id ""
    -- An empty member list is a GNU extension.
    let ext := if comp.members.isEmpty then "__extension__ " else ""
    let td := (c.n.compTypedef[id]?).getD ""
    if td.isEmpty then
      out := out.push (ext ++ kw ++ " " ++ attrs ++ tag ++ " " ++ body[0]!) ++ (body.extract 1 body.size).pop
      out := out.push "};"
    else
      out := out.push (ext ++ "typedef " ++ kw ++ " " ++ attrs ++ body[0]!) ++ (body.extract 1 body.size).pop
      out := out.push s!"} {td} __attribute__((aligned({comp.align})));"
    let ty := if td.isEmpty then kw ++ " " ++ tag else td
    out := out.push s!"{c11Ext c}_Static_assert(sizeof({ty}) == {comp.size}, \"size of {ty}\");"
    out := out.push s!"{c11Ext c}_Static_assert(_Alignof({ty}) == {comp.align}, \"alignment of {ty}\");"
    for (path, off) in ordinaryMembers c id 0 do
      out := out.push s!"{c11Ext c}_Static_assert(__builtin_offsetof({ty}, {path}) == {off}, \"offset of {ty}.{unKeywordName path}\");"
    defs := defs.push out
  return defs

def enumDefs (c : Ctx) : Array String := Id.run do
  let mut out := #[]
  for h : i in [0:c.p.enums.size] do
    let e := c.p.enums[i]
    let tag := c.n.enumTag[i]!
    let fixed := if e.fixedUnderlying then " : " ++ intKindName e.compatible else ""
    if !e.complete || e.enumerators.isEmpty then
      out := out.push s!"enum {tag}{fixed};"
      continue
    let names := c.n.enumerators[i]!
    let items := (List.range e.enumerators.size).map fun j =>
      let (_, v) := e.enumerators[j]!
      let k := if e.constantsHaveEnumType then e.compatible else .int
      s!"{names[j]!} = {(intLit c.t k v).1}"
    -- A packed enum (GNU) has a compatible type narrower than `int`.
    let packed := !e.fixedUnderlying && (c.t.intLayout e.compatible).size < (c.t.intLayout .int).size
    let pk := if packed then "__attribute__((packed)) " else ""
    -- Constants outside `int` (without a fixed type) are a GNU extension
    -- before C23 (C11 6.7.2.2p2): after `__extension__`, in every dialect,
    -- so that the output elaborates without the diagnostic that the
    -- original, in a system header, did not have.
    let ext := if !e.fixedUnderlying && e.constantsHaveEnumType then "__extension__ " else ""
    out := out.push s!"{ext}enum {pk}{tag}{fixed} \{ {", ".intercalate items} };"
    let size := (c.t.intLayout e.compatible).size
    let sg := if c.t.isSigned e.compatible then 1 else 0
    out := out.push s!"{c11Ext c}_Static_assert(sizeof(enum {tag}) == {size}, \"size of enum {tag}\");"
    out := out.push s!"{c11Ext c}_Static_assert((((enum {tag})(-1)) < 0) == {sg}, \"signedness of enum {tag}\");"
  return out

/-! ## Names -/

/-- Whether the output may print a builtin, or a call of one, under the
name `n` (`builtin`, and the atomic operations): a name in the namespaces
of GCC's builtins (#477). A declaration the output prints under such a
name would hide the builtin where the original did not (a local declared
after the builtin's use in its block, or one named like a builtin the
output prints on its own, such as the `__builtin_memcpy` of an
initialisation), so the output names it otherwise (`builtinSafe`), and an
object or function with linkage keeps its symbol by an `__asm__` label
(`renameBuiltinSpelt`). -/
def builtinSpelt (n : String) : Bool :=
  n.startsWith "__builtin_" || n.startsWith "__sync_" || n.startsWith "__atomic_" ||
    n.startsWith "__c11_atomic_"

/-- The name the output gives a declaration named `n` (`builtinSpelt`). -/
def builtinSafe (n : String) : String := if builtinSpelt n then "__lcf" ++ n else n

def computeNames (t : Target) (p : Program) : Names := Id.run do
  let mut file : Std.HashSet String := {}
  for g in p.globals do
    if g.linkage != .none then file := file.insert g.name
  for f in p.functions do file := file.insert f.name
  -- The symbols (`__asm__` labels) too: a generated object named like one
  -- would define the symbol twice.
  for g in p.globals do
    if g.linkage != .none then file := file.insert g.symbol
  for f in p.functions do file := file.insert f.symbol
  let mut all := file
  for f in p.functions do
    if let some b := f.body then
      for q in b.params do all := all.insert q.var.name
      for v in b.locals do all := all.insert v.name
  let vaTag := pick [all] "__lcf_va_tag"
  file := file.insert vaTag
  all := all.insert vaTag
  let noprotoTag := pick [all] "__lcf_noproto"
  file := file.insert noprotoTag
  all := all.insert noprotoTag
  let noprotoFn := pick [all] "__lcf_noproto_fn"
  file := file.insert noprotoFn
  all := all.insert noprotoFn
  -- A reference by symbol prints the name of the first declaration with
  -- that symbol (two names with one `__asm__` label denote one object).
  let mut sym : Std.HashMap String String := {}
  for g in p.globals do
    if g.linkage != .none && !sym.contains g.symbol then sym := sym.insert g.symbol g.name
  for f in p.functions do
    if !sym.contains f.symbol then sym := sym.insert f.symbol f.name
  for s in p.strings do
    let n := pick [all] (mangle s.symbol)
    all := all.insert n; file := file.insert n
    sym := sym.insert s.symbol n
  for g in p.globals do
    if g.linkage == .none then
      -- A lifted object is named after its source name (`x.3` is `x`, or
      -- `x_1`, ... when taken), without numeric suffixes, so that printing
      -- the elaboration of the output again gives the same names.
      let base := match g.symbol.splitOn "." with
        | b :: _ :: _ => if b.isEmpty then mangle g.symbol else b
        | _ => mangle g.symbol
      let n := pick [all] (builtinSafe (stripNumSuffixes (mangle base)))
      all := all.insert n; file := file.insert n
      sym := sym.insert g.symbol n
  let mut enumerators : Array (Array String) := #[]
  for e in p.enums do
    let mut ns := #[]
    for (n, _) in e.enumerators do
      let m := if !file.contains n && !builtinSpelt n then n else pick [all] (builtinSafe n)
      file := file.insert m; all := all.insert m
      ns := ns.push m
    enumerators := enumerators.push ns
  -- Tags: the first composite or enum with a tag keeps it.
  let mut inlineComp := Array.replicate p.composites.size false
  for comp in p.composites do
    for m in comp.members do
      if m.name.isNone && m.bitField.isNone then
        if let .composite d := m.type.ty then
          if (p.composites[d]?.bind (·.tag)).isNone then inlineComp := inlineComp.set! d true
  -- The structure an earlier `--emit=c` output defined to spell GCC's
  -- types of widths (`bitsTypeName`), which only `typeof` operands name, is
  -- not printed: this output defines its own under the same tag.
  for h : i in [0:p.composites.size] do
    if (p.composites[i].tag.any (·.startsWith "__lcf_bits")) then inlineComp := inlineComp.set! i true
  let mut origTags : Std.HashSet String := {}
  for comp in p.composites do
    if let some t := comp.tag then
      if !t.startsWith "__lcf_bits" then origTags := origTags.insert t
  for e in p.enums do
    if let some t := e.tag then origTags := origTags.insert t
  -- An untagged file-scope composite or enum is tagged after a hash of its
  -- contents, so that a compatible one in another translation unit (from a
  -- shared header, or under another typedef name) gets the same tag in its
  -- output, and the two stay compatible (C11 6.2.7p1).
  let anonComp (i : Nat) (comp : Composite) : String :=
    if comp.inFunction then "__lcf_anon"
    else "__lcf_anon_" ++ Str.fnv1aHex (Link.compositeKey p i)
  let anonEnum (e : EnumInfo) : String :=
    if e.inFunction then "__lcf_anon"
    else "__lcf_anon_" ++ Str.fnv1aHex (Link.enumKey e)
  let mut assigned : Std.HashSet String := {}
  let mut compTag : Array String := #[]
  for h : i in [0:p.composites.size] do
    let comp := p.composites[i]
    if i == 0 || inlineComp[i]! then compTag := compTag.push ""; continue
    let t := match comp.tag with
      | some t => if assigned.contains t then pick [origTags, assigned] t else t
      | none => pick [origTags, assigned] (anonComp i comp)
    assigned := assigned.insert t
    compTag := compTag.push t
  let mut enumTag : Array String := #[]
  for h : i in [0:p.enums.size] do
    let e := p.enums[i]
    let t := match e.tag with
      | some t => if assigned.contains t then pick [origTags, assigned] t else t
      | none => pick [origTags, assigned] (anonEnum e)
    assigned := assigned.insert t
    enumTag := enumTag.push t
  -- The typedefs of typedef-aligned composites are ordinary identifiers.
  let mut compTypedef : Array String := #[]
  for comp in p.composites do
    if typedefAligned comp then
      let t := pick [all] "__lcf_aligned"
      all := all.insert t; file := file.insert t
      compTypedef := compTypedef.push t
    else compTypedef := compTypedef.push ""
  -- The typedefs of atomic types with the composite's own alignment, which
  -- the output forms before the composite's definition, as the original
  -- did (`atomicTypedefs`).
  let mut compAtomic : Array String := #[]
  for h : i in [0:p.composites.size] do
    let comp := p.composites[i]
    if i == 0 || inlineComp[i]! || !compTypedef[i]!.isEmpty || !comp.complete ||
        t.atomicAlign comp.size comp.align == comp.align then
      compAtomic := compAtomic.push ""
    else
      -- A base whose four typedef names (`atomicTypedefName`) are free.
      let mut n := pick [all] ("__lcf_atomic_" ++ compTag[i]!)
      for _ in [0:all.size + 1] do
        if [(true, false), (false, true), (true, true)].all (fun (a, b) => !all.contains (atomicTypedefName n a b)) then
          break
        n := pick [all] (n ++ "_")
      for (a, b) in [(false, false), (true, false), (false, true), (true, true)] do
        all := all.insert (atomicTypedefName n a b); file := file.insert (atomicTypedefName n a b)
      compAtomic := compAtomic.push n
  -- Locals: a local keeps its name unless it is not an identifier or a
  -- file-scope name would be hidden by it.
  let mut fnLocals : Array (Std.HashMap String String) := #[]
  for f in p.functions do
    let mut m : Std.HashMap String String := {}
    if let some b := f.body then
      let mut orig : Std.HashSet String := {}
      for q in b.params do orig := orig.insert q.var.name
      for v in b.locals do orig := orig.insert v.name
      let mut taken : Std.HashSet String := {}
      let vars := b.params.map (·.var) ++ b.locals
      for v in vars do
        let n := if isIdent v.name && !file.contains v.name && !builtinSpelt v.name then v.name
          else pick [file, orig, taken] (mangle (builtinSafe v.name))
        taken := taken.insert n
        m := m.insert v.name n
      for q in b.params do
        if !b.knr && q.var.type.ty.isVM then
          let n := pick [file, orig, taken] (mangle q.var.name ++ "_in")
          taken := taken.insert n
          m := m.insert s!"{q.var.name}#in" n
      if b.knr then
        for q in b.params do
          if knrConverted q then
            let n := pick [file, orig, taken] (mangle q.var.name ++ "_in")
            taken := taken.insert n
            m := m.insert s!"{q.var.name}#in" n
      for n in taken do all := all.insert n
    fnLocals := fnLocals.push m
  let bitsTag := pick [origTags, assigned] "__lcf_bits"
  return { compTag, compTypedef, compAtomic, inlineComp, enumTag, enumerators, sym, fnLocals, vaTag,
           noprotoTag, noprotoFn, bitsTag, used := all }

/-! ## The program -/

mutual
/-- The string literals referenced with a `const` element type (`__func__`). -/
partial def constStringsE (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
  match e.node with
  | .stringLit s =>
    match e.ty.ty with
    | .array el _ => if el.quals.const then acc.insert s else acc
    | _ => acc
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .sizeofType .. | .alignofType ..
  | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ =>
    constStringsE acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    constStringsE (constStringsE acc a) b
  | .cond x a b | .vmPtrAdd x a b _ | .vmPtrDiff x a b | .vmPtrCompoundAssign x a b _ =>
    constStringsE (constStringsE (constStringsE acc x) a) b
  | .call f args _ _ => args.foldl constStringsE (constStringsE acc f)
  | .builtin _ args _ _ => args.foldl constStringsE acc
  | .compoundLit _ steps => steps.foldl constStringsI acc
  | .stmtExpr _ body v =>
    let acc := body.foldl constStringsS acc
    match v with
    | some v => constStringsE acc v
    | none => acc
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .atomicLoad x _ _ => constStringsE acc x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    constStringsE (constStringsE acc a) b
  | .atomicCompareExchange a b d .. => constStringsE (constStringsE (constStringsE acc a) b) d

partial def constStringsI (acc : Std.HashSet String) : InitStep → Std.HashSet String
  | .store _ v => constStringsE acc v
  | _ => acc

partial def constStringsS (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .expr e => constStringsE acc e
  | .init _ steps => steps.foldl constStringsI acc
  | .block _ body => body.foldl constStringsS acc
  | .ite c t e => constStringsS (constStringsS (constStringsE acc c) t) e
  | .while c b | .doWhile b c => constStringsS (constStringsE acc c) b
  | .for c st b _ =>
    let acc := match c with
      | some c => constStringsE acc c
      | none => acc
    let acc := match st with
      | some c => constStringsE acc c
      | none => acc
    constStringsS acc b
  | .switch e b => constStringsS (constStringsE acc e) b
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => constStringsS acc s
  | .ret (some e) | .computedGoto e | .vlaBound _ e | .vlaAlloc _ e _ => constStringsE acc e
  | .asm _ outs ins => ins.foldl constStringsE (outs.foldl constStringsE acc)
  | _ => acc

partial def constStringsSI (acc : Std.HashSet String) : StaticInit → Std.HashSet String
  | .scalar e => constStringsE acc e
  | .array es | .struct es => es.foldl constStringsSI acc
  | .union _ v => constStringsSI acc v
  | _ => acc
end

/-- The string literals as objects: their element type, `const` when some
reference to them is (as for `__func__`). -/
def stringGlobals (c : Ctx) (moved : Std.HashSet String) : Array GlobalVar :=
  -- The strings referred to other than as literals: from bodies other than
  -- inline definitions, from the initialisers of objects at file scope, and
  -- those C has no literal for.
  -- (`foldE` and `foldS` apply `strNode` to every node.)
  let strNode (acc : Std.HashSet String) (e : Expr) := match e.node with
      | .stringLit s => acc.insert s
      | _ => acc
  let strs (acc : Std.HashSet String) (e : Expr) := foldE strNode (fun acc _ => acc) acc e
  let rec siStrs (acc : Std.HashSet String) : StaticInit → Std.HashSet String
    | .scalar e => strs acc e
    | .array es | .struct es => es.attach.foldl (fun a ⟨x, _⟩ => siStrs a x) acc
    | .union _ v => siStrs acc v
    | _ => acc
  let needed := if c.literalStrings then {} else c.p.functions.foldl (fun acc f => match f.body with
      | some b => if f.definition == .inlineOnly then acc
        else foldS strNode (fun acc _ => acc) acc b.body
      | none => acc) ({} : Std.HashSet String)
  let needed := if c.literalStrings then needed else c.p.globals.foldl (fun acc g => match g.init with
      | some gi => if moved.contains g.symbol then acc else siStrs acc gi.typed
      | none => acc) needed
  let needed := c.p.strings.foldl (fun acc s =>
    if (stringLiteral c.t c.dialect s).isNone then acc.insert s.symbol else acc) needed
  let consts := c.p.functions.foldl (fun acc f => match f.body with
      | some b => constStringsS acc b.body
      | none => acc) ({} : Std.HashSet String)
  let consts := c.p.globals.foldl (fun acc g => match g.init with
      | some gi => constStringsSI acc gi.typed
      | none => acc) consts
  (c.p.strings.filter (needed.contains ·.symbol)).map fun s =>
    let isConst := consts.contains s.symbol
    let elem : QualType := .mk (.int s.elem) { const := isConst } none
    let ty : QualType := .ofType (.array elem (.fixed s.units.size))
    let n := c.n.sym.getD s.symbol (mangle s.symbol)
    { name := n, symbol := n, type := ty, linkage := .internal, status := .definition,
      threadLocal := false, align := staticAlign c ty.ty,
      init := some { typed := .string s.units, flat := #[] }, loc := default }

/-- The generic `libatomic` functions are named like GCC's generic
builtins, which take other arguments: a declaration of one is printed
under another name, with an `__asm__` label that keeps its symbol. -/
def libatomicNames : List String :=
  ["__atomic_load", "__atomic_store", "__atomic_exchange", "__atomic_compare_exchange",
   "__atomic_is_lock_free"]

def renameLibatomic (p : Program) : Program :=
  { p with functions := p.functions.map fun f =>
      if f.name == f.symbol && libatomicNames.contains f.name && f.definition matches .none then
        { f with name := "__lcf" ++ f.name }
      else f }

/-- The program's objects with linkage and its functions named like a
builtin (`builtinSpelt`, #477), the other names of symbols among them
(`sharedGlobals`, `sharedFunctions`, already merged into the entries), are
printed under another name, `__lcfn` for `n` or, when that is a name of the
program, the first of `__lcfn_1`, `__lcfn_2`, ... that is not (`pick`),
with an `__asm__` label that keeps their symbol: also a declaration with
external linkage that follows a call of the builtin (`void f(unsigned v) {
__builtin_popcount(v); } long __builtin_popcount(unsigned);`), which the
output declares before it, and which would make GCC call the symbol
`__builtin_popcount` there (the generic `libatomic` functions are already
renamed, `renameLibatomic`). The objects whose labels a renamed function
owns (`GlobalVar.labelOwner`) follow it. Also the renaming, from the old
name to the new, for the references through another name of a symbol
(`VarRef.global _ (some n)`). -/
def renameBuiltinSpelt (p : Program) : Program × Std.HashMap String String := Id.run do
  let mut used : Std.HashSet String := {}
  for f in p.functions do used := (used.insert f.name).insert f.symbol
  for g in p.globals do
    if g.linkage != .none then used := (used.insert g.name).insert g.symbol
  let mut m : Std.HashMap String String := {}
  let olds := (p.functions.map (·.name)) ++ ((p.globals.filter (·.linkage != .none)).map (·.name))
  for n in olds do
    if builtinSpelt n && !m.contains n then
      let n' := pick [used] ("__lcf" ++ n)
      used := used.insert n'
      m := m.insert n n'
  let re (n : String) : String := m.getD n n
  return ({ p with
    functions := p.functions.map fun f => { f with name := re f.name }
    globals := p.globals.map fun g =>
      let g := if g.linkage != .none then { g with name := re g.name } else g
      { g with labelOwner := g.labelOwner.map re } }, m)

/-- The file-scope declarations and definitions of a program with
file-scope `asm`, after the function declarations. `objects` are the
objects printed at file scope, the first `nHoisted` those the output
creates, which refer to no other object: the first `nStrings` of those
the string literals (`strSyms` gives their symbols in the program by
name), then the all-zero object and the character array initialisers;
`lines` their declarations and definitions (`globalLines`), `topFwd` the
first declaration of an object defined with a section, without it. `defs`
are the function definitions, `fnPlacing` their declarations with a
section, `fnHoisted` the objects the output creates that each uses (with
file-scope asm the output creates only the string literals C has no
literal for: `Ctx.literalStrings`).

GCC (at `-O0`) outputs the function definitions, the objects and the
file-scope `asm` in source order, an object or function where `outputLoc`
says, a file-scope compound literal just before the object whose
initialiser it is in, a string literal before the first function or object
that uses it, and a block-scope static at the end (`functionDef` prints
those in their functions, with file-scope `asm`). A file-scope `asm` runs
in the section the output before it leaves. So the output keeps that
order:

- the `asm` before the first definition; then the `extern` declarations of
  the external objects other than the thread-local definitions, without a
  section (GCC outputs an object at its first declaration with one);
- the definitions, the `asm`, the program's objects and the declarations
  with a section of functions defined later, by position. At its position
  an object is defined, when that is its definition, or else declared as
  GCC outputs it there: `static T x;` (internal or no linkage) or `T x;`,
  tentative definitions, or `extern T x;` for a thread-local object or
  one with a section. A function definition is preceded by its declaration
  with a section, unless that was earlier. An object a definition refers to
  and that is not declared yet (a compound literal, a string literal, an
  object the output creates for a function) is declared just before it;
- the objects still not declared, and the definitions of those not
  defined at their position, at the end, in the order of their
  declarations, which does not change where GCC outputs them.

Elaborating the output gives the same order, so printing it again gives
the same output. -/
def fileScopeOrder (p : Program) (nStrings nHoisted : Nat) (strSyms : Std.HashMap String String)
    (objects : Array GlobalVar) (lines : Array (String × Option String))
    (topFwd : Array (Option String)) (defs : Array (Nat × Array String))
    (fnPlacing : Array (Option String)) (fnHoisted : Array (Array Nat)) (asms : Array String)
    (pragmas : Array Pragma := #[]) :
    Array String := Id.run do
  let ord := p.sectionIndex
  let internal (j : Nat) : Bool := (objects[j]?.map (·.linkage != .external)).getD false
  let fwd (j : Nat) : String := ((lines[j]?).map (·.1)).getD ""
  let defLine (j : Nat) : Option String := (lines[j]?).bind (·.2)
  -- Whether the object's position is not its definition's.
  let placedEarly (j : Nat) : Bool := (objects[j]?.bind (·.outputLoc)).isSome
  -- A definition whose declarations position it (`GlobalVar.outputLoc`):
  -- a thread-local one, or one with a section.
  let tlsDef (j : Nat) : Bool :=
    (objects[j]?.map fun g => (g.threadLocal || g.attrs.sectionName.isSome) &&
      g.status != .declaration).getD false
  -- The line that puts an object at its position when it is not defined
  -- there: its `static` or thread-local declaration, or else a tentative
  -- definition (its `extern` declaration without `extern`).
  let placing (j : Nat) : String :=
    let f := fwd j
    if internal j || tlsDef j then f
    else if f.startsWith "__extension__ extern " then "__extension__ " ++ (f.drop 21).toString
    else if f.startsWith "extern " then (f.drop 7).toString
    else f
  let mut idx : Std.HashMap String Nat := {}
  -- (The entry of a symbol, before the other names that share it.)
  for h : j in [0:objects.size] do
    if !idx.contains objects[j].symbol then idx := idx.insert objects[j].symbol j
  -- The program's symbols of the string literals.
  let mut strIdx : Std.HashMap String Nat := {}
  for h : j in [0:nStrings] do
    if let some sym := strSyms[objects[j]?.map (·.name) |>.getD ""]? then strIdx := strIdx.insert sym j
  -- The objects printed in functions, by symbol.
  let inner : Std.HashMap String GlobalVar :=
    p.globals.foldl (fun m g => if idx.contains g.symbol then m else m.insert g.symbol g) {}
  -- Items: (place, kind, index), the place in the order of the unit
  -- (`SectionIndex.key`); kind 0 a file-scope asm, 1 an object
  -- (index into `objects`), 2 the declaration that positions a function
  -- defined later (index into `defs`), 3 a function definition. An object
  -- at the place of a function definition is output before it.
  let mut items : Array (UnitPlace × Nat × Nat) := #[]
  for h : k in [0:p.fileAsms.size] do items := items.push (ord.key p.fileAsms[k].loc, 0, k)
  -- The pragmas, by position, as the `asm` are (their lines follow those
  -- of the `asm` in `asms`).
  for h : k in [0:pragmas.size] do items := items.push (ord.key pragmas[k].loc, 0, p.fileAsms.size + k)
  for h : j in [nHoisted:objects.size] do
    let g := objects[j]
    if internal j || g.status != .declaration then
      items := items.push (ord.key (g.outputLoc.getD g.loc), 1, j)
  for h : k in [0:defs.size] do
    let f? := p.functions[defs[k].1]?
    items := items.push (((f?).map (ord.key ·.loc)).getD {}, 3, k)
    if let some l := f?.bind (·.outputLoc) then
      if (fnPlacing[k]?).join.isSome then items := items.push (ord.key l, 2, k)
  -- By merge sort (`ArraySort.mergeSortBy`): the items are pushed as
  -- sorted runs, on which `Array.qsort` is quadratic. No two compare equal.
  items := ArraySort.mergeSortBy (fun (a, ka, ia) (b, kb, ib) =>
    a < b || (a == b && (ka < kb || (ka == kb && ia < ib)))) items
  let nLead := (items.toList.takeWhile (·.2.1 == 0)).length
  let mut out : Array String := #[]
  for (_, _, k) in items.extract 0 nLead do out := out ++ #["", asms[k]!]
  for h : j in [nHoisted:objects.size] do
    if !internal j then
      if !tlsDef j then out := out.push (fwd j)
      else if let some t := (topFwd[j]?).join then out := out.push t
  -- The objects declared and not defined at their positions, in order.
  let mut declared : Array Nat := #[]
  let mut isDeclared : Std.HashSet Nat := {}
  let mut fnPlaced : Std.HashSet Nat := {}
  for (_, kind, k) in items.extract nLead items.size do
    -- The objects the definition refers to, also through the objects
    -- printed in functions.
    let refs : Std.HashSet String := match kind with
      | 3 => match (p.functions[defs[k]!.1]?).bind (·.body) with
        | some b => foldS nodeGlobals (fun acc _ => acc) {} b.body
        | none => {}
      | 1 => if placedEarly k || (tlsDef k && internal k) then {} else (objects[k]?.map initGlobals).getD {}
      | _ => {}
    let mut seen : Std.HashSet String := {}
    let mut todo := refs.toArray
    while h : 0 < todo.size do
      let s := todo[todo.size - 1]
      todo := todo.pop
      if seen.contains s then continue
      seen := seen.insert s
      if let some g := inner[s]? then
        for r in initGlobals g do todo := todo.push r
    -- The objects to declare first, in the order of `objects`, so that the
    -- output does not depend on the order of the hash set.
    let cands := seen.toArray.filterMap fun sym =>
      match strIdx[sym]? with
      | some j => some j
      | none => (idx[sym]?).filter (nStrings ≤ ·)
    let cands := cands ++ (if kind == 3 then (fnHoisted[k]?).getD #[] else #[])
    let undeclared := (cands.qsort (· < ·)).filter fun j =>
      (internal j || (tlsDef j && (topFwd[j]?).join.isNone)) && !isDeclared.contains j
    -- GCC outputs the string literals a definition uses before it, but an
    -- object with a section at its declarator, before the compound
    -- literals of its initialiser: then declared first, defined at the end.
    let (strsFirst, others) := undeclared.partition (· < nStrings)
    for j in strsFirst do
      out := out.push (placing j); declared := declared.push j; isDeclared := isDeclared.insert j
    if kind == 1 && tlsDef k && !others.isEmpty then
      out := out.push (placing k); declared := declared.push k; isDeclared := isDeclared.insert k
    for j in others do
      if !isDeclared.contains j then
        out := out.push (placing j); declared := declared.push j; isDeclared := isDeclared.insert j
    match kind with
    | 0 => out := out ++ #["", asms[k]!]
    | 2 =>
      if let some d := (fnPlacing[k]?).join then out := out.push d
      fnPlaced := fnPlaced.insert k
    | 3 =>
      out := out.push ""
      -- The declaration with the section, which GCC outputs the function at.
      if !fnPlaced.contains k then
        if let some d := (fnPlacing[k]?).join then out := out.push d
      out := out ++ defs[k]!.2
    | _ =>
      if isDeclared.contains k then pure ()
      else if internal k || placedEarly k then
        out := out.push (placing k); declared := declared.push k; isDeclared := isDeclared.insert k
      else
        if let some d := defLine k then out := out.push d
        isDeclared := isDeclared.insert k
  for j in [0:nHoisted] do
    if !isDeclared.contains j then out := out.push (fwd j); declared := declared.push j
  let mut first := true
  for j in declared do
    if let some d := defLine j then
      if d != placing j then
        if first then out := out.push ""; first := false
        out := out.push d
  return out

/-! ## Generated type names -/

/-- Whether `l` has a byte 1 from its `i`-th on: whether it has `U+0001`
(in UTF-8, the byte 1 is that character and is in no other's encoding).
Read byte by byte, without decoding the characters. -/
def hasSohFrom (l : String) (i : Nat) : Bool :=
  if h : (⟨i⟩ : String.Pos.Raw) < l.rawEndPos then l.getUTF8Byte ⟨i⟩ h == 1 || hasSohFrom l (i + 1)
  else false
termination_by l.utf8ByteSize - i
decreasing_by have : i < l.utf8ByteSize := h; omega

/-- The classes of the types printed by name in `l` (`typeToken`), in
order. (An empty one is a doubled `U+0001` of a pragma's text.) -/
def tokensIn (l : String) : Array String := Id.run do
  if !hasSohFrom l 0 then return #[]
  let parts := (l.splitOn "\x01").toArray
  let mut out := #[]
  for h : k in [0:parts.size] do
    if k % 2 == 1 && !parts[k].isEmpty then out := out.push parts[k]
  return out

/-- `l` with the placeholders of `typeToken` replaced by the names of their
classes, and each doubled `U+0001` by one. -/
def replaceTokens (names : Std.HashMap String String) (l : String) : String :=
  if !hasSohFrom l 0 then l
  else
    let parts := l.splitOn "\x01"
    String.join ((List.range parts.length).zip parts |>.map fun (k, x) =>
      if k % 2 == 1 then (if x.isEmpty then "\x01" else names.getD x x) else x)

/-- `__extension__ ` before the typedef of a class (`nameTypes`), when what
the typedef spells needs it in a strict dialect (`spellsExtension`). -/
def typedefExt (t : CType) (qs : Quals) : M String := do
  if (← read).dialect.gnu then return ""
  return if ← spellsExtension t qs true then "__extension__ " else ""

/-- The typedefs of the types printed by name (`tyDeclM`, `docs/AST.md`,
*Generated type names*), with the lines, and the names of the classes,
by which `replaceTokens` replaces the placeholders. Each class is defined
once, before the first composite definition (of `groups`) that names it,
or before the declarations (`rest`) if they name it first, after the
classes its definition names; the names are `__lcf_t1`, `__lcf_t2`, ... in
the order of the definitions, skipping the identifiers the output
declares. -/
partial def nameTypes (groups : Array (Array String)) (rest : Array String) :
    M (Array String × Std.HashMap String String) := do
  let used ← modifyGet fun s => (s.used, s)
  let mut names : Std.HashMap String String := {}
  let mut k := 0
  let mut out : Array String := #[]
  for g in groups.push rest do
    let mut defs := #[]
    for l in g do
      for cls in tokensIn l do
        -- The classes to define, each with its typedef's text once the
        -- classes it names are defined: an explicit stack, as a chain of
        -- them may be as deep as the program's types.
        let mut stack : List (String × Option (CType × Quals × String)) := [(cls, none)]
        while true do
          match stack with
          | [] => break
          | (h, todo) :: more =>
            if names.contains h then stack := more; continue
            match todo with
            | none =>
              let some (t, qs) ← modifyGet (fun s => (s.treps[h]?, s)) | stack := more; continue
              let body ← tyDeclM (.mk t qs none) "\x02" (root := true)
              let deps := (tokensIn body).toList.filter (!names.contains ·)
              stack := deps.map (·, none) ++ (h, some (t, qs, body)) :: more
            | some (t, qs, body) =>
              k := k + 1
              while used.contains s!"__lcf_t{k}" do k := k + 1
              let n := s!"__lcf_t{k}"
              names := names.insert h n
              defs := defs.push ((← typedefExt t qs) ++ "typedef " ++
                "".intercalate (body.splitOn "\x02" |>.intersperse n) ++ ";")
              stack := more
    out := out ++ defs ++ g
  return (out, names)

/-- The pragma the output begins with when it prints an integer `+=` a
pointer. -/
def intConversionPragma : String := "GCC diagnostic ignored \"-Wint-conversion\""

/-- In C23, the function whose implicit declaration gives the output the
function type without a prototype, `int ()` (#425). C23 has no declarator
for it: `int h();` declares `int h(void)` there, and so would make the
output's declarations differ. GCC 14 (with `-fpermissive`) gives an
implicit declaration that type, as in C17, and so does the elaborator
(`Body.implicitDeclaration`); every function type without a prototype in
C23 is that one, or what `__typeof__` makes of it. The output makes such
an implicit declaration, at file scope, in a `sizeof` that evaluates
nothing, and names the type by a typedef of its `__typeof__`
(`noprotoDefs`), which elaborates to the type again; its declarators then
print that typedef (`Ctx.noproto`). The witness is given by its index in
`Program.functions`.

The witness is a function the output declares with external linkage and
its own name (no `__asm__` label, which a later declaration could not
add), whose type is compatible with `int ()` (6.7.6.3p15: it returns
`int`, is not variadic, and the default argument promotions leave each
parameter's type unchanged), so that its declarations in the output
compose with the implicit one as in the original: first one without a
prototype (an implicit declaration of the original), else (only a type
made by `__typeof__` of a function declared later with a prototype, whose
type is then compatible) any such function that is not inline, nor
`main`, nor one GCC knows as a built-in function (`__builtin_clz ()` is a
call of the built-in, not an implicit declaration; `abs ()` would be one
of the built-in's type). With none of these (`none`), the output
implicitly declares a function of its own, `Names.noprotoFn`, which it
does not otherwise use: it compiles, and behaves, as the original, but
elaborating it gives one more declaration. -/
def noprotoWitness? (d : Dialect) (p : Program) : Option Nat :=
  let ok (f : FunctionDecl) : Bool :=
    f.linkage == .external && f.name == f.symbol && isIdent f.name && f.name != "main" &&
      f.type.ret.ty matches .int .int && !f.type.variadic && f.type.params.all (promotionFixed ·.ty)
  match p.functions.findIdx? (fun f => ok f && !f.type.prototyped) with
  | some w => some w
  | none => p.functions.findIdx? fun f =>
      ok f && !f.isInline && f.definition != .inlineOnly && !f.name.startsWith "__" &&
        (Elab.builtinType? d f.name).isNone && (Elab.builtinRival? d f.name).isNone

/-- Whether a line of the output prints the function type without a
prototype (`noprotoToken`). -/
def hasNoprotoToken (l : String) : Bool :=
  hasSohFrom l 0 && (l.splitOn noprotoToken).length > 1

/-- The definition of the typedef `tag` of the function type without a
prototype in C23 (`noprotoWitness?`), through the implicit declaration of
`w`: `_Static_assert (sizeof (w ()), "...");` and `typedef __typeof__ (w)
tag;`. -/
def noprotoDefs (w tag : String) : Array String :=
  #[s!"_Static_assert (sizeof ({w} ()), \"{tag}: the type int () without a prototype\");",
    s!"typedef __typeof__ ({w}) {tag};"]

/-- Print an elaborated program as C (see the module documentation and
`docs/AST.md`). -/
def emitC (t : Target) (d : Dialect) (p : Program) : String := Id.run do
  -- (A program elaborated from the output: its helpers' calls as the
  -- builtins, `Elementwise.raise`.)
  let p := renameLibatomic (Elementwise.raise p)
  -- The order of the unit's positions (`Program.sections`).
  let ord := p.sectionIndex
  -- The other names of the symbols are declared after the entries, each
  -- with its own type and attributes and the `__asm__` label of the
  -- symbol; an inline definition among them is printed as the others are.
  -- A reference through the entry's own name prints it: the entries come
  -- first among the names of a symbol (`computeNames`).
  -- References through them name them, so each entry is printed with its
  -- own attributes (`ownAttrs`), from which, and the other names' and
  -- their references, elaborating the output gives the symbol's again.
  let own (a : SymbolAttrs) (o : Option SymbolAttrs) := o.getD a
  let p := { p with
    globals := p.globals.map (fun g => { g with attrs := own g.attrs g.ownAttrs, ownAttrs := none }) ++ p.sharedGlobals,
    functions := p.functions.map (fun f => { f with attrs := own f.attrs f.ownAttrs, ownAttrs := none }) ++
      p.sharedFunctions,
    sharedGlobals := #[], sharedFunctions := #[] }
  let (p, builtinRenamed) := renameBuiltinSpelt p
  let names := { computeNames t p with builtinRenamed }
  let opts : Options := { target := t, dialect := d }
  let st : Elab.State :=
    { target := t, dialect := d, opts := opts, composites := p.composites, enums := p.enums }
  -- (The owner is the definition that declares the object,
  -- `GlobalVar.labelOwner`, of the label's function symbol: not another
  -- declaration of that symbol. The objects that refer to one, through
  -- their typed initialisers as written, `initGlobals`, go with it.)
  let labelOwner : Std.HashMap String Nat := Id.run do
    let mut m : Std.HashMap String Nat := {}
    for g in p.globals do
      if let (some n, some gi) := (g.labelOwner, g.init) then
        let fs := gi.typed.labelFunctions #[]
        let owner := (Array.range p.functions.size).find? fun i =>
          let fd := p.functions[i]!
          fd.body.isSome && fd.name == n && fs.contains fd.symbol
        if let some i := owner then m := m.insert g.symbol i
    if m.isEmpty then return m
    let mut grow := true
    while grow do
      grow := false
      for g in p.globals do
        if g.linkage == .none && !m.contains g.symbol then
          if let some i := (initGlobals g).toList.findSome? (m[·]?) then
            m := m.insert g.symbol i; grow := true
    return m
  -- With file-scope asm, the function each lifted block-scope static is
  -- in (file-scope compound literals, `__compound_literal.N`, are in
  -- none): the definition with the greatest place (`SectionIndex.key`) not
  -- after its own.
  let staticOwner : Std.HashMap String Nat := Id.run do
    if p.fileAsms.isEmpty then return {}
    let fns := ((Array.range p.functions.size).filter (p.functions[·]!.body.isSome)).qsort fun i j =>
      ord.key p.functions[i]!.loc < ord.key p.functions[j]!.loc
    let mut m := {}
    for g in p.globals do
      if g.linkage == .none && !g.symbol.startsWith "__compound_literal." && !labelOwner.contains g.symbol then
        -- The last definition at or before the place (binary search).
        let o := ord.key g.loc
        let mut lo := 0
        let mut hi := fns.size
        for _ in [0:64] do
          if lo < hi then
            let mid := (lo + hi) / 2
            if ord.key p.functions[fns[mid]!]!.loc ≤ o then lo := mid + 1 else hi := mid
        if 0 < lo then m := m.insert g.symbol fns[lo - 1]!
    return m
  let fenv := fenvProgram p
  let c23 := d.std == .c23
  let witness := if c23 then noprotoWitness? d p else none
  let ctx : Ctx := { t := t, dialect := d, p := p, st := st, n := names, staticOwner, labelOwner,
                     literalStrings := !p.fileAsms.isEmpty, fenvFn := fenv, noproto := c23 }
  let run {α} (x : M α) (s : EState) : α × EState := (x.run ctx).run s
  let s0 : EState := { used := names.used }
  -- Function definitions first, since they create objects.
  let order : Array Nat := (Array.range p.functions.size).filter (p.functions[·]!.body.isSome)
  let fileAsmLine (a : FileAsm) : String := "__asm__ (\"" ++ templateEscape a.template a.bytes false ++ "\");"
  -- With each definition, the objects it creates (`EState.extras`, by
  -- index in `extras`) and whether it uses the all-zero object. They are
  -- moved out of the state after each definition, not read from it before
  -- and after: the compiler moved the read before to after the definition
  -- (where its value is used), which kept the array shared while the
  -- definition pushed to it, and copied it at every push (quadratic in the
  -- definitions that create objects, issue #202).
  let rounding := roundTransitions ord p.pragmas
  let ((defs, made, extras), s1) := run (do
      let mut out : Array (Nat × Array String) := #[]
      let mut made : Array (Array Nat × Bool) := #[]
      let mut extras : Array GlobalVar := #[]
      for i in order do
        let f := p.functions[i]!
        if let some b := f.body then
          let rn := roundNearestAt rounding (ord.key f.loc)
          out := out.push (i, ← withReader ({ · with fileRoundNearest := rn }) (functionDef i f b))
          let (es, z) ← modifyGet fun s => ((s.extras, s.zeroUses), { s with extras := #[], zeroUses := 0 })
          made := made.push ((Array.range es.size).map (extras.size + ·), z != 0)
          extras := extras ++ es
      return (out, made, extras)) s0
  let zeros : Array GlobalVar := match s1.zeroName with
    | some z =>
      let zt : QualType := .ofType (.array (.ofType (.int .uchar)) (.fixed s1.zeroSize))
      let g : GlobalVar :=
        { name := z, symbol := z, type := zt, linkage := .internal, status := .tentative, threadLocal := false,
          align := staticAlign ctx zt.ty, loc := default }
      #[g]
    | none => #[]
  -- The objects the output creates (string literals, character array
  -- initialisers, the all-zero object), and the program's own at file scope.
  let strs := stringGlobals ctx (s1.moved.insertMany s1.inFunction)
  let hoisted := strs ++ zeros ++ extras
  let own := p.globals.filter fun g =>
    !s1.moved.contains g.symbol && !s1.blockStatics.contains g.symbol && !s1.inFunction.contains g.symbol
  let objects := hoisted ++ own
  let symExtra := (zeros ++ extras).foldl (fun m g => m.insert g.symbol g.name) names.sym
  let ctx := { ctx with n := { names with sym := symExtra } }
  -- With file-scope asm, a declaration with a section positions the object
  -- or function (`fileScopeOrder`): the first declarations have none.
  let asmMode := !p.fileAsms.isEmpty
  let noSection (a : SymbolAttrs) : SymbolAttrs := { a with sectionName := none }
  -- The defined functions declared without a prototype (`unprototypedFwd`):
  -- those that nothing printed before their definition refers to, neither
  -- an object's initialiser (the objects are printed before the
  -- definitions) nor an earlier definition.
  let unproto : Std.HashSet Nat := Id.run do
    if asmMode || !p.functions.any (unprototypedFwd d) then return {}
    let mut seen : Std.HashSet String := objects.foldl (fun acc g => acc.insertMany (initGlobals g)) {}
    let mut out : Std.HashSet Nat := {}
    for i in order do
      let f := p.functions[i]!
      -- (Nor its own parameters' declarators, before the definition's
      -- prototype is in scope: the entry's statements, `n ? f(0, 0) : 2`.)
      let entryRefs : Std.HashSet String := match f.body with
        | some b =>
          let ss := match b.body with | .block _ ss => ss | s => #[s]
          let lead := ss.toList.takeWhile fun st => match st with
            | .vlaBound .. | .expr _ => true
            | _ => false
          lead.foldl (fun acc st => foldS nodeGlobals (fun acc _ => acc) acc st) {}
        | none => {}
      if unprototypedFwd d f && !seen.contains f.symbol && !entryRefs.contains f.symbol then
        out := out.insert i
      if let some b := f.body then
        seen := foldS nodeGlobals (fun acc _ => acc) seen b.body
    return out
  let ((fdecls, lines, topFwd, fnPlacing), s2) := (do
      let fdecls ← p.functions.mapIdxM fun i f =>
        if asmMode && f.body.isSome && f.attrs.sectionName.isSome then
          functionDeclLine { f with attrs := noSection f.attrs }
        else functionDeclLine f (unproto.contains i)
      let lines ← objects.mapM (globalLines ·)
      let topFwd ← objects.mapM fun g =>
        if asmMode && g.linkage == .external && g.status != .declaration && !g.threadLocal &&
            g.attrs.sectionName.isSome then
          return some (← globalLines { g with attrs := noSection g.attrs }).1
        else return none
      let fnPlacing ← defs.mapM fun (i, _) => do
        let some f := p.functions[i]? | return none
        if f.attrs.sectionName.isSome then return some (← functionDeclLine f) else return none
      return (fdecls, lines, topFwd, fnPlacing) : M _).run ctx |>.run s1
  let gfwd := lines.map (·.1)
  let gdefs := lines.filterMap (·.2)
  -- The program's file-scope pragmas: as written only those
  -- `Pragma.emitKind` allows, which the order of the output (composites
  -- first, then declarations) does not affect; the others inert. The
  -- `FENV_ACCESS` pragmas, and the GCC pragmas the output prints with
  -- them, are printed from the flags (`pragmaFromFlags`).
  let pragmas := p.pragmas.filter (!pragmaFromFlags fenv ·)
  -- Without file-scope asm, each pragma is printed before the first
  -- function definition after it, or at the end, and those before the first
  -- definition at the start (after the prelude).
  let (topPragmas, fnDefs) : Array String × Array String := Id.run do
    let mut j := 0
    let mut top : Array String := #[]
    let mut out : Array String := #[]
    for h : k in [0:defs.size] do
      let (i, ls) := defs[k]
      let off := ((p.functions[i]?).map (ord.key ·.loc)).getD {}
      while h : j < pragmas.size do
        if ord.key pragmas[j].loc < off then
          if k == 0 then top := top.push (pragmaLine false false pragmas[j])
          else out := out.push (pragmaLine false false pragmas[j])
          j := j + 1
        else break
      out := out.push "" ++ ls
    for pr in pragmas.extract j pragmas.size do
      if defs.isEmpty then top := top.push (pragmaLine false false pr) else out := out.push (pragmaLine false false pr)
    return (top, out)
  let decls : Array String := if !asmMode then gfwd ++ gdefs ++ fnDefs
    else
      let strSyms := p.strings.foldl (fun m s => m.insert (names.sym.getD s.symbol (mangle s.symbol)) s.symbol) {}
      -- The objects of `objects` each definition needs.
      let fnHoisted := made.map fun (es, z) =>
        (if z then #[strs.size] else #[]) ++ es.map (strs.size + zeros.size + ·)
      fileScopeOrder p strs.size hoisted.size strSyms objects lines topFwd defs fnPlacing fnHoisted
        (p.fileAsms.map fileAsmLine ++ pragmas.map (pragmaLine false false)) pragmas
  let flags := if t.ccFlags.isEmpty then "" else s!" (compile with {" ".intercalate t.ccFlags})"
  let mut out : Array String := #[s!"/* lean-cfront --emit=c, target {t.name}, {d.name}{flags} */"]
  -- An integer `+=` a pointer (GCC's extension, `-fpermissive`): printed as
  -- written, with GCC's `-Wint-conversion` (an error from GCC 14 on) off.
  if s1.intPtrAdd then out := out.push ("#pragma " ++ intConversionPragma)
  -- `#pragma STDC FENV_ACCESS`, which GCC ignores (`functionDef`).
  if fenv then
    out := out.push ("#pragma " ++ fenvGccPragmas[3]!)
  -- A binary64 `long double` (`Target.longDouble64`) needs GCC's
  -- `-mlong-double-64`; the output says so, and refuses to compile without.
  if t.longDouble64 then
    out := out.push ("_Static_assert(sizeof(long double) == 8 && _Alignof(long double) == 8 && " ++
      "__LDBL_MANT_DIG__ == 53, \"long double must be binary64: compile with -mlong-double-64\");")
  -- The `va_list` structure: the element of the array on x86-64, the
  -- type itself on AArch64.
  out := out.push (match t.vaList with
    | .sysvX86_64 => s!"typedef __typeof__(((__builtin_va_list *)0)[0][0]) {names.vaTag};"
    | .aapcs64 => s!"typedef __builtin_va_list {names.vaTag};")
  -- The helpers of the elementwise builtins that the output calls, in
  -- their order (`Elementwise.helpers`), so that printing the output again
  -- gives them again.
  for h in Elementwise.helpers do
    if s1.elementwise.contains h then out := out ++ Elementwise.helperText fenvGccPragmas h
  if !asmMode then out := out ++ topPragmas
  let afterVa := out.size
  out := out ++ enumDefs ctx
  for h : i in [1:p.composites.size] do
    if !names.inlineComp[i]! && (names.compTypedef[i]?.getD "").isEmpty then
      out := out.push s!"{compKeyword ctx i} {names.compTag[i]!};"
  -- (The types printed by name get their typedefs, `nameTypes`.)
  let ((rest, typeNames), _) := ((do nameTypes (← compositeDefs) (fdecls ++ decls) : M _).run ctx).run s2
  out := out ++ atomicTypedefs ctx rest
  out := out ++ rest
  -- The members of the structure that spells GCC's types of widths
  -- (`bitsTypeName`) that the output uses.
  let marker := s!"((struct {names.bitsTag} *)0)->__"
  let used : List (Bool × Nat) := Id.run do
    let mut seen : Std.HashSet (Bool × Nat) := {}
    let mut acc := #[]
    for l in out do
      for piece in (l.splitOn marker).drop 1 do
        let sg := piece.startsWith "s"
        let w := (String.ofList ((piece.toList.drop 1).takeWhile Char.isDigit)).toNat!
        if !seen.contains (sg, w) then seen := seen.insert (sg, w); acc := acc.push (sg, w)
    return acc.toList
  if !used.isEmpty then
    out := (out.extract 0 afterVa).push (bitsStructDef names.bitsTag used) ++ out.extract afterVa out.size
  -- The function type without a prototype, in C23 (`noprotoWitness?`):
  -- its typedef just before the witness's first declaration, so that
  -- elaborating the output declares the functions in the same order (and
  -- printing it again gives it again), when nothing before that line
  -- prints the type; otherwise after the prelude, followed by the
  -- witness's declaration when it is one without a prototype (`__lcf_noproto
  -- h;`, which names no other type), moved there for the same reason (a
  -- member of a composite with the type, printed before the functions).
  if c23 then
    if let some first := out.findIdx? (hasNoprotoToken ·) then
      match witness with
      | some wi =>
        let f := p.functions[wi]!
        let line := fdecls[wi]!
        match out.findIdx? (· == line) with
        | some k =>
          if k ≤ first then
            out := out.extract 0 k ++ noprotoDefs f.name names.noprotoTag ++ out.extract k out.size
          else if !f.type.prototyped && !asmMode then
            out := out.extract 0 afterVa ++ noprotoDefs f.name names.noprotoTag ++ #[line] ++
              out.extract afterVa k ++ out.extract (k + 1) out.size
          else
            out := out.extract 0 afterVa ++ noprotoDefs f.name names.noprotoTag ++ out.extract afterVa out.size
        | none =>
          out := out.extract 0 afterVa ++ noprotoDefs f.name names.noprotoTag ++ out.extract afterVa out.size
      | none =>
        out := out.extract 0 afterVa ++ noprotoDefs names.noprotoFn names.noprotoTag ++ out.extract afterVa out.size
  let typeNames := typeNames.insert noprotoClass names.noprotoTag
  -- The placeholders of the types printed by name, and the doubled
  -- `U+0001` of the pragmas' text (`typeToken`).
  out := out.map (replaceTokens typeNames)
  let body := unKeywordText ("\n".intercalate (out.toList.drop 1))
  let pre := outputPrelude body
  return "\n".intercalate (out[0]! :: pre.toList) ++ "\n" ++ body ++ "\n"

end LeanCFrontend.Emit
