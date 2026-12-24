/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.ConstEval
import LeanCFrontend.Elab.Literals
import LeanCFrontend.Layout
import LeanCFrontend.Util.Str
import LeanCFrontend.Elab.VLA
import LeanCFrontend.Syntax.Attr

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

/-- The bit-field member whose value `e` is, as GCC types it (with the
field's type, which `_Generic` sees and which promotes by the width): a
bit-field lvalue or its lvalue conversion, a bit-field member of an
rvalue, an assignment, compound assignment, increment or decrement of a
bit-field, and a comma expression or statement expression whose value is
one of these. -/
partial def bitFieldValue? (s : State) (e : AExpr) : Option Member :=
  let member (c i : Nat) : Option Member :=
    (s.composites[c]?.bind (·.members[i]?)).filter (·.bitField.isSome)
  let ofLvalue (l : AExpr) : Option Member :=
    match l.node with
    | .bitField _ c i => member c i
    | _ => none
  match e.node with
  | .conv .lvalue x _ _ _ => ofLvalue x
  | .bitField _ c i => member c i
  | .assign l _ | .compoundAssign _ _ l .. | .incDec _ _ l .. => ofLvalue l
  | .comma _ r => bitFieldValue? s r
  | .vmTypeName pre x => if pre.any (·.isVlaBound) then none else bitFieldValue? s x
  | .stmtExpr _ _ (some v) => bitFieldValue? s v
  | _ => none

/-- Whether `e` is, through parentheses, generic selections, `__extension__`
and `__real__` of a real operand, a statement
expression that is an lvalue (`Elab.stmtExprKeepsLvalue`): GCC takes its
alignment (`__alignof__`) as its type's, not the alignment its object was
declared with, and a bit-field there as the field's value (black-box
tests of GCC 14). -/
def throughStmtExpr : AExpr → Bool
  | .mk (.stmtExpr ..) _ c _ _ => c == .lvalue
  | .mk (.paren x _) _ _ _ _ | .mk (.generic _ x _ _ _) _ _ _ _ | .mk (.extension x) _ _ _ _ =>
    throughStmtExpr x
  -- (`__real__` of a real operand is the operand, as written around it,
  -- #514.)
  | .mk (.realImag false x) _ _ _ _ => throughStmtExpr x
  | _ => false

/-- Whether `e` is a bit-field lvalue other than through a statement
expression that is one (`({ s.f; })`, `throughStmtExpr`), which `sizeof`,
`__alignof__`, `typeof` and `__auto_type` take as the value of the
bit-field, as GCC does (black-box tests of GCC 14: `sizeof ({ s.f; })` is
the size of GCC's type of the field, as `sizeof ((0, s.f))` is). -/
def isBitFieldOperand (e : AExpr) : Bool :=
  (e.node matches .bitField ..) && !throughStmtExpr e

/-- The type a bit-field's value promotes to (C11 6.3.1.1p2, as GCC applies
it to bit-fields of every integer type): `int` when `int` can represent
every value of the field, as restricted by its width, and `unsigned int`
for an unsigned field as wide as `int`. A wider field keeps its declared
type when it is as wide; otherwise it has a type of exactly its width, in
which arithmetic on it is done: `long` or `unsigned long` for 64 bits (a
128-bit declared type), else GCC's type of that width (`IntKind.bits`).
`none` when the declared type is not an integer type. -/
def bitFieldKind (s : State) (m : Member) : Option IntKind := do
  let bf ← m.bitField
  let t := s.target
  let w := t.intWidth .int
  if bf.width < w || (bf.signed && bf.width == w) then return .int
  if bf.width == w then return .uint
  let k ← intKindOf? s m.type.ty
  if bf.width == t.intWidth k then none
  if bf.width == t.intWidth .long then return (if bf.signed then .long else .ulong)
  return .bits bf.signed bf.width

/-- GCC's type of a bit-field's value before promotion, which `_Generic`,
`typeof`, `sizeof` and `__auto_type` see: the declared type when the field
is as wide; otherwise the standard integer type of exactly the field's
width and signedness, if there is one (a `long` field of width 32 is an
`int`, a `long` of width 16 a `short`, and an `__int128` of width 64 a
`long`); otherwise GCC's type of that width (`IntKind.bits`: an `int` of
width 5, an `unsigned long` of width 40). `none` when the declared type is
not an integer type. -/
def bitFieldOwnType (s : State) (m : Member) : Option CType := do
  let bf ← m.bitField
  let t := s.target
  let k ← intKindOf? s m.type.ty
  if bf.width == t.intWidth k then return m.type.ty
  let std := [IntKind.schar, .uchar, .short, .ushort, .int, .uint, .long, .ulong]
  match std.find? fun k => t.intWidth k == bf.width && t.isSigned k == bf.signed with
  | some k => return .int k
  | none => return .int (.bits bf.signed bf.width)

/-- The index of the function whose designators name the key `k`
(`linkKey true i`, `\x00f` and the index). -/
def fnKeyIdx? (k : String) : Option Nat :=
  if k.startsWith "\x00f" then (String.ofList (k.toList.drop 2)).toNat? else none

/-- The type of an expression `e`, with the qualifiers of a function
declared with a qualified function type when `e` designates it
(`FunctionDecl.typeQuals`): the type GCC gives the designator, whose
decay and address point to it (#384). The designator itself has the
unqualified type (`varFunction`). -/
def fnDesignatorType (s : State) (e : AExpr) : QualType :=
  match e.node, e.ty.ty with
  | .var (.global k), .function _ =>
    match (fnKeyIdx? k).bind (s.functions[·]?) with
    | some f => if f.typeQuals.isNone then e.ty else e.ty.addQuals f.typeQuals
    | none => e.ty
  | _, _ => e.ty

/-- The type the operand `e` of `typeof`, `sizeof`, `__alignof__` or
`__auto_type` has, as GCC types it: for the value of a bit-field, GCC's
type of the field (`bitFieldOwnType`); for a function declared with a
qualified function type, the qualified type (`fnDesignatorType`). -/
def operandType (e : AExpr) : ElabM QualType := do
  let s ← get
  match (bitFieldValue? s e).bind (bitFieldOwnType s) with
  | some t => return QualType.ofType t
  | none => return fnDesignatorType s e


/-- Whether GCC gives the value of the rvalue `e` a `may_alias` type
(`Quals.mayAlias` at its top), which the type of an rvalue does not
record: `some b` where the frontend knows GCC 14's answer `b`, `none`
where it does not. GCC keeps the variant of the type that the value was
read, cast, assigned or declared with, along the expression's spine
(black-box tests of GCC 14, with `D d`, `D f (void)` for `typedef double
D __attribute__((may_alias))`, and `double x`; docs/AST.md, *May-alias
types*):
- a cast to a may-alias type (`(D) x`, `(D) 1`) or a `va_arg` of one
  (`State.mayAliasRvals`): yes; another cast (`(double) d`): no;
- an lvalue read (lvalue conversion, and the other conversions that keep
  the type): its type's; one that changes it, of a may-alias value (the
  promotion in `-s` for a may-alias `short s`): not known;
- `+d`, `-d`, `~l`: the operand's; `(0, d)`: the right operand's; `d = e`,
  `d += e`, `d++`, `++d`: the left operand's; `c ? a : b`: yes when both
  arms are, no when one is not (`c ? d : x`: no); a call: yes when the
  function's declared result is (`f ()`), which the function type does
  not record, so not known when a function type with a may-alias result
  of the call's type has been formed (`State.mayAliasResults`), and no
  otherwise; the association a `_Generic` selects: its own;
- `!d`, comparisons, `&&`, `||` and `&d` (whose pointee keeps it): no;
- arithmetic and pointer arithmetic with an operand that is: not known
  (GCC gives `d + d` none but `l + 1` the may-alias `long`); without one:
  no;
- any other expression: not known if it may involve a may-alias type (by
  its nodes' types, typedef names, `State.mayAliasTypedefs`, and the casts
  and `va_arg`s recorded), otherwise no. -/
partial def rvalueMayAlias (s : State) (e : AExpr) : Option Bool :=
  if s.mayAliasRvals.contains e.loc then some true
  else if e.cat == .lvalue then some e.ty.quals.mayAlias
  else match e.rawNode with
  | .paren x _ => rvalueMayAlias s x
  | .conv _ x fromCast .. =>
    if fromCast then some false
    else match rvalueMayAlias s x with
      | some true => if x.ty.ty.same e.ty.ty then some true else none
      | r => r
  | .unary _ _ x => rvalueMayAlias s x
  | .comma _ r => rvalueMayAlias s r
  | .cond _ t f =>
    match rvalueMayAlias s t, rvalueMayAlias s f with
    | some true, some true => some true
    | some false, _ | _, some false => some false
    | _, _ => none
  | .assign l .. | .compoundAssign _ _ l .. | .ptrCompoundAssign l .. | .intPtrAddAssign l ..
  | .incDec _ _ l .. | .ptrIncDec _ _ l .. | .vmPtrCompoundAssign l .. | .vmPtrIncDec _ _ l .. =>
    some l.ty.quals.mayAlias
  | .call _ _ (.mk r _ _ _) .. => if s.mayAliasResults.any (·.same r.ty) then none else some false
  | .generic _ sel .. => rvalueMayAlias s sel
  | .logNot _ | .cmp .. | .logAnd .. | .logOr .. | .addrOf _ | .intConst _ | .floatConst _
  | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. =>
    some false
  | .arith _ _ a b .. | .ptrAdd a b .. | .ptrDiff a b .. | .vmPtrAdd a b .. | .vmPtrDiff a b .. =>
    match rvalueMayAlias s a, rvalueMayAlias s b with
    | some false, some false => some false
    | _, _ => none
  | _ =>
    let risky := TypedSource.foldSrcE (fun acc e => acc || e.ty.quals.mayAlias ||
        e.ty.written.any s.mayAliasTypedefs.contains || s.mayAliasRvals.contains e.loc)
      (fun acc _ => acc) false e (kept := false)
    if risky then none else some false

/-- Whether GCC gives the type of the operand `x` of `typeof` or
`__auto_type` the `may_alias` attribute at its top (`Quals.mayAlias`;
docs/AST.md, *May-alias types*): an lvalue has its type's; an rvalue has
what `rvalueMayAlias` gives, and where that is not known, the operand is
not supported (`unsupported.may-alias-rvalue`). -/
def operandMayAlias (x : AExpr) (pos : SrcPos) (what : String) : ElabM Bool := do
  if x.cat == .lvalue then return x.ty.quals.mayAlias
  let s ← get
  if !s.mayAliasSeen then return false
  match rvalueMayAlias s x with
  | some b => return b
  | none =>
    fail pos "unsupported.may-alias-rvalue"
      s!"{what} of an expression that is not an lvalue and may have a 'may_alias' type is not supported"

/-- Whether the operand `e` of `sizeof`, `_Alignof`, `typeof`,
`__auto_type` or `_Generic` has, as those operators see it (`operandType`),
one of GCC's types of bit-field widths (`ProfileFeature.bitFieldType`): its
type is an `IntKind.bits` kind (the value of `s.x + 1` for an `unsigned
long x : 40`), or it is a bit-field value (`bitFieldValue?`) whose type,
GCC's type of the field (`bitFieldOwnType`), is not the field's declared
type (`(0, s.f)` for an `unsigned f : 8`, which is an `unsigned char`). -/
def bitFieldTypeOperand (s : State) (e : AExpr) : Bool :=
  let own := match bitFieldValue? s e with
    | some m => match bitFieldOwnType s m with
      | some t => t != m.type.ty
      | none => false
    | none => false
  own || e.ty.ty matches .int (.bits ..)

/-- Reject, at `pos`, an operand of `sizeof`, `_Alignof`, `typeof`,
`__auto_type` or `_Generic` of one of GCC's types of bit-field widths
(`bitFieldTypeOperand`) if the profile rejects `bit-field-type`. -/
def bitFieldTypeCheck (pos : SrcPos) (e : AExpr) (what : String) : ElabM Unit := do
  if ← rejects .bitFieldType then
    if bitFieldTypeOperand (← get) e then profileError pos .bitFieldType what

/-- The expression elaborator, as seen from type elaboration. -/
structure Hooks where
  /-- An expression without lvalue conversion or decay (for `typeof`). -/
  raw : Syntax.Expr → ElabM AExpr
  /-- An expression as an rvalue, with lvalue conversion, decay and
  integer promotion applied (for constant expressions). -/
  rvalue : Syntax.Expr → ElabM AExpr
  /-- The number of elements a braced initialiser gives an array of unknown
  size with the given element type, found by following the initialiser's
  subobject cursor; `none` to count its top-level elements instead. -/
  arrayLength : Ast.QualType → Syntax.Initializer → ElabM (Option Nat) := fun _ _ => pure none

instance : Inhabited Hooks := ⟨{ raw := fun _ => throw (), rvalue := fun _ => throw () }⟩

/-- Where a pragma appears, for the `STDC` pragmas whose position C
restricts (C11 7.6.1p2): outside external declarations, at the start of a
compound statement (before all its explicit declarations and statements),
or elsewhere. -/
inductive PragmaPlace where
  | file
  | blockStart
  | other
  deriving BEq, Inhabited

/-- `#pragma STDC FENV_ACCESS` (C11 7.6.1) and C23's `#pragma STDC
FENV_ROUND` (C23 7.6.2). `FENV_ACCESS ON`, `OFF` and `DEFAULT` (whose state
is off here, as GCC's is) set the state from the pragma to the end of the
translation unit or of the compound statement it starts
(`State.fenvOn`); the elaborator saves and restores the state around each
compound statement. The pragma is an error elsewhere (in a member list,
after a declaration or statement of the block, or inside an external
declaration or a statement: `Syntax.Parser.takeLifted` reports those), as
is a switch other than `ON`, `OFF` or `DEFAULT` (C11 6.10.6p2 leaves its
behaviour undefined).

`FENV_ROUND` is accepted only with `FE_DYNAMIC` and with `FE_TONEAREST`,
and the latter not together with `FENV_ACCESS ON`: a constant rounding mode
other than the default one is not supported. `FP_CONTRACT`,
`CX_LIMITED_RANGE` and any other `STDC` pragma are accepted (contraction is
never done here, and the complex operations are computed in full). -/
def stdcPragma (pos : SrcPos) (place : PragmaPlace) : List String → ElabM Unit
  | "FENV_ACCESS" :: rest => do
    let some on := (match rest with
      | ["ON"] => some true | ["OFF"] | ["DEFAULT"] => some false | _ => none)
      | error pos "pragma.stdc-malformed" "#pragma STDC FENV_ACCESS takes one of ON, OFF and DEFAULT \
          (C11 6.10.6p2, 7.6.1)"
    if place == .other then
      error pos "pragma.fenv-access-placement" "#pragma STDC FENV_ACCESS must appear outside external \
        declarations or at the start of a compound statement, before its declarations and statements \
        (C11 7.6.1p2)"
    else if on && (← get).fenvRoundNearest then
      error pos "unsupported.pragma" "#pragma STDC FENV_ACCESS ON is not supported in the scope of \
        #pragma STDC FENV_ROUND FE_TONEAREST (a constant rounding mode)"
    else modify fun s => { s with fenvOn := on }
  | ["FENV_ROUND", "FE_DYNAMIC"] => modify fun s => { s with fenvRoundNearest := false }
  | ["FENV_ROUND", "FE_TONEAREST"] => do
    if (← get).fenvOn then
      error pos "unsupported.pragma" "#pragma STDC FENV_ROUND FE_TONEAREST is not supported in the \
        scope of #pragma STDC FENV_ACCESS ON (a constant rounding mode)"
    else modify fun s => { s with fenvRoundNearest := true }
  | "FENV_ROUND" :: _ =>
    error pos "unsupported.pragma" "#pragma STDC FENV_ROUND is supported only with FE_TONEAREST or \
      FE_DYNAMIC: a constant rounding mode other than to nearest is not supported"
  | _ => pure ()

/-- A `#pragma` line: those that would change the meaning of the program
(`pack`, `scalar_storage_order`, `weak`, `redefine_extname`, `GCC
visibility`, and `STDC FENV_ROUND` other than to nearest or dynamic,
`stdcPragma`) are rejected; `STDC FENV_ACCESS` sets the state of the
floating-point environment's access (`stdcPragma`); the GCC pragmas that
only affect diagnostics, optimisation (loop pragmas included) or the
preprocessor, the other `STDC` pragmas, and the frontend's own `lean_cfront
inert` pragmas are accepted silently; any other is ignored with a warning.
-/
def elabPragma (pos : SrcPos) (text : String) (place : PragmaPlace := .other) : ElabM Unit := do
  match Ast.Pragma.words text with
  | "pack" :: _ => error pos "unsupported.pragma-pack" "#pragma pack is not supported"
  | "scalar_storage_order" :: _ =>
    error pos "unsupported.pragma" "#pragma scalar_storage_order is not supported"
  -- The frontend's own: inert (`Pragma.inertPrefix`, the output of `--emit=c`).
  | "lean_cfront" :: "inert" :: _ => pure ()
  | "weak" :: _ => error pos "unsupported.pragma" "#pragma weak is not supported"
  | "redefine_extname" :: _ => error pos "unsupported.pragma" "#pragma redefine_extname is not supported"
  | "GCC" :: "visibility" :: _ => error pos "unsupported.pragma" "#pragma GCC visibility is not supported"
  -- `#pragma GCC diagnostic error` for a warning the frontend diagnoses
  -- (`WarningName`, #473) would make its diagnostics errors from there,
  -- which the frontend does not model: not supported, rather than
  -- accepting a program GCC rejects. (The other `GCC diagnostic` pragmas
  -- can only make GCC accept more, or warn less.)
  | "GCC" :: "diagnostic" :: "error" :: rest =>
    -- The option, in one string literal or several adjacent ones, which
    -- GCC concatenates (`"-Wdeprecated-" "declarations"`).
    let text := String.intercalate " " rest
    let pieces := (text.splitOn "\"").toArray
    let opt := if pieces.size ≥ 3 then
        String.join ((List.range pieces.size).filterMap fun i =>
          if i % 2 == 1 then pieces[i]? else none)
      else text.trimAscii.toString
    if opt.startsWith "-W" then
      if let some w := WarningName.ofGccName? (opt.drop 2).toString then
        error pos "unsupported.pragma"
          s!"#pragma GCC diagnostic error \"-W{w.gccName}\" is not supported (it would make the frontend's diagnostics of -W{w.gccName} errors from here; use -Werror={w.gccName})"
  | "GCC" :: w :: _ =>
    if ["diagnostic", "system_header", "poison", "warning", "error", "push_options",
        "pop_options", "optimize", "unroll", "ivdep", "novector"].contains w then pure ()
    else warn pos "pragma.ignored" s!"#pragma {LeanCFrontend.Str.trim text} ignored"
  | "STDC" :: rest => stdcPragma pos place rest
  | _ => warn pos "pragma.ignored" s!"#pragma {LeanCFrontend.Str.trim text} ignored"

/-! ## Constant expressions -/

/-- Record a folded integer constant expression (`State.folds`). -/
def recordFold (e : AExpr) (v : Int) : ElabM Unit := do
  if (← get).opts.recordFolds then modify fun s => { s with folds := s.folds.push (e.toAst s.lowerCtx, v) }

/-- The value of an elaborated integer constant expression. -/
def constValue (e : AExpr) (what : String) : ElabM Int := do
  -- The expression gives its value only (`dropped`).
  dropped e
  let s ← get
  if !e.ty.ty.isInteger then
    fail e.loc "const.not-integer" s!"{what} must have integer type"
  match (evalIntConstExpr s e.toAstConst).run false with
  | .ok (v, ovf) =>
    if ovf then warn e.loc "const.overflow" "integer overflow in constant expression"
    else recordFold e v
    return v
  | .error (.notConstant p why) =>
    fail p "const.not-constant" s!"{what} is not an integer constant expression: it contains {why}"
  | .error (.divByZero p) =>
    fail p "const.div-by-zero" "division by zero in a constant expression"
  | .error (.unsupported p id msg) => fail p id msg

def constInt (H : Hooks) (e : Syntax.Expr) (what : String) : ElabM Int := do
  constValue (← H.rvalue e) what

/-- Keep the integer constant expression `e`, folded to `v`, as written at
`site` (`State.constExprs`, `TypedSource.ConstExpr`). -/
def keepConst (site : TypedSource.ConstSite) (e : AExpr) (v : Int) : ElabM Unit :=
  modify fun s => { s with constExprs := s.constExprs.push { site, expr := e, value := v } }

/-- `constInt`, of an expression the typed source tree keeps as written at
`site` (`keepConst`). -/
def keptConstInt (H : Hooks) (site : TypedSource.ConstSite) (e : Syntax.Expr) (what : String) :
    ElabM Int := do
  let x ← H.rvalue e
  let v ← constValue x what
  keepConst site x v
  return v

/-- The text of a string literal, as `strOfExpr?` takes it. -/
def strLitText (lit : StrLit) : String :=
  String.ofList (lit.elems.toList.filterMap fun (x : StrElem) => match x with
    | .unit u => some (Char.ofNat u)
    | .codePoint c => some (Char.ofNat c))

/-- `_Static_assert` (C11 6.7.10). -/
def staticAssert (H : Hooks) (loc : Syntax.Loc) (cond : Syntax.Expr) (msg : Option (Syntax.Loc × StrLit)) :
    ElabM Unit := do
  let v ← keptConstInt H .staticAssert cond "the static assertion"
  -- (The message as written, #514.)
  if let some (ml, m) := msg then
    keepWritten (.text "_Static_assert" 1 (strLitText m) ml.pos (.ofPair ml.first ml.last))
  let msg := msg.map (·.2)
  if v == 0 then
    let text := match msg with
      | some m => ": \"" ++ String.ofList (m.elems.toList.filterMap fun (x : StrElem) => match x with
          | .unit u => if u < 128 then some (Char.ofNat u) else none
          | .codePoint c => some (Char.ofNat c)) ++ "\""
      | none => ""
    error loc.pos "static-assert.failed" s!"static assertion failed{text}"

/-! ## Attributes -/

/-- A machine mode of the `mode` attribute that the frontend supports: an
integer mode, with the size in bytes it selects, or `SF` or `DF`, the
`float` and `double` modes. -/
inductive MachineMode where
  | int (bytes : Nat)
  | float (k : FloatKind)
  deriving Inhabited, BEq

/-- When an attribute that conflicts with GNU `noreturn` (`NoreturnAttr`)
applies to a function, so that GCC then ignores a later `noreturn`
(black-box tests of GCC 14, with `__builtin_has_attribute` and the
warnings; docs/AST.md, *Attributes*). Each attribute is ignored, with
a warning, where it does not apply, and then conflicts with nothing. -/
inductive NoreturnRivalCond where
  /-- `pure`, `const` and `returns_twice`: on every function. -/
  | always
  /-- `warn_unused_result`: on a function not returning `void`. -/
  | nonVoid
  /-- `malloc` without arguments: on a function returning a pointer. -/
  | pointer
  /-- `alloc_size` and `alloc_align`: on a function returning a pointer,
  when each argument (its value as an integer constant, `none` when it is
  not one) is the position of a parameter of an integer type other than
  `_Bool` (`Elab.rivalApplies`: any but 0 without a prototype). -/
  | params (idx : Array (Option Int))
  /-- `malloc` with a deallocator: on a function returning a pointer,
  when the deallocator's position argument, if given (`some none` when
  it is not an integer constant), is that of one of its parameters of a
  pointer type (any but 0 without a prototype). `ps`: the deallocator's
  parameters, `none` when it has no prototype. (GCC rejects a
  deallocator that is not a function, and one without a position that
  does not take a pointer first: `deallocOf`.) -/
  | dealloc (ps : Option (List QualType)) (idx : Option (Option Int))
  deriving Inhabited

/-- What a `noreturn`-related attribute is. -/
inductive NoreturnKind where
  /-- GNU `noreturn` (`__attribute__((noreturn))` or `[[gnu::noreturn]]`),
  which GCC ignores after a conflicting attribute. -/
  | gnu
  /-- The standard `[[noreturn]]` or `[[_Noreturn]]` (named), which no
  attribute conflicts with. -/
  | std (name : String)
  /-- An attribute that conflicts with GNU `noreturn` (named). -/
  | rival (name : String) (cond : NoreturnRivalCond)
  deriving Inhabited

/-- A `noreturn`-related attribute, where it was written, and whether in
C23 syntax (`[[...]]`), which decides where it appertains. -/
structure NoreturnAttr where
  kind : NoreturnKind
  pos : SrcPos
  c23 : Bool
  deriving Inhabited

/-- The attributes this frontend honours, gathered from an attribute list. -/
structure AttrInfo where
  aligned : Option Nat := none
  /-- The last `aligned` attribute's alignment: on a typedef, GCC takes
  the last one rather than the largest. -/
  lastAligned : Option Nat := none
  packed : Bool := false
  /-- The `noreturn` attributes and those that conflict with GNU
  `noreturn`, in order: for a declaration, the order GCC applies them in
  (`declOne`). -/
  noreturns : Array NoreturnAttr := #[]
  sectionName : Option String := none
  /-- Where the `section` attribute that gave `sectionName` was written. -/
  sectionPos : Option SrcPos := none
  aliasOf : Option String := none
  weak : Bool := false
  visibility : Option Visibility := none
  used : Bool := false
  alwaysInline : Bool := false
  noinline : Bool := false
  gnuInline : Bool := false
  tlsModel : Option TlsModel := none
  /-- The `mode` attributes: each machine mode, as written (`TI`, `SF`,
  ...), and where (the attribute's place), in the order they were
  processed. Where one declaration has several, `declModes` gives the order
  GCC applies them in. -/
  modes : Array (MachineMode × String × Loc) := #[]
  /-- The `mode` attributes among C23 attributes after a declaration's
  type specifiers, which appertain to the type (C23 6.7.2p5). -/
  typeModes : Array (MachineMode × String × Loc) := #[]
  /-- `common` (`some true`) or `nocommon` (`some false`), whichever came
  first: GCC ignores the other, with a warning. -/
  common : Option Bool := none
  /-- `transparent_union`, where it was written. -/
  transparentUnion : Option SrcPos := none
  /-- The first `retain` or `noinit`, with where it was written: ignored
  (with a warning), but not supported on an object under `-fcommon`, where
  GCC makes such a tentative definition an ordinary one in a section of its
  own rather than a common symbol (`Options.fcommon`). -/
  ownSection : Option (String × SrcPos) := none
  /-- A `deprecated` attribute (GNU or C23; #473), with its message if one
  had one, and where the last was written: the message is the last one
  given (GCC 14 keeps it when a later `deprecated` has none). -/
  deprecated : Option (Option String × SrcPos) := none
  /-- A `may_alias` attribute, where the first was written (docs/AST.md,
  *May-alias types*): on a declaration (or a type name, or a pointer
  declarator), it applies to the declared type (`applyMayAlias`); on a
  structure or union, to its definition (`Composite.mayAlias`). -/
  mayAlias : Option SrcPos := none
  deriving Inhabited

/-- Two `deprecated` attributes, `b` after `a` (`AttrInfo.deprecated`). -/
def mergeDeprecated : Option (Option String × SrcPos) → Option (Option String × SrcPos) →
    Option (Option String × SrcPos)
  | some (ma, _), some (mb, pb) => some (mb <|> ma, pb)
  | a, b => b <|> a

def AttrInfo.merge (a b : AttrInfo) : AttrInfo where
  aligned := match a.aligned, b.aligned with
    | some x, some y => some (max x y)
    | x, y => x <|> y
  lastAligned := b.lastAligned <|> a.lastAligned
  packed := a.packed || b.packed
  noreturns := a.noreturns ++ b.noreturns
  sectionName := b.sectionName <|> a.sectionName
  sectionPos := if b.sectionName.isSome then b.sectionPos else a.sectionPos
  aliasOf := b.aliasOf <|> a.aliasOf
  weak := a.weak || b.weak
  visibility := b.visibility <|> a.visibility
  used := a.used || b.used
  alwaysInline := a.alwaysInline || b.alwaysInline
  noinline := a.noinline || b.noinline
  gnuInline := a.gnuInline || b.gnuInline
  tlsModel := b.tlsModel <|> a.tlsModel
  modes := a.modes ++ b.modes
  typeModes := a.typeModes ++ b.typeModes
  common := a.common <|> b.common
  transparentUnion := a.transparentUnion <|> b.transparentUnion
  ownSection := a.ownSection <|> b.ownSection
  deprecated := mergeDeprecated a.deprecated b.deprecated
  mayAlias := a.mayAlias <|> b.mayAlias

/-- Whether `a` has no attributes: every field its default (ledger 72: most
declarations have none, and need no merging, `AttrInfo.isEmpty_eq`). -/
@[noinline] def AttrInfo.isEmpty (a : AttrInfo) : Bool :=
  a.aligned.isNone && a.lastAligned.isNone && !a.packed && a.noreturns.isEmpty &&
  a.sectionName.isNone && a.sectionPos.isNone && a.aliasOf.isNone && !a.weak &&
  a.visibility.isNone && !a.used && !a.alwaysInline && !a.noinline && !a.gnuInline &&
  a.tlsModel.isNone && a.modes.isEmpty && a.typeModes.isEmpty && a.common.isNone &&
  a.transparentUnion.isNone && a.ownSection.isNone && a.deprecated.isNone && a.mayAlias.isNone

theorem AttrInfo.isEmpty_eq {a : AttrInfo} (h : a.isEmpty = true) : a = {} := by
  cases a
  simp only [AttrInfo.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩ := h
  subst_vars
  rfl

theorem AttrInfo.merge_empty (a : AttrInfo) : a.merge {} = a := by
  cases a with
  | mk aligned lastAligned packed noreturns sectionName sectionPos aliasOf weak visibility used
      alwaysInline noinline gnuInline tlsModel modes typeModes common transparentUnion ownSection
      deprecated mayAlias =>
    cases aligned <;> cases deprecated <;>
      simp [AttrInfo.merge, mergeDeprecated] <;> rfl

/-- `AttrInfo.merge`, with nothing to do when `b` is empty. -/
def AttrInfo.mergeFast (a b : AttrInfo) : AttrInfo :=
  if b.isEmpty then a else a.merge b

@[csimp] theorem AttrInfo.merge_eq_mergeFast : @AttrInfo.merge = @AttrInfo.mergeFast := by
  funext a b
  unfold AttrInfo.mergeFast
  split
  · next h => rw [AttrInfo.isEmpty_eq h, AttrInfo.merge_empty]
  · rfl

/-- Whether the attributes have a `noreturn` (GNU or standard). -/
def AttrInfo.noreturn (a : AttrInfo) : Bool :=
  a.noreturns.any fun x => !(x.kind matches .rival ..)

/-- Warn about the `noreturn` attributes among `xs`, which are in a
position where they appertain to a type, as GCC 14 does, which ignores
them there ("'noreturn' attribute does not apply to types" for GNU
`noreturn`, and "'noreturn' attribute ignored" for the standard one). The
conflicting attributes have had their warning (`processAttr`). -/
def warnTypeNoreturns (xs : Array NoreturnAttr) : ElabM Unit := do
  for x in xs do
    match x.kind with
    | .gnu => warn x.pos "attr.ignored" "'noreturn' attribute does not apply to types"
    | .std n => warn x.pos "attr.ignored" s!"'{n}' attribute ignored"
    | .rival .. => pure ()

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

/-- Attributes that change the ABI, the type system or the program's
behaviour, so that ignoring them would silently miscompile. -/
def rejectedAttrs : List String :=
  ["ms_abi", "sysv_abi", "regparm", "vector_size", "hardbool", "strub",
   "scalar_storage_order", "stdcall", "fastcall", "thiscall", "cdecl", "vectorcall",
   "ms_struct", "gcc_struct", "interrupt", "naked", "ifunc", "cleanup", "constructor",
   "destructor", "weakref", "copy", "target", "target_clones", "ext_vector_type",
   "sseregparm", "force_align_arg_pointer", "no_caller_saved_registers",
   "no_callee_saved_registers", "symver",
   "musttail", "nocf_check", "indirect_branch", "function_return", "patchable_function_entry"]

/-- Whether the target is x86-64, whose GCC knows more attributes
(`x86AttrArities`). -/
def targetX86 : ElabM Bool := return (← target).arch == "x86_64"

/-- The arguments of a GNU attribute (`n`, normalised) whose number GCC 14
rejects (`gnuAttrArity?`), reported as GCC reports them; `c23` for the
`[[gnu::n]]` spelling, which GCC also checks as C23 syntax
(`c23AttrSyntaxError?`). Whether it was rejected. -/
def checkGnuArity (pos : SrcPos) (n : String) (args : AttrArgs) (c23 : Bool) : ElabM Bool := do
  let x86 ← targetX86
  if c23 then
    if let some m := c23AttrSyntaxError? (some "gnu") n args x86 then
      error pos "attr.bad-argument" m
      return true
  let some (lo, hi) := gnuAttrArity? n x86 | return false
  -- (GNU attributes always have expressions as arguments.)
  let count ← match args with
    | .none => pure 0
    | .exprs es => pure es.size
    | .tokens _ => return false
  if count < lo || hi.any (count > ·) then
    error pos "attr.bad-argument" s!"wrong number of arguments specified for '{n}' attribute"
    return true
  return false

/-- The arguments of a standard attribute (`n`, normalised) that GCC 14
rejects: its C23 syntax (`c23AttrSyntaxError?`), and for `deprecated`
and `nodiscard` anything but one string literal (#376). Whether it was
rejected. -/
def checkStdArity (pos : SrcPos) (n : String) (args : AttrArgs) : ElabM Bool := do
  if let some m := c23AttrSyntaxError? none n args (← targetX86) then
    error pos "attr.bad-argument" m
    return true
  if n == "deprecated" || n == "nodiscard" then
    match args with
    | .none | .exprs #[.string ..] => pure ()
    | _ =>
      error pos "attr.bad-argument" s!"attribute '{n}' needs one string literal"
      return true
  return false

/-- The error GCC 14 (black-box tests, x86-64 and AArch64) gives a GNU
attribute `n` (normalised) with the arguments `args` on the label `l`,
which it checks as a declaration's (after their number, `checkGnuArity`),
if it rejects it there: the identifier and the message (#550). `aligned`
and `warn_if_not_aligned`, "alignment may not be specified" (GCC 14
reports an argument that is not a power of 2, or not an integer constant,
as such instead; an error all the same); `section`; `strict_flex_array`; `mode` of a machine mode (an identifier),
whose type a label does not have;
`vector_size`; and `designated_init`, only for a structure. -/
def labelAttrError? (n : String) (args : AttrArgs) (l : String) : Option (String × String) :=
  match n with
  | "aligned" | "warn_if_not_aligned" =>
    some ("attr.label-attribute", s!"alignment may not be specified for '{l}'")
  | "section" => some ("attr.section-not-allowed", s!"section attribute not allowed for '{l}'")
  | "strict_flex_array" =>
    some ("attr.label-attribute", s!"'strict_flex_array' attribute may not be specified for '{l}'")
  | "mode" =>
    -- (Not for an argument that is not an identifier, which GCC ignores
    -- with a warning, `checkStmtAttrs`; Codex review of #550.)
    match args with
      | .exprs #[.ident _ m] => some ("attr.mode-type", s!"mode '{m}' applied to inappropriate type")
      | _ => none
  | "vector_size" => some ("attr.label-attribute", "invalid vector type for attribute 'vector_size'")
  | "designated_init" =>
    some ("attr.label-attribute", "'designated_init' attribute is only valid on 'struct' type")
  | _ => none

/-- Whether `labelAttrError?` rejects the attribute `n` on a label only when
its arguments are typed without error (`checkLabelAligned`). -/
def labelAlignAttr (n : String) : Bool := n == "aligned" || n == "warn_if_not_aligned"

/-- Check the attributes of a statement, which are otherwise ignored, as
GCC 14 does: the C23 syntax (`c23AttrSyntaxError?`), and, on a null
statement (`null`), the number of arguments of `assume`, which GCC
processes there (on another statement, `[[gnu::assume (x, y)]] return
x;`, it ignores it without counting them; it only warns about
`__attribute__((fallthrough(1)))`, and does not count the arguments of
the others: `[[gnu::section]];` is accepted). With `label`, the
attributes of a label, which GCC checks as a declaration's
(`checkGnuArity`, `checkStdArity`: `l: __attribute__((unused(1)));` and
`l: __attribute__((assume (x, y)));` are rejected), and those GCC 14
rejects on a label, with a number of arguments it accepts (`labelAttrError?`:
`l: __attribute__((section ("s")));` is "section attribute not allowed for
'l'", #550), but for `aligned` and `warn_if_not_aligned`, which
`checkLabelAligned` checks once their arguments are typed. -/
def checkStmtAttrs (attrs : Array Syntax.Attribute) (label : Option String := none)
    (null : Bool := false) : ElabM Unit := do
  let x86 ← targetX86
  for .mk loc ns name args std in attrs do
    let n := normAttrName name
    let gnuNs := ns == some "gnu" || ns == some "__gnu__"
    if let some l := label then
      if !std || gnuNs then
        if !(← checkGnuArity loc.pos n args std) then
          -- (`aligned` after its arguments are typed, `checkLabelAligned`.)
          if let some (id, m) := labelAttrError? n args l then
            if !labelAlignAttr n then error loc.pos id m
          else if n == "mode" then
            warn loc.pos "attr.ignored" "'mode' attribute ignored"
      else if ns.isNone then discard <| checkStdArity loc.pos n args
      continue
    if std then
      if let some m := c23AttrSyntaxError? ns name args x86 then
        error loc.pos "attr.bad-argument" m
        continue
    if null && (!std || gnuNs) && n == "assume" then
      let count := match args with | .exprs es => es.size | _ => 0
      if count != 1 then
        error loc.pos "attr.bad-argument" "wrong number of arguments specified for 'assume' attribute"
    if !std && n == "fallthrough" && !(args matches .none) then
      warn loc.pos "attr.ignored" "'fallthrough' attribute specified with a parameter"

/-- The `aligned` and `warn_if_not_aligned` attributes of the label `l`
(`labelAlignAttr`), which GCC 14 rejects (`labelAttrError?`) unless an
argument of theirs was in error (`l: __attribute__((aligned
(missing)));` is only "'missing' undeclared", where `section (missing)`
is also rejected; #550), or unless it is 0, which GCC 14 ignores with a
warning (`l: __attribute__((aligned (0)));`, Codex review of #550):
`failed` and `zero`, the indices in `attrs` of those whose arguments
were in error, and of those with an argument that is the integer
constant 0 (`keepAttrArgsFailing`). -/
def checkLabelAligned (attrs : Array Syntax.Attribute) (l : String) (failed zero : Array Nat) :
    ElabM Unit := do
  let x86 ← targetX86
  for h : k in [0:attrs.size] do
    let .mk loc ns name args std := attrs[k]
    let n := normAttrName name
    if !labelAlignAttr n || failed.contains k then continue
    if std && !(ns == some "gnu" || ns == some "__gnu__") then continue
    -- (After a number of arguments GCC rejects, `checkStmtAttrs`, none.)
    if std && (c23AttrSyntaxError? (some "gnu") n args x86).isSome then continue
    if let some (lo, hi) := gnuAttrArity? n x86 then
      let count := match args with
        | .exprs es => es.size
        | _ => 0
      if count < lo || hi.any (count > ·) then continue
    if zero.contains k then
      warn loc.pos "attr.ignored" "requested alignment '0' is not a positive power of 2"
      continue
    if let some (id, m) := labelAttrError? n args l then error loc.pos id m

/-- The value of an attribute's argument as an integer constant, if it is
one. It is typed as GCC types it, with its effects (an undeclared name is
an error, and an enumeration declared in it is in scope after it), and
kept as written, as the argument `index` of the attribute `attr`
(`TypedSource.WrittenPart.attrExpr`, #508). -/
def attrIntArg? (H : Hooks) (attr : String) (index : Nat) (e : Syntax.Expr) : ElabM (Option Int) := do
  let x ← H.rvalue e
  let v? ← if !x.ty.ty.isInteger then pure none else
    match (evalIntConstExpr (← get) x.toAstConst).run false with
    | .ok (v, _) => pure (some v)
    | .error _ => pure none
  keepWritten (.attrExpr attr index x v?)
  return v?

/-- Each of `xs`, `(attr, index, x)`: the argument `index` of a GNU `assume`
attribute (`__attribute__((assume (e)))`, `[[gnu::assume (e)]]`), typed by `x`, and kept as written, as the
argument `index` of `assume` (`TypedSource.WrittenPart.attrExpr`, with its
value when it is an integer constant; #520). GCC 14 types each argument
wherever the attribute is written, on a statement or a declaration, as an
expression that is not evaluated: a name not declared there is an error,
as is the address of a `register` object or of a label the function does
not define. Lowering drops it, as GCC does (at `-O0`; it otherwise only
assumes it), and typing it leaves the program as it was (`typedOnly`): it
uses no external symbol (`State.extUses`), takes no address
(`State.addrTaken`), what it declares is not the program's, and a
redeclaration in it of an object or a function (in a statement
expression) adds no declaration and no alignment to it (where GCC applies
an `aligned` attribute there: the frontend keeps lowering's output as it
was without the argument). The labels it defines, and the jumps and
label addresses in it, are kept for the function's checks at its end
(`Elab.finishBody`: a label used but not defined, a jump into a statement
expression), and the statement expressions it opens keep their numbers.
The arguments of a GNU `fallthrough` attribute are typed and kept
the same way, as the arguments `index` of `fallthrough` (`attr`; GCC 14
types them as it types `assume`'s, then warns that the attribute has
them, #544). The arguments `xs` (those of one attribute, or of all the
attributes of a statement) are typed in one scope, in order: a tag, an
enumerator or an implicit declaration of a function in one is in scope in
those after it, as in GCC (`fallthrough (sizeof (enum { K = 1 }), K)`).
Unlike in GCC, it is not in scope after them (as in C23 `va_start`'s
second argument): a use of it there is an error. An error in an argument
undoes it alone, and does not end the declaration or statement it is on
(as in GCC: `__attribute__((assume (u))) int y = 0;` declares `y`).
The indices in `xs` of the arguments in error (an error reported while
typing it), which GCC then does not process further, and of those that
are the integer constant 0 (`checkLabelAligned`, #550). -/
def keepAttrArgsFailing (xs : Array (String × Nat × ElabM AExpr)) :
    ElabM (Array Nat × Array Nat) := recovering (do
  let s0 ← get
  -- (The declarations in them are kept as written, `State.declaredTypesAll`.)
  modify fun s => { s with declaredTypesAll := true }
  let (c1?, failed, zero) ← tryCatch (do
    let (_, r) ← typedOnlyCore do
      let mut failed : Array Nat := #[]
      let mut zero : Array Nat := #[]
      for h : k in [0:xs.size] do
        let (attr, index, x) := xs[k]
        let sb ← get
        -- An argument in error is undone (but for its diagnostics), and
        -- the others are typed all the same.
        let ok ← recovering (do
          let r ← x
          let v? ← if !r.ty.ty.isInteger || r.cat != .rvalue then pure none else
            match (evalIntConstExpr (← get) r.toAstConst).run false with
            | .ok (v, _) => pure (some v)
            | .error _ => pure none
          keepWritten (.attrExpr attr index r v?)
          return ((← get).errors == sb.errors, v? == some 0))
          (do modify fun s1 => (sb.withDiagnosticsOf s1).withNamesOf s1; return (false, false))
        if !ok.1 then failed := failed.push k
        if ok.2 then zero := zero.push k
      return (none, ((← get).fn, failed, zero))
    pure r) fun e => do
      modify fun s => { s with declaredTypesAll := s0.declaredTypesAll }
      throw e
  modify fun s =>
    { s with extUses := s0.extUses, addrTaken := s0.addrTaken,
             -- (With the records of the prototypes' parameters that bounds
             -- kept in the arguments refer to, #546.)
             protoParams := ProtoParams.keepUsed s0.protoParams s.protoParams,
             declaredTypesAll := s0.declaredTypesAll,
             globals := s0.globals, functions := s0.functions, redeclarations := s0.redeclarations,
             fn := match s.fn, c1? with
               | some c, some c1 =>
                 some { c with labels := c1.labels, labelStmtExprs := c1.labelStmtExprs,
                               labelLives := c1.labelLives, gotos := c1.gotos,
                               gotoStmtExprs := c1.gotoStmtExprs, gotoLives := c1.gotoLives,
                               labelAddrs := c1.labelAddrs, computedGotos := c1.computedGotos,
                               nextStmtExpr := c1.nextStmtExpr }
               | f, _ => f }
  return (failed, zero)) (pure (Array.range xs.size, #[]))

/-- `keepAttrArgsFailing`, for the arguments alone. -/
def keepAttrArgs (xs : Array (String × Nat × ElabM AExpr)) : ElabM Unit :=
  discard <| keepAttrArgsFailing xs

/-- `keepAttrArgs` of one argument. -/
def keepAssumeArg (index : Nat) (x : ElabM AExpr) (attr : String := "assume") : ElabM Unit :=
  keepAttrArgs #[(attr, index, x)]

/-- Each argument of a GNU `assume` attribute (`args`), typed by `H.raw`
and kept (`keepAssumeArg`): GCC 14 types them all, whatever their number
(another number than one is an error where GCC processes the attribute,
`checkGnuArity`). -/
def keepAssumeArgs (H : Hooks) (args : AttrArgs) : ElabM Unit := do
  if let .exprs es := args then
    keepAttrArgs (es.mapIdx fun i e => ("assume", i, H.raw e))

/-- The arguments of the attributes `attrs`, which GCC 14 ignores where
they are, that it types there (`Syntax.ignoredAttrArgs`): typed by `raw`
and kept as written, in one scope (`keepAttrArgs`), as GNU `assume`'s are
(#548). -/
def keepIgnoredAttrArgs (raw : Syntax.Expr → ElabM AExpr) (attrs : Array Syntax.Attribute) :
    ElabM Unit := do
  let x86 ← targetX86
  let mut xs : Array (String × Nat × ElabM AExpr) := #[]
  for a in attrs do
    let .mk _ _ name _ _ := a
    for (i, e) in ignoredAttrArgs a x86 do xs := xs.push (normAttrName name, i, raw e)
  if !xs.isEmpty then keepAttrArgs xs

/-- The attributes `attrs` before the tag of a structure, union or
enumeration specifier without a body (`struct __attribute__ ((assume (1,
2))) T *p;`), but for the GNU ones (`__attribute__`, and `[[gnu::assume]]`),
which GCC 14 ignores there, silently, whatever they are, even when the
definition follows (`struct __attribute__((packed)) T; struct T { char c;
int i; };` is not packed, `struct __attribute__((hot (1))) T *p;` is
accepted), typing their arguments (`Syntax.ignoredAttrArgs`: an
undeclared name in `fallthrough`'s is an error; black-box tests, #520,
#548). Those of `assume` are typed as elsewhere (`keepAssumeArgs`); the
others in place, as an unevaluated operand is (their uses exempted, the
objects they declare dropped), as the frontend typed `aligned`'s there
before #548, so that a tag or an enumerator they declare is in scope
after them, as in GCC (`struct __attribute__((aligned (sizeof (enum { K
= 1 })))) T *p; int x = K;`, Codex review of #548), but at file scope
for the string literals and objects with static storage they make, which
are not the program's (`typedInPlace`: a file-scope compound literal in
one makes no object, as in GCC, #550). An argument in error does not end the
declaration. -/
def ignoredOfTagReference (H : Hooks) (attrs : Array Syntax.Attribute) :
    ElabM (Array Syntax.Attribute) := do
  let gnuNs (ns : Option String) : Bool := ns == some "gnu" || ns == some "__gnu__"
  let ignored (a : Syntax.Attribute) : Bool :=
    let .mk _ ns name _ std := a
    !std || (normAttrName name == "assume" && gnuNs ns)
  let x86 ← targetX86
  for a in attrs.filter ignored do
    let .mk _ ns name args std := a
    let n := normAttrName name
    if n == "assume" && (!std || gnuNs ns) then
      keepAssumeArgs H args
      continue
    for (i, e) in ignoredAttrArgs a x86 do
      recovering (do
        -- (At file scope, moving the objects with static storage it
        -- makes, a compound literal's, to the source-only storage, as GCC
        -- makes none: `typedInPlace`, #550. Not in a function, where a
        -- compound literal is automatic, and a statement expression may
        -- declare an object with linkage, which is the program's:
        -- `({ extern long x; 1; })` conflicts with a later `int x;`,
        -- Codex review of #550.)
        let typed := exemptUses (H.raw e) (fun _ => pure true)
        let x ← if (← get).fn.isNone then typedInPlace typed else do
          let x ← typed
          dropped x
          pure x
        let v? ← if !x.ty.ty.isInteger || x.cat != .rvalue then pure none else
          match (evalIntConstExpr (← get) x.toAstConst).run false with
          | .ok (v, _) => pure (some v)
          | .error _ => pure none
        keepWritten (.attrExpr n i x v?)) (pure ())
  return attrs.filter (!ignored ·)

/-- Keep the identifier argument `name` (at `l`, the identifier's place)
of the attribute `attr` as written, with the operators around the name
(`wrappers`; `TypedSource.WrittenPart.attrName`, #508). -/
def keepAttrName (attr : String) (index : Nat) (name : String) (l : Syntax.Loc)
    (wrappers : Array (String × TypedSource.Span) := #[]) : ElabM Unit :=
  keepWritten (.attrName attr index name wrappers l.pos (.ofPair l.first l.last))

/-- The deallocator a `malloc` attribute's first argument names (`f`,
`(f)`, `&f` or `*f`), as GCC 14 takes it (black-box tests): its
parameters and whether it is variadic, `none` for one without a
prototype. An argument that names no function is an error ("'malloc'
attribute argument 1 does not name a function"), an undeclared name is
one as in an expression; another form of argument, which GCC sometimes
accepts (`free + 0`), is not supported. -/
partial def deallocOf (H : Hooks) (pos : SrcPos) (e : Syntax.Expr)
    (wrappers : Array (String × TypedSource.Span) := #[]) : ElabM (Option (List QualType × Bool)) := do
  let notFunction {α} : ElabM α :=
    fail pos "attr.bad-argument" "'malloc' attribute argument 1 does not name a function"
  let span (l : Syntax.Loc) : TypedSource.Span := .ofPair l.first l.last
  match e with
  | .paren l e' => deallocOf H pos e' (wrappers.push ("paren", span l))
  | .unary l .addrOf e' => deallocOf H pos e' (wrappers.push ("addrOf", span l))
  | .unary l .deref e' => deallocOf H pos e' (wrappers.push ("deref", span l))
  | .ident l n =>
    -- (The name, with the operators written around it, #508.)
    let keep : ElabM Unit := keepAttrName "malloc" 0 n l wrappers
    match ← lookupOrdinary n with
    | some (.function idx) =>
      match (← get).functions[idx]? with
      | some f =>
        keep
        let .mk _ ps v proto := f.type
        return if proto then some (ps, v) else none
      | none => notFunction
    | some _ => notFunction
    | none =>
      -- GCC's built-in `__builtin_free`, which glibc's headers name.
      if n == "__builtin_free" then
        keep
        return some ([.mk (.pointer (.mk .void {} none)) {} none], false)
      if n.startsWith "__builtin_" then
        fail pos "unsupported.attribute"
          s!"a 'malloc' attribute naming the built-in function '{n}' as its deallocator is not supported"
      discard <| H.rvalue e
      notFunction
  | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr .. => notFunction
  | _ =>
    fail pos "unsupported.attribute"
      "a 'malloc' attribute whose deallocator is not written as the name of a function is not supported"

/-- C23 standard attributes, which need no warning when ignored. -/
def standardAttrs : List String :=
  ["deprecated", "fallthrough", "maybe_unused", "nodiscard", "noreturn", "_Noreturn",
   "unsequenced", "reproducible"]

def strOfExpr? : Syntax.Expr → Option String
  | .string _ lit =>
    some (String.ofList (lit.elems.toList.filterMap fun (x : StrElem) => match x with
      | .unit u => some (Char.ofNat u)
      | .codePoint c => some (Char.ofNat c)))
  | .paren _ e => strOfExpr? e
  | _ => none

def isPow2 (n : Nat) : Bool := n > 0 && n &&& (n - 1) == 0

/-- The spans of the parentheses around `e`, outermost first, after `acc`. -/
def parenSpans (acc : Array TypedSource.Span) : Syntax.Expr → Array TypedSource.Span
  | .paren l x => parenSpans (acc.push (.ofPair l.first l.last)) x
  | _ => acc

/-- Keep the string literal argument `index` of the attribute `attr`, the
argument `e`, whose text is `value`, as written
(`TypedSource.WrittenPart.text`, #514). -/
def keepAttrText (attr : String) (index : Nat) (e : Syntax.Expr) (value : String) : ElabM Unit := do
  let l := (Syntax.Expr.initString? e).map (·.1) |>.getD e.loc
  keepWritten (.text attr index value l.pos (.ofPair l.first l.last))
  -- And the parentheses around it (`section ((".s"))`, the Codex review).
  let ps := parenSpans #[] e
  if !ps.isEmpty then keepWritten (.parens ps)

def processAttr (H : Hooks) (site : AttrSite) (info : AttrInfo) (a : Syntax.Attribute) :
    ElabM AttrInfo := do
  let .mk loc ns name args std := a
  let pos := loc.pos
  let gnuNs := ns == some "gnu" || ns == some "__gnu__"
  if std && !gnuNs then
    -- `[[__noreturn__]]` is `[[noreturn]]` (C23 6.7.13.2p4).
    let sn := normAttrName name
    if ns.isNone && standardAttrs.contains sn then
      if ← checkStdArity pos sn args then return info
      if sn == "noreturn" || sn == "_Noreturn" then
        return { info with noreturns := info.noreturns.push ⟨.std sn, pos, true⟩ }
      if sn == "deprecated" then
        -- GCC 14 ignores it on a pointer or array declarator, with a
        -- warning, and on a statement.
        if site == .pointer then
          warn pos "attr.ignored" "'deprecated' attribute ignored"
          return info
        if site == .statement then return info
        let msg := match args with | .exprs #[e] => strOfExpr? e | _ => none
        if let (.exprs #[e], some m) := (args, msg) then keepAttrText sn 0 e m
        return { info with deprecated := mergeDeprecated info.deprecated (some (msg, pos)) }
      -- (The message of `nodiscard`, which typing does not read, as
      -- written, #514.)
      if sn == "nodiscard" && site != .statement then
        if let .exprs #[e] := args then
          if let some m := strOfExpr? e then keepAttrText sn 0 e m
      return info
    warn pos "attr.ignored" s!"attribute '{(ns.map (· ++ "::")).getD ""}{name}' ignored"
    return info
  let n := normAttrName name
  -- (`assume`'s arguments are typed whatever their number, #520.)
  if n == "assume" then keepAssumeArgs H args
  if ← checkGnuArity pos n args std then return info
  let rival (cond : NoreturnRivalCond) : ElabM AttrInfo := do
    warn pos "attr.ignored" s!"attribute '{n}' ignored"
    return { info with noreturns := info.noreturns.push ⟨.rival n cond, pos, std⟩ }
  let strArg : ElabM String := do
    match args with
    | .exprs #[e] => match strOfExpr? e with
      | some s => keepAttrText n 0 e s; pure s
      | none => fail pos "attr.bad-argument" s!"attribute '{n}' needs a string argument"
    | _ => fail pos "attr.bad-argument" s!"attribute '{n}' needs a string argument"
  if rejectedAttrs.contains n then
    fail pos "unsupported.attribute" s!"attribute '{n}' is not supported"
  match n with
  | "aligned" =>
    let v ← match args with
      | .none | .exprs #[] => pure (← target).biggestAlignment
      | .exprs #[e] =>
        let v ← keptConstInt H .aligned e "the alignment"
        if v ≤ 0 || !isPow2 v.toNat then
          fail pos "attr.bad-alignment" "requested alignment is not a positive power of 2"
        pure v.toNat
      | _ => fail pos "attr.bad-argument" "wrong number of arguments specified for 'aligned' attribute"
    if site == .typedef then
      fail pos "unsupported.attribute" "attribute 'aligned' on a typedef is not supported"
    if site == .param || site == .enum || site == .enumerator then
      fail pos "unsupported.attribute" "attribute 'aligned' is not supported here"
    return { info with aligned := some (max v (info.aligned.getD 1)), lastAligned := some v }
  | "packed" =>
    match site with
    | .composite => return { info with packed := true }
    | .member => return { info with packed := true }
    | .enum => return { info with packed := true }
    | _ =>
      warn pos "attr.ignored" "attribute 'packed' ignored here"
      return info
  | "noreturn" => return { info with noreturns := info.noreturns.push ⟨.gnu, pos, std⟩ }
  | "assume" =>
    -- GCC 14 types the arguments on a declaration too (above), and
    -- ignores the attribute there (#520).
    warn pos "attr.ignored" s!"attribute '{n}' ignored"
    return info
  | "pure" | "const" | "returns_twice" => rival .always
  | "warn_unused_result" => rival .nonVoid
  | "malloc" =>
    match args with
    | .exprs #[d] =>
      -- Without a position, the deallocator must take a pointer first
      -- (GCC 14 rejects it otherwise).
      let dp ← deallocOf H pos d
      let bad (have_ : String) : ElabM AttrInfo := do
        error pos "attr.bad-argument"
          s!"'malloc' attribute argument 1 must take a pointer type as its first argument{have_}"
        return info
      match dp with
      | some (p :: _, _) =>
        if !(p.ty matches .pointer _) then return ← bad s!"; have '{← showType (.mk p.ty {} none)}'"
      | some ([], false) => return ← bad "; have 'void'"
      | _ => return ← bad ""
      rival (.dealloc (dp.map (·.1)) none)
    | .exprs #[d, i] =>
      let dp ← deallocOf H pos d
      rival (.dealloc (dp.map (·.1)) (some (← attrIntArg? H n 1 i)))
    | _ => rival .pointer
  | "alloc_size" | "alloc_align" =>
    let es := match args with | .exprs es => es | _ => #[]
    rival (.params (← es.mapIdxM fun i e => attrIntArg? H n i e))
  | "section" => return { info with sectionName := some (← strArg), sectionPos := some pos }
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
    if site != .decl && site != .member && site != .param then
      fail pos "unsupported.attribute" "attribute 'mode' is not supported here"
    let (m, keep) ← match args with
      | .exprs #[e] =>
        -- (Not in parentheses, which GCC 14 takes as an expression: `QI`
        -- undeclared, the Codex review of #514.)
        match e with
        -- (The machine mode as written, #508.)
        | .ident l m => pure (normAttrName m, keepAttrName n 0 m l)
        | _ => fail pos "attr.bad-argument" "attribute 'mode' needs a machine mode"
      | _ => fail pos "attr.bad-argument" "attribute 'mode' needs a machine mode"
    let t ← target
    let mm ← match m with
      | "QI" | "byte" => pure (MachineMode.int 1)
      | "HI" => pure (.int 2)
      | "SI" => pure (.int 4)
      | "DI" => pure (.int 8)
      | "TI" => pure (.int 16)
      | "word" | "pointer" => pure (.int t.pointer.size)
      | "SF" => pure (.float .float)
      | "DF" => pure (.float .double)
      -- A mode the frontend does not know (another floating format, a
      -- vector, `unwind_word`): never supported, so `profile.mode` with
      -- `--reject=mode`.
      | _ =>
        if ← inSystemHeader pos then fail pos "unsupported.attribute" s!"attribute 'mode({m})' is not supported"
        failUnsupported pos .modeAttr "unsupported.attribute" s!"attribute 'mode({m})' is not supported"
    keep
    return { info with modes := info.modes.push (mm, m, loc) }
  | "common" | "nocommon" =>
    -- On objects (GCC manual, *Common Variable Attributes*); see
    -- `declareObject`.
    let c := n == "common"
    if site != .decl then
      warn pos "attr.ignored" s!"'{n}' attribute ignored"
      return info
    match info.common with
    | some c' =>
      if c' != c then
        warn pos "attr.ignored" s!"ignoring attribute '{n}' because it conflicts with attribute '{if c' then "common" else "nocommon"}'"
      return info
    | none => return { info with common := some c }
  | "transparent_union" =>
    -- On a union's definition (`composite`), or on a typedef's declarator
    -- (`decl`, checked by `declOne`); GCC ignores it elsewhere, with a
    -- warning, and so changes nothing that it would not reject.
    if site != .composite && site != .decl then
      fail pos "unsupported.attribute" "attribute 'transparent_union' is only supported on a union definition or a typedef"
    return { info with transparentUnion := some pos }
  | "deprecated" =>
    -- Without an argument, or with a string literal, its message (GCC 14
    -- rejects anything else; `checkGnuArity` counts the arguments).
    let msg ← match args with
      | .none | .exprs #[] => pure none
      | .exprs #[e] => match strOfExpr? e with
        | some m => keepAttrText n 0 e m; pure (some m)
        | none => fail pos "attr.bad-argument" "deprecated message is not a string"
      | _ => fail pos "attr.bad-argument" "wrong number of arguments specified for 'deprecated' attribute"
    match site with
    | .statement =>
      warn pos "attr.ignored" s!"attribute '{n}' ignored"
      return info
    | .pointer =>
      -- On a pointer declarator GCC 14 makes the pointer type deprecated,
      -- which this frontend does not model: ignored, with a warning, and
      -- not supported where a use of the type would be an error.
      let st := (← get).opts.warningState .deprecatedDeclarations
      if st.enabled && st.asError == some true && !(← get).opts.noWarnings then
        fail pos "unsupported.attribute"
          "attribute 'deprecated' on a pointer declarator is not supported with -Werror=deprecated-declarations"
      warn pos "attr.ignored" s!"attribute '{n}' ignored"
      return info
    | _ => return { info with deprecated := mergeDeprecated info.deprecated (some (msg, pos)) }
  | "may_alias" =>
    -- GCC 14 ignores it on a statement and an enumerator, silently.
    if site == .statement || site == .enumerator then
      warn pos "attr.ignored" s!"attribute '{n}' ignored"
      return info
    return { info with mayAlias := info.mayAlias <|> some pos }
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
    if n == "retain" || n == "noinit" then
      return { info with ownSection := info.ownSection <|> some (n, pos) }
    return info

/-- The attributes after a structure, union or enumeration's closing brace,
without the C23 `deprecated` ones, which GCC 14 ignores there with a
warning. -/
def dropStdDeprecated (attrs : Array Syntax.Attribute) : ElabM (Array Syntax.Attribute) := do
  let mut out := #[]
  for a in attrs do
    let .mk loc ns name args std := a
    if std && ns.isNone && normAttrName name == "deprecated" then
      if !(← checkStdArity loc.pos "deprecated" args) then
        warn loc.pos "attr.ignored" "'deprecated' attribute ignored"
    else out := out.push a
  return out

def processAttrs (H : Hooks) (site : AttrSite) (attrs : Array Syntax.Attribute)
    (info : AttrInfo := {}) : ElabM AttrInfo :=
  attrs.foldlM (processAttr H site) info

/-- The type a `mode` attribute gives (GCC manual, *Common Variable Attributes*,
probed with `_Generic` against GCC 11, 13 and 15). An integer mode gives
the integer type of that width with the same signedness, as GCC chooses it
(signed char, short, int, long, `__int128`, and their unsigned versions;
plain `char` has the target's signedness); `SF` and `DF` give `float` and
`double`, from any real floating type. GCC rejects a floating mode on any
other type, and an integer mode on a floating type (`attr.mode-type`). -/
partial def modeType (t : QualType) (mode : MachineMode × String × Loc) : ElabM QualType := do
  let (mm, name, l) := mode
  let pos := l.pos
  let tg ← target
  let inappropriate : ElabM QualType :=
    fail pos "attr.mode-type" s!"mode '{name}' applied to inappropriate type"
  -- On an atomic scalar type the mode applies to the scalar, and the result
  -- is atomic (GCC 14: `_Atomic int __attribute__((mode(QI)))` is `_Atomic
  -- signed char`).
  if let .atomic b _ _ := t.ty then
    if !(b matches .composite _) then
      let r ← modeType (.mk b {} none) mode
      match atomicOf? (← get) r.ty with
      | some a => return .mk a t.quals none
      | none => fail pos "unsupported.attribute" "attribute 'mode' on this atomic type is not supported"
  match mm with
  | .float k =>
    match t.ty with
    | .float _ => return .mk (.float k) t.quals none
    | _ => inappropriate
  | .int bytes =>
  match t.ty with
  | .int k =>
    if k == .bool then fail pos "unsupported.attribute" "attribute 'mode' on _Bool is not supported"
    let cands := if tg.isSigned k then [IntKind.schar, .short, .int, .long, .int128]
      else [IntKind.uchar, .ushort, .uint, .ulong, .uint128]
    match cands.find? (fun c => (tg.intLayout c).size == bytes) with
    | some c =>
      if c == .int128 || c == .uint128 then profileCheck pos .int128 "attribute 'mode'"
      return .mk (.int c) t.quals none
    | none => fail pos "unsupported.attribute" "no integer type has the size 'mode' asks for"
  | .float _ | .complex _ => inappropriate
  | _ => fail pos "unsupported.attribute" "attribute 'mode' on a non-integer type is not supported"

/-- The `mode` attributes of a declaration, in the order GCC applies them
(GCC 11 and 15, probed with `_Generic`): those of C23 attributes after
the type specifiers, which apply to the type, then the declarator's, then
those after it, then those before a declarator other than the first
(`lead`), then the specifiers' (`Specs.attrs`, whose own order `elabSpecs`
gives). Each applies to the type the ones before it give, so the last
one gives the type, and each must suit its type
(`int __attribute__((mode(QI))) x __attribute__((mode(HI)))` is a
`signed char`). -/
def declModes (specs decl : AttrInfo) (after : AttrInfo := {}) (lead : AttrInfo := {}) :
    Array (MachineMode × String × Loc) :=
  specs.typeModes ++ decl.modes ++ after.modes ++ lead.modes ++ specs.modes

/-- Apply `mode` attributes in turn (`modeType`), rejecting them with
`--reject=mode` when together they change the type (#114): not when they
give the type they apply to, as `mode(SI)` does on `int`, nor in a system
header (glibc's `register_t` is `int` with `mode(word)`), whose
declarations the AST records with the types they get. When they change
the type, the type they apply to is kept as written, with its typedef
names, at the place of the last of them
(`TypedSource.WrittenPart.modeBase`, #518). -/
def applyMode (t : QualType) (modes : Array (MachineMode × String × Loc)) : ElabM QualType := do
  let some (_, name, l) := modes.back? | return t
  let pos := l.pos
  let mut r := t
  for m in modes do r ← modeType r m
  if r.ty == t.ty then
    -- A mode that gives the type it applies to keeps its typedef name
    -- (`I a __attribute__((mode(SI)))` with `typedef int I;` is written
    -- `I`; `docs/AST.md`, *Typedef names*).
    return t
  if !(← inSystemHeader pos) then profileCheck pos .modeAttr s!"attribute 'mode({name})'"
  keepWritten (.modeBase t pos (.ofPair l.first l.last))
  return r

/-- The first `may_alias` among the attributes of a declaration (or a type
name), each of which applies to the declared type, wherever written: in
the specifiers (every declarator's), before the declarator, at its
identifier or after it (GCC 14, black-box tests: `typedef double
__attribute__((may_alias)) *P, Q;` gives both `P` and `Q` the attribute,
on the pointer type for `P`). -/
def declMayAlias (specs decl : AttrInfo) (after : AttrInfo := {}) (lead : AttrInfo := {}) :
    Option SrcPos :=
  decl.mayAlias <|> after.mayAlias <|> lead.mayAlias <|> specs.mayAlias

/-- Apply a `may_alias` attribute written at `pos` to the type `t`
(`Quals.mayAlias`; docs/AST.md, *May-alias types*), as GCC 14 applies it
(black-box tests): to a scalar, pointer or `void` type, atomic or not, it
gives the flag; on a structure, union or enumerated type, which only its
definition can make `may_alias`, GCC ignores it, with a warning ("ignoring
attributes applied to 'struct S' after definition"), as this does. On an
array type, GCC applies it to the array without its elements, and honours
it for some accesses to an element and not others (`(*p)[0]` for `A *p`,
not `(*q)[0][0]` for an array `B` of `A`, nor `s->m[0]` for a member `m`
of type `A`): not supported. On a function type, which GCC accepts
silently, it changes no access (no lvalue has a function type), and is
ignored, with a warning. -/
def applyMayAlias (t : QualType) (pos : Option SrcPos) : ElabM QualType := do
  let some p := pos | return t
  match t.ty.nonAtomic with
  | .composite _ | .enum _ =>
    warn p "attr.ignored" s!"ignoring attributes applied to '{← showType t.unqual}' after definition"
    return t
  | .array .. => fail p "unsupported.attribute" "attribute 'may_alias' on an array type is not supported"
  | .function _ =>
    warn p "attr.ignored" "attribute 'may_alias' ignored on a function type"
    return t
  | _ =>
    modify fun s => { s with mayAliasSeen := true }
    return t.withQuals { t.quals with mayAlias := true }

/-- GCC rejects a `section` attribute on a parameter or a member. -/
def rejectSection (a : AttrInfo) (name : Option (String × SrcPos)) : ElabM Unit := do
  if let (some _, some pos) := (a.sectionName, a.sectionPos) then
    let what := match name with | some (n, _) => s!"'{n}'" | none => "an unnamed declaration"
    fail pos "attr.section-not-allowed" s!"section attribute not allowed for {what}"

/-- GCC ignores these attributes on a parameter, with a warning (#140):
`weak`, `alias`, `visibility`, `used`, `tls_model`, `always_inline`,
`noinline` and `gnu_inline`, and `noreturn` unless the parameter is a
function (pointer), which `noreturn` may describe. `a` holds every
attribute of the parameter `t`, at `pos`. -/
def warnIgnoredParamAttrs (a : AttrInfo) (t : QualType) (pos : SrcPos) : ElabM Unit := do
  let fn := match t.ty with
    | .pointer q => (q.ty matches .function _)
    | .function _ => true
    | _ => false
  let ignored := [("weak", a.weak), ("alias", a.aliasOf.isSome), ("visibility", a.visibility.isSome),
    ("used", a.used), ("tls_model", a.tlsModel.isSome), ("noreturn", a.noreturn && !fn),
    ("always_inline", a.alwaysInline), ("noinline", a.noinline), ("gnu_inline", a.gnuInline)]
  for (n, b) in ignored do
    if b then warn pos "attr.ignored" s!"'{n}' attribute ignored on a parameter"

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
(C11 6.7.3p9); the typedef name the array type was written with is kept. -/
partial def qualify (t : QualType) (q : Quals) : QualType :=
  if q.isNone && !q.mayAlias then t
  else match t.ty with
    | .array e n => .mk (.array (qualify e q) n) { align := t.quals.align } t.written
    | _ => t.addQuals q

/-- `qualify t q`, but `t` itself when qualifying it changes nothing: an
array type without qualifiers of its own, nor on the array types along
its chain, whose element type below them has every qualifier of `q`
(`TypeMemo.ChainInfo.elemQuals`, `innerQuals`), as in `typedef const A1
A2[1]` with `typedef const A0 A1[1]`. Decided through the memo of the
array types formed (`State.chains`), in constant time: so a chain of
typedefs each qualifying the one before shares its element types rather
than copying the chain at each level (quadratic in its length, issue
#260). -/
def qualifyShared (t : QualType) (q : Quals) : ElabM QualType := do
  if q.isNone && !q.mayAlias then return t
  if let .array .. := t.ty then
    if t.quals.isNone && !q.mayAlias then
      let i := Ast.TypeMemo.chainOf (← get).chains t.ty
      if !i.innerQuals && i.elemQuals.includes q then return t
  return qualify t q

/-- The layout of an atomic structure or union type `t`, as GCC lays it
out: GCC keeps one variant of the type per qualifier set and typedef name
(that of the type the qualifiers or `_Atomic` were applied to), laid out
when first formed: with the base's own size and alignment while the base
is incomplete, recorded as 0 until the end of the translation unit
(`Link.fixAtomics`), and with the usual atomic layout once it is complete
(docs/AST.md, *Atomic types*). `record` notes the variant as formed (the
type of declaration specifiers); otherwise it is only looked up. Two
variants with the same qualifiers and different layouts (one formed
through a typedef name after the base was completed, another without
before) are not supported. -/
def atomicVariant (t : QualType) (record : Bool) (pos : SrcPos) : ElabM QualType := do
  let .atomic b@(.composite id) _ _ := t.ty | return t
  let cv := (id, t.quals.const, t.quals.volatile)
  let key := (id, t.quals.const, t.quals.volatile, t.written.getD "")
  let st ← get
  let early ← match st.atomicVariants[key]? with
    | some e => pure e
    | none => do
      let e := !(← isComplete b)
      if record then
        if let some e' := st.atomicVariantsCV[cv]? then
          if e' != e then
            fail pos "unsupported.atomic-variant"
              "atomic versions of a structure or union with the same qualifiers and different alignments are not supported"
        modify fun s => { s with
          atomicVariants := s.atomicVariants.insert key e
          atomicVariantsCV := if s.atomicVariantsCV.contains cv then s.atomicVariantsCV else s.atomicVariantsCV.insert cv e
          earlyAtomics := if e then s.earlyAtomics.insert id else s.earlyAtomics }
      pure e
  if early then return .mk (.atomic b 0 0) t.quals t.written
  match atomicOf? (← get) b with
  | some a => return .mk a t.quals t.written
  | none => return .mk (.atomic b 0 0) t.quals t.written

/-- The atomic version of a type (C11 6.7.2.4, 6.7.3p3): not of an array or
function type, and, on this target, only of a complete type, whose size
and alignment the atomic type records. The qualifiers of `t` stay outside.
An atomic type stays as it is (the `_Atomic` qualifier may be repeated). -/
def makeAtomic (t : QualType) (pos : SrcPos) (record : Bool := false) : ElabM QualType := do
  profileCheck pos .atomics "_Atomic"
  match t.ty with
  | .atomic .. => return t
  | .array .. => fail pos "decl.atomic-array" "'_Atomic' applied to an array type"
  | .function _ => fail pos "decl.atomic-function" "'_Atomic' applied to a function type"
  | ty =>
    -- A structure or union: laid out as the variant GCC keeps for its
    -- qualifiers and typedef name (`atomicVariant`, which the declaration
    -- specifiers apply again with their qualifiers; `_Atomic(T)` forms the
    -- unqualified one, `record`, as GCC does).
    if let .composite _ := ty then
      return ← atomicVariant (.mk (.atomic ty 0 0) t.quals t.written) record pos
    match atomicOf? (← get) ty with
    | some a => return .mk a t.quals none
    | none => fail pos "unsupported.atomic-incomplete" "'_Atomic' of an incomplete type is not supported"

/-- `restrict` only on pointers to object types (C11 6.7.3p2), checked where
the qualifier ends up: on the elements of an array type (`restrict A`, with
`A` a typedef of an array, qualifies the elements, C11 6.7.3p9). -/
def checkRestrict (t : QualType) (pos : SrcPos) : ElabM Unit := do
  -- The first type with `restrict` along the chain of arrays (through the
  -- memo of the array types formed, `State.chains`: in constant time, not
  -- in time proportional to the chain, issue #239).
  let t ← if t.quals.restrict then pure (some t)
    else if let .array .. := t.ty then pure (Ast.TypeMemo.chainOf (← get).chains t.ty).restrictElem
    else pure none
  if let some t := t then
    match t.ty.nonAtomic with
    | .pointer p => if p.ty.isFunction then
        error pos "decl.restrict" "restrict requires a pointer to an object type"
    | _ => error pos "decl.restrict" "restrict requires a pointer type"

/-- A type without its qualifiers, also those of array elements, which are
the array type's own (C11 6.7.3p9), and `_Atomic`: what C23 `typeof_unqual`
gives. An aligned typedef's alignment (`Quals.align`) stays when there
is no qualifier to remove, and goes with them otherwise, as in GCC. -/
partial def unqualDeep (t : QualType) : QualType :=
  match t.ty with
  | .array e n =>
    -- The array type's alignment stays if no element is qualified.
    .mk (.array (unqualDeep e) n) { align := if qualifiedDeep e then 0 else t.quals.align } none
  -- `may_alias` stays (GCC 14: `typeof_unqual (const D)` and
  -- `typeof_unqual (_Atomic D)` are `may_alias`).
  | .atomic .. => t.unqualNonAtomic.withQuals { mayAlias := t.quals.mayAlias }
  | _ => if t.quals.isNone then t else t.unqualNonAtomic.withQuals { mayAlias := t.quals.mayAlias }
where
  /-- Whether `typeof_unqual` removes something from `t`. -/
  qualifiedDeep (t : QualType) : Bool :=
    match t.ty with
    | .array e _ => qualifiedDeep e
    | .atomic .. => true
    | _ => !t.quals.isNone

/-- A qualified function type without its qualifiers, and a pointer to
one as the unqualified pointer to the unqualified function type (its own
qualifiers go too): the type GCC gives the C23 `typeof` and
`typeof_unqual` (not `__typeof__`) and the controlling expression of
`_Generic` (black-box tests of GCC 14; #384). `const FT * const p` gives
`FT *`, and so does an atomic one, `_Atomic(const FT *) p` (not atomic;
`_Atomic(FT *)` stays atomic). Any other type is unchanged, also a pointer
to a pointer to a qualified function type. -/
def dropFnQuals (t : QualType) : QualType :=
  let qualFn (p : QualType) : Bool := p.ty.isFunction && !p.quals.cvr.isNone
  match t.ty with
  | .function _ => if t.quals.cvr.isNone then t else t.unqual
  | .pointer p | .atomic (.pointer p) _ _ => if qualFn p then .ofType (.pointer p.unqual) else t
  | _ => t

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
  /-- GCC's `__auto_type`: `type` is a placeholder (an unqualified `int`);
  the declarator's initialiser gives the type, to which `autoQuals` and
  (if `autoAtomic` gives its place) `_Atomic` are applied. -/
  autoType : Bool := false
  autoQuals : Quals := {}
  autoAtomic : Option Loc := none
  /-- The largest `_Alignas` alignment, if any (0 means none was given). -/
  alignas : Option Nat := none
  attrs : AttrInfo := {}
  pos : SrcPos
  /-- What makes each declarator of the declaration a use of a deprecated
  entity, as GCC 14 has it (#473): a typedef name that is deprecated, or
  else the structure, union or enumeration the specifiers give, if its tag
  is (`warnSpecDeprecated`). -/
  typeDeprecated : Option DeprecatedInfo := none
  deriving Inhabited

/-- Warn about the declarator at `pos` of a declaration with the specifiers
`s`, as a use of what they name, if it is deprecated (`Specs.typeDeprecated`). -/
def warnSpecDeprecated (s : Specs) (pos : SrcPos) : ElabM Unit := do
  if let some info := s.typeDeprecated then warnDeprecated pos info

/-- Parameter information from a function declarator. -/
structure ParamInfo where
  name : Option String
  /-- The declared type (before adjustment), for the definition's body. -/
  declared : QualType
  /-- The adjusted type, as it appears in the function type. -/
  adjusted : QualType
  pos : SrcPos
  /-- Declared `register`, so its address may not be taken. -/
  register : Bool := false
  /-- The hidden bounds of the variable length array declarators of the
  parameter, with their size expressions, which a definition evaluates
  on entry (6.9.1p10). -/
  bounds : Array (String × AExpr × SrcPos) := #[]
  /-- The `[*]` declarators in the parameter's declaration, also in type
  names in its sizes (`sizeof (int[*])`), not in those of a nested
  parameter list. -/
  stars : Array SrcPos := #[]
  /-- Whether the outermost array derivation has `static`, `[static n]`
  (C11 6.7.6.3p7; `Ast.OuterBound.static`). -/
  outerStatic : Bool := false
  /-- Whether a later parameter's declarator takes its address
  (`LocalVar.notRegisterable`, `ProtoParams`). -/
  addrTaken : Bool := false
  /-- Declared `deprecated`, with the message if any (#473): in a
  definition, its uses in the body are diagnosed. -/
  deprecated : Option (Option String) := none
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
  /-- Whether `_Atomic` is among those qualifiers (the adjusted pointer is
  then atomic, C11 6.7.6.3p7), at this position. -/
  arrayAtomic : Option SrcPos := none
  /-- Whether that derivation has `static` (`[static n]`): its length is
  the minimum number of elements the argument provides access to
  (6.7.6.3p7). -/
  arrayStatic : Bool := false
  attrs : AttrInfo := {}
  /-- How many of `attrs.noreturns`, at the start, are the name's own (of
  C23 attributes after it): those of the declarator's parts follow them,
  from the outermost part to the innermost (`Declared.addNoreturns`). -/
  nameNoreturns : Nat := 0
  /-- For the same case, the enumeration constants and tags declared in the
  parameter list, which a function definition's body also sees (C11
  6.2.1p4). -/
  paramScope : Array (String × OrdBinding) × Array (String × TagBinding) := (#[], #[])
  /-- For the same case, the alignment of the result type the declarator
  derives the function from (`Quals.align`, 0 for none), which the
  function type does not keep (`Scope.resultAligns`, #548); `none` for a
  function type that the declarator does not derive (`F f;`). -/
  resultAlign : Option Nat := none
  deriving Inhabited

/-- Add the `noreturn`-related attributes `xs` of a part of the declarator
that encloses the parts `r` has them from, which GCC applies before
those, and after the name's own (GCC 14, black-box tests). -/
def Declared.addNoreturns (r : Declared) (xs : Array NoreturnAttr) : Declared :=
  let ns := r.attrs.noreturns
  { r with attrs := { r.attrs with
      noreturns := ns.extract 0 r.nameNoreturns ++ xs ++ ns.extract r.nameNoreturns ns.size } }

/-- Whether a declarator derives a pointer first, inside any parentheses:
GNU attributes just before it, at the start of the parentheses or after
the `*` (and its qualifiers) of an enclosing pointer, then appertain to
a type, as GCC 14 takes them (`int (__attribute__((noreturn)) *f(void))`
and `int *__attribute__((noreturn)) *f(void)`), and otherwise to the
declared entity (`int *__attribute__((noreturn)) f(void)`). -/
partial def startsWithPointer : Declarator → Bool
  | .mk ptrs dd => !ptrs.isEmpty || directStartsWithPointer dd
where
  directStartsWithPointer : DirectDecl → Bool
    | .paren _ _ d => startsWithPointer d
    | _ => false

/-- Whether a direct declarator has a function or array suffix with C23
attributes, outside any pointer it derives (`f(void) [[gnu::unused]]`,
`(f)(void) [[gnu::unused]]`, not `f [[gnu::unused]] (void)`): GNU
attributes just before it then appertain to a type, as GCC 14 takes them
(`int *__attribute__((noreturn)) f(void) [[gnu::unused]];` warns that
`noreturn` does not apply to types; #379 review), as when it derives a
pointer first (`startsWithPointer`). -/
partial def hasSuffixAttrs : DirectDecl → Bool
  | .paren _ _ (.mk ptrs d) => ptrs.isEmpty && hasSuffixAttrs d
  | .array _ inner _ _ _ attrs | .func _ inner _ attrs => !attrs.isEmpty || hasSuffixAttrs inner
  | _ => false

/-- Whether a direct declarator is just a name (possibly parenthesised),
so a derivation applied to it is the outermost one. -/
partial def isDirectName : DirectDecl → Bool
  | .name .. | .abstract => true
  | .paren _ _ (.mk ptrs d) => ptrs.isEmpty && isDirectName d
  | _ => false

/-- The identifier a direct declarator declares, when it is one
(`isDirectName`, not abstract). -/
partial def directName? : DirectDecl → Option String
  | .name _ n _ => some n
  | .paren _ _ (.mk ptrs d) => if ptrs.isEmpty then directName? d else none
  | _ => none

/-- Adjust a parameter type (C11 6.7.6.3p7–8). The adjusted type keeps the
typedef name the parameter was written with (`typedef int A[4]; void f(A
a);` gives `a` the type `int *` written `A`; `docs/AST.md`, *Typedef
names*), which diagnostics do not print for it (`showQualType`). -/
def adjustParam (t : QualType) (arrayQuals : Quals) : QualType :=
  match t.ty with
  | .array e _ => .mk (.pointer e) arrayQuals t.written
  | .function _ => .mk (.pointer t) {} t.written
  | _ => t

/-- Whether a specifier list contains a structure or union specifier with
members and no tag, the form of an anonymous member (C11 6.7.2.1p13). -/
def hasAnonymousComposite (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.struct _ (.mk _ _ none (some _) _ _)) => true
    | _ => false

/-- The integer kind of an integer type. -/
def intKindOfType (t : CType) : ElabM (Option IntKind) := return intKindOf? (← get) t

/-- Make the complete composite `id` a transparent union (GCC's
`transparent_union`; docs/AST.md, *Transparent unions*). GCC makes a union
transparent when its machine mode is its first member's, and otherwise
ignores the attribute with a warning ("union cannot be made transparent"):
for a union without members, whose first member is a bit-field or of a
floating type, or whose first member is smaller than the union. Those are
`attr.transparent-union` errors here. Of the others, only a first member of
integer or pointer type (of the union's size) is supported.

A member of aggregate type can also change the union's mode: GCC gives the
union `BLKmode`, and so ignores the attribute, when a member's own mode is
`BLKmode`, which depends on the aggregate's size, packing and members (GCC 13
and 15 ignore it for `union { long n; struct P s; }` with a packed eight-byte
`P`, but honour it with an unpacked one). That rule is not modelled: a
transparent union any of whose members is a structure, union or array (or an
atomic one) is `unsupported.transparent-union`. Members of scalar type never
have `BLKmode`, and on the supported targets (which do not require strict
alignment) neither their alignment nor their size changes the mode of a
union whose first member is an integer or pointer of the union's size. -/
def makeTransparent (id : CompositeId) (pos : SrcPos) : ElabM Unit := do
  let c ← getComposite id
  if !c.isUnion then
    fail pos "unsupported.attribute" "attribute 'transparent_union' on a structure (GCC ignores it there)"
  let cannot := "union cannot be made transparent"
  let some m := c.members[0]? | fail pos "attr.transparent-union" s!"{cannot}: it has no members"
  if m.bitField.isSome then fail pos "attr.transparent-union" s!"{cannot}: its first member is a bit-field"
  let ty := m.type.ty
  if ty matches .float _ | .complex _ then
    fail pos "attr.transparent-union" s!"{cannot}: its first member has a floating type"
  let size := ((← layoutOf? ty).map (·.size)).getD 0
  if size != c.size then
    fail pos "attr.transparent-union" s!"{cannot}: its first member is smaller than the union"
  if (intKindOf? (← get) ty).isNone && !ty.isPointer then
    fail pos "unsupported.transparent-union"
      "a transparent union whose first member is not of integer or pointer type is not supported"
  for m in c.members do
    if m.type.ty.nonAtomic matches .composite _ | .array .. then
      fail pos "unsupported.transparent-union"
        "a transparent union with a member of structure, union or array type is not supported"
  setComposite id { c with transparentUnion := true }

/-- What typing the parts of a direct declarator gives, in source order,
before its type is built from the outermost derivation in
(`declaratorPre`, `directDecl`): the attributes of each part and the size
of each array declarator. A function declarator's parameters are typed
where its type is built, in their own scope. -/
inductive DirectPre where
  | name (attrs : AttrInfo)
  | abstract
  | paren (attrs : AttrInfo) (ptrs : Array AttrInfo) (d : DirectPre)
  | array (inner : DirectPre) (size : Option AExpr) (attrs : AttrInfo)
  | func (inner : DirectPre) (attrs : AttrInfo)
  deriving Inhabited

/-- The pointers' attributes of a declarator, and what its direct
declarator gives (`DirectPre`). -/
abbrev DeclaratorPre := Array AttrInfo × DirectPre

/-- The type `t` with the alignment `al` of an `aligned` attribute at the
start of a parenthesised declarator that does not hold just a name (#543):
GCC 14 and 11 give it to the type the declarator derives from, as a
typedef's `aligned` does (`Quals.align`; the last one there wins, and it
may lower the alignment of an aligned typedef's type to the type's own):
`int (__attribute__((aligned(32))) *p)` is a pointer to an `int` aligned
to 32 (`__alignof__ (*p)` 32, `__alignof__ (p)` 8), `int
(__attribute__((aligned(32))) a[2])` an array of such `int`s (rejected:
"alignment of array elements is greater than element size"), and `int
(__attribute__((aligned(32))) f(void))` a function returning one
(`__alignof__ (f())` 32, `__alignof__ (f)` 1). On a function type its
alignment shows nowhere GCC's black-box tests reach (`void
(__attribute__((aligned(32))) *fp)(void)`: `__alignof__ (*fp)` and
`sizeof (*fp)` are 1, `fp` is compatible with `void (*)(void)` and may be
redeclared without it), and it is dropped. Not supported: lowering the
alignment below the type's own, `void` or another incomplete type (a later
`void g(void) {}` then has "conflicting types" in GCC), and a variably
modified type. -/
def parenAlignedType (t : QualType) (al : Nat) (pos : SrcPos) : ElabM QualType := do
  if t.ty matches .function _ then return t
  let some natural := (← layoutOf? t.ty).map (·.align)
    | fail pos "unsupported.attribute"
        "attribute 'aligned' at the start of a parenthesised declarator, on an incomplete or variably modified type, is not supported"
  if al < natural then
    fail pos "unsupported.attribute"
      s!"attribute 'aligned' at the start of a parenthesised declarator, lowering the alignment of '{← showType t}' to {al}, is not supported"
  return t.withAlign (if al == natural then 0 else al)

/-- The attributes of a declaration among `ai`, at the start of a
parenthesised declarator that derives a pointer first, where they
appertain to a type (`startsWithPointer`): GCC 14 ignores them there, with
a warning (#543). -/
def warnDeclAttrsOnType (ai : AttrInfo) (pos : SrcPos) : ElabM Unit := do
  let names : List (Bool × String) :=
    [(ai.sectionName.isSome, "section"), (ai.aliasOf.isSome, "alias"), (ai.weak, "weak"),
     (ai.visibility.isSome, "visibility"), (ai.used, "used"), (ai.alwaysInline, "always_inline"),
     (ai.noinline, "noinline"), (ai.gnuInline, "gnu_inline"), (ai.tlsModel.isSome, "tls_model"),
     (ai.common.isSome, if ai.common == some false then "nocommon" else "common"),
     (ai.transparentUnion.isSome, "transparent_union")]
  for (present, n) in names do
    if present then warn pos "attr.ignored" s!"'{n}' attribute does not apply to types"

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
  -- (The last `_Atomic` qualifier.)
  let mut atomicQual : Option Loc := none
  let mut bases : Array (BaseTypeSpec × SrcPos) := #[]
  -- Type specifiers other than the keywords, elaborated in source order, so
  -- that a later specifier (`_Alignas(struct S)`) sees the tags and
  -- constants an earlier one declares.
  let mut other : Array QualType := #[]
  let mut alignas : Option Nat := none
  let mut attrList : Array Syntax.Attribute := #[]
  -- Where each run of consecutive attributes starts in `attrList`.
  let mut runStarts : Array Nat := #[]
  let mut prevAttr := false
  -- Where the C23 attributes after a specifier other than an attribute
  -- were written: those appertain to the type.
  let mut typeAttrs : Array SrcPos := #[]
  let mut sawSpec := false
  -- Each run of attributes, processed where it ends, before the specifiers
  -- after it: its arguments see the tags and constants declared before it,
  -- and not those declared after it (`aligned(N)` before `enum { N = 16 }`;
  -- #347).
  let mut runInfos : Array AttrInfo := #[]
  -- In a declaration that declares nothing but a tag (`__attribute__((x))
  -- struct T;`), GCC 14 ignores the GNU attributes of the specifiers,
  -- silently and without counting their arguments, once their C23 syntax
  -- is checked (black-box tests: `__attribute__((packed)) struct S {...};`
  -- does not pack `S`; #376 review).
  let processRun (as : Array Syntax.Attribute) : ElabM AttrInfo := specAttrRun H declOnly site as
  for s in specs do
    if s matches .attr _ then
      if !prevAttr then runStarts := runStarts.push attrList.size
    else if prevAttr then
      runInfos := runInfos.push (← processRun (attrList.extract (runStarts.back?.getD 0) attrList.size))
    prevAttr := s matches .attr _
    if let .attr (.mk l _ _ _ true) := s then
      if sawSpec then typeAttrs := typeAttrs.push l.pos
    else if !(s matches .attr _) then sawSpec := true
    match s with
    | .storage l sc =>
      if sc == .threadLocal then
        profileCheck l.pos .threadLocal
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
      | _ => other := other.push (← typeSpec H ts declOnly)
    | .qual l tq =>
      let (q', a) := quals #[tq]
      q := q.union q'
      if a then atomicQual := some l
    | .func _ .inline => isInline := true
    | .func _ .noreturn => noreturn := true
    | .alignasType l tn => alignas ← alignasTypeSpec H l tn alignas
    | .alignasExpr l e => alignas ← alignasExprSpec H l e alignas
    | .attr a => attrList := attrList.push a
  if prevAttr then
    runInfos := runInfos.push (← processRun (attrList.extract (runStarts.back?.getD 0) attrList.size))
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
      | .type (.struct l (.mk _ _ _ (some _) _ _)) =>
        fail l.pos "decl.constexpr-tag-definition" "a structure or union defined in a constexpr declaration"
      | .type (.enum l (.mk _ _ _ (some _) _ _)) =>
        fail l.pos "decl.constexpr-tag-definition" "an enumeration defined in a constexpr declaration"
      | _ => pure ()
  if threadLocal then
    match storage with
    | none | some .static | some .extern => pure ()
    | _ => error pos "decl.thread-local-storage" "_Thread_local can only be combined with static or extern"
  let autoType := bases.any (·.1 == .autoType)
  if autoType && (bases.size != 1 || !other.isEmpty) then
    fail pos "decl.invalid-type-spec" "'__auto_type' with another type specifier"
  if autoType && !(site matches .decl) then
    fail pos "decl.auto-type" "'__auto_type' outside a data declaration"
  -- (Without attributes, none of them: `specsAttrs` of no runs.)
  let (attrs, typeMayAlias) ← if runInfos.isEmpty then pure ({}, none) else specsAttrs runInfos typeAttrs
  if autoType then
    if let some p := typeMayAlias then
      fail p "unsupported.attribute" "attribute 'may_alias' after '__auto_type' is not supported"
    -- The qualifiers apply to the inferred type (`autoTypeOf`).
    return { storage, threadLocal, constexpr, isInline, noreturn, type := intType .int, autoType,
             autoQuals := q, autoAtomic := atomicQual, alignas, attrs, pos }
  let base ← baseType bases other pos
  let base ← match atomicQual with
    | some l =>
      -- The type the qualifier makes atomic, as written, with its typedef
      -- name (`TypedSource.WrittenPart.atomicBase`, #518).
      keepWritten (.atomicBase base l.pos (.ofPair l.first l.last))
      makeAtomic base l.pos
    | none => pure base
  let ty ← qualifyShared base q
  -- An atomic structure or union formed here (not a typedef name or
  -- `typeof` taken as it is) is the variant GCC keeps for its qualifiers.
  let ty ← if atomicQual.isSome || !q.isNone || other.isEmpty then atomicVariant ty true pos else pure ty
  checkRestrict ty pos
  -- The modes of C23 attributes after the type specifiers appertain to the
  -- type they specify (C23 6.7.2p5), so they apply to it before any
  -- declarator derives from it (GCC 14: `int [[gnu::mode(QI)]] a[2]` is a
  -- `signed char [2]`, `int [[gnu::mode(QI)]] *` a `signed char *`; #351
  -- review). `declModes` applies the others after.
  let ty ← applyMode ty attrs.typeModes
  let ty ← applyMayAlias ty typeMayAlias
  let attrs := { attrs with typeModes := #[] }
  -- A typedef name is a use of the typedef only, the type it names is not
  -- (GCC 14: no warning for `TS t;` after `typedef struct S TS;` with `S`
  -- deprecated); a structure, union or enumeration specifier or `typeof`
  -- is a use of the type's tag.
  let typedefName := specs.findSome? fun
    | .type (.typedefName l n) => some (n, l.pos)
    | _ => none
  let typeDeprecated ← match typedefName with
    | some (n, _) =>
      match ← lookupOrdinaryDepth n with
      | some (depth, b@(.typedef _)) => ordinaryDeprecation? n depth b
      | _ => pure none
    | none =>
      if other.isEmpty then pure none
      else match base.ty with
        | .atomic b _ _ => typeDeprecation? b
        | b => typeDeprecation? b
  return { storage, threadLocal, constexpr, isInline, noreturn, type := ty, autoType, alignas, attrs, pos,
           typeDeprecated }

/-- A run of attributes among declaration specifiers (`elabSpecs`). In a
declaration that declares nothing but a tag (`__attribute__((x)) struct
T;`), GCC 14 ignores the GNU attributes of the specifiers, silently and
without counting their arguments, once their C23 syntax is checked
(black-box tests: `__attribute__((packed)) struct S {...};` does not pack
`S`; #376 review). -/
@[noinline] partial def specAttrRun (H : Hooks) (declOnly : Bool) (site : AttrSite)
    (as : Array Syntax.Attribute) : ElabM AttrInfo := do
  if !(declOnly && site == .decl) then return ← processAttrs H site as
  let x86 ← targetX86
  let mut keep := #[]
  for a in as do
    let .mk l ns name args std := a
    if !std || ns == some "gnu" || ns == some "__gnu__" then
      if std then
        if let some m := c23AttrSyntaxError? (some "gnu") name args x86 then
          error l.pos "attr.bad-argument" m
      -- But for `assume`'s arguments, which GCC 14 types there too
      -- (without counting them; #520).
      if normAttrName name == "assume" then keepAssumeArgs H args
    else keep := keep.push a
  processAttrs H site keep

/-- `_Alignas` of a type name among declaration specifiers (`elabSpecs`),
with the alignment so far. Only the alignment is used: the bounds of a
variable length array type name here are not evaluated (GCC 14 evaluates
none, as a black box), and the objects typing made in them are declared
all the same (`dropped`, #509). The type name is kept as written, as
`_Alignof` of it (C11 6.7.5p3), with its bounds (`ConstSite.alignasType`,
#508). -/
@[noinline] partial def alignasTypeSpec (H : Hooks) (l : Loc) (tn : TypeName) (alignas : Option Nat) :
    ElabM (Option Nat) := do
  let pending0 := (← get).pendingBounds
  let n0 ← vmSizeCount
  let t ← elabTypeName H tn
  let bs := (← get).pendingBounds.extract pending0.size (← get).pendingBounds.size
  let erased := (← get).vmSizeExprs != n0
  modify fun s => { s with pendingBounds := pending0 }
  for (_, x, _) in bs do dropped x
  match qualAlign? (← get) t with
  | some al =>
    let .mk tl _ _ := tn
    let x : AExpr := .mk (.alignofType t al erased) (← sizeTType) .rvalue tl.pos (.ofPair tl.first tl.last)
    let x : AExpr := if bs.isEmpty then x else
      .mk (.unevaluatedBounds (bs.map fun (n, y, _) => (n, y)) x) x.ty x.cat x.loc x.span
    keepConst .alignasType x al
    return some (max al (alignas.getD 0))
  | none =>
    error l.pos "decl.alignas-incomplete" "_Alignas of an incomplete type"
    return alignas

/-- `_Alignas` of an expression among declaration specifiers (`elabSpecs`),
with the alignment so far. -/
@[noinline] partial def alignasExprSpec (H : Hooks) (l : Loc) (e : Syntax.Expr) (alignas : Option Nat) :
    ElabM (Option Nat) := do
  let v ← keptConstInt H .alignas e "the alignment"
  if v < 0 || (v > 0 && !isPow2 v.toNat) then
    error l.pos "decl.bad-alignment" "requested alignment is not a power of 2"
    return alignas
  else return some (max v.toNat (alignas.getD 0))

/-- The attributes of declaration specifiers, from their runs `runInfos`
(`elabSpecs`), with the position of a C23 `may_alias` after the type
specifiers, which appertains to the type they specify. `typeAttrs` are
where the C23 attributes after a specifier other than an attribute were
written. -/
@[noinline] partial def specsAttrs (runInfos : Array AttrInfo) (typeAttrs : Array SrcPos) :
    ElabM (AttrInfo × Option SrcPos) := do
  -- On a typedef GCC takes the alignment of the first run of attributes
  -- with one (the last `aligned` in it), whatever the declarator has
  -- (`AttrInfo.lastAligned`).
  -- So does it with `mode`: it applies the runs' modes from the last run to
  -- the first, each run's in order, so the first run with a mode gives the
  -- type, with its last mode (`__attribute__((mode(QI))) int
  -- __attribute__((mode(HI))) x` is a `signed char`).
  let mut attrs0 : AttrInfo := {}
  let mut firstAligned : Option Nat := none
  let mut modes := #[]
  -- A C23 `may_alias` after the type specifiers appertains to the type
  -- they specify, as a `mode` there does (GCC 14: `double
  -- [[gnu::may_alias]] *p` is a pointer to a `may_alias` `double`).
  let mut typeMayAlias : Option SrcPos := none
  for ai in runInfos do
    let ai ← match ai.mayAlias with
      | some p =>
        if typeAttrs.contains p then
          typeMayAlias := typeMayAlias <|> some p
          pure { ai with mayAlias := none }
        else pure ai
      | none => pure ai
    -- A C23 `section` attribute after the type specifiers appertains to the
    -- type, which it does not apply to: GCC ignores it with a warning, on a
    -- typedef as on an object (#140 review).
    let ai ← match ai.sectionPos with
      | some sp =>
        if typeAttrs.contains sp then
          warn sp "attr.ignored" "'section' attribute does not apply to types"
          pure { ai with sectionName := none, sectionPos := none }
        else pure ai
      | none => pure ai
    -- So does a C23 `deprecated` there, which GCC 14 ignores.
    let ai ← match ai.deprecated with
      | some (_, dp) =>
        if typeAttrs.contains dp then
          warn dp "attr.ignored" "'deprecated' attribute ignored"
          pure { ai with deprecated := none }
        else pure ai
      | none => pure ai
    if firstAligned.isNone then firstAligned := ai.lastAligned
    modes := ai.modes ++ modes
    attrs0 := attrs0.merge ai
  -- The `noreturn` attributes and those that conflict with it, in the
  -- order GCC 14 applies them (docs/AST.md, *Attributes*): the GNU ones
  -- run by run from the last run to the first, then the C23 ones at the
  -- start of the declaration. C23 ones after a type specifier appertain to
  -- the type, which GCC ignores them on.
  let mut gnuNr := #[]
  let mut c23Nr := #[]
  for ai in runInfos.reverse do
    gnuNr := gnuNr ++ ai.noreturns.filter (!·.c23)
  for ai in runInfos do
    let (onType, onDecl) := (ai.noreturns.filter (·.c23)).partition (typeAttrs.contains ·.pos)
    warnTypeNoreturns onType
    c23Nr := c23Nr ++ onDecl
  let attrs := { attrs0 with lastAligned := firstAligned,
                             modes := modes.filter (!typeAttrs.contains ·.2.2.pos),
                             typeModes := modes.filter (typeAttrs.contains ·.2.2.pos),
                             noreturns := gnuNr ++ c23Nr }
  return (attrs, typeMayAlias)

/-- The type denoted by a list of type specifiers (C11 6.7.2p2). -/
partial def baseType (bases : Array (BaseTypeSpec × SrcPos)) (other : Array QualType)
    (pos : SrcPos) : ElabM QualType := do
  if other.size > 1 || (other.size == 1 && !bases.isEmpty) then
    fail pos "decl.invalid-type-spec" "two or more data types in declaration specifiers"
  if h : other.size = 1 then
    return other[0]
  if bases.isEmpty then
    discard <| permerror .implicitInt pos "decl.implicit-int" "type specifier missing (implicit int is not allowed)"
    return intType .int
  let count (b : BaseTypeSpec) := (bases.filter (·.1 == b)).size
  -- `_Complex` (C11 6.7.2p2) with `float`, `double` or `long double`; alone,
  -- GCC takes it as `double _Complex`.
  if let some (_, cp) := bases.find? (·.1 == .complex) then
    profileCheck cp .complex "_Complex"
    if count .complex > 1 then
      fail cp "decl.invalid-type-spec" "duplicate '_Complex'"
    let rest := bases.filter (·.1 != .complex)
    if rest.isEmpty then
      warn cp "decl.plain-complex" "ISO C does not support plain '_Complex' meaning 'double _Complex'"
      return .ofType (.complex .double)
    let r ← baseType rest other pos
    match r.ty with
    | .float k => return .ofType (.complex k)
    | _ => fail cp "unsupported.complex" "complex integer types are not supported"
  for (b, p) in bases do
    match b with
    | .complex => pure ()
    | .imaginary => failUnsupported p .complex "unsupported.complex" "_Imaginary is not supported"
    | .int128 | .int128T | .uint128T => profileCheck p .int128
    | .bitInt => failUnsupported p .bitInt "unsupported.bitint" "_BitInt is not supported"
    | .decimalFloat => fail p "unsupported.decimal-float" "decimal floating types are not supported"
    | .autoType => fail p "unsupported.auto-type" "__auto_type is not supported"
    | _ => pure ()
  let nSigned := count .signed
  let nUnsigned := count .unsigned
  let nLong := count .long
  let bad {α} : ElabM α := fail pos "decl.invalid-type-spec" "invalid combination of type specifiers"
  if nSigned + nUnsigned > 1 || nLong > 2 then bad
  for b in [BaseTypeSpec.void, .char, .short, .int, .float, .double, .bool, .builtinVaList,
      .int128, .int128T, .uint128T] do
    if count b > 1 then bad
  let sign := nSigned + nUnsigned > 0
  let others := bases.filter fun (b, _) => b != .signed && b != .unsigned && b != .long && b != .int
  let hasInt := count .int == 1
  let simple (b : BaseTypeSpec) : Bool := others.size == 1 && others[0]!.1 == b
  if simple .void && !sign && nLong == 0 && !hasInt then return .ofType .void
  if simple .int128 && nLong == 0 && !hasInt then
    return intType (if nUnsigned == 1 then .uint128 else .int128)
  if simple .int128T && !sign && nLong == 0 && !hasInt then return intType .int128
  if simple .uint128T && !sign && nLong == 0 && !hasInt then return intType .uint128
  if simple .bool && !sign && nLong == 0 && !hasInt then return intType .bool
  if simple .builtinVaList && !sign && nLong == 0 && !hasInt then return (← get).vaList
  if simple .float && !sign && nLong == 0 && !hasInt then return .ofType (.float .float)
  if simple .double && !sign && !hasInt then
    if nLong == 0 then return .ofType (.float .double)
    if nLong == 1 then
      -- The type `long double` written in the program, also where it is
      -- not a value (#79): at its first specifier. Declarations in system
      -- headers (`strtold`, the `l` functions of `<math.h>`, GCC's
      -- `max_align_t`) are not rejected; their uses with values are.
      let p := ((bases.find? fun (b, _) => b == .long || b == .double).map (·.2)).getD pos
      unless (← get).systemFiles.contains p.file do
        profileCheck p .longDouble
      return .ofType (.float .longDouble)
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
  | .enum l spec =>
    -- `enumSpec` marks the enum it defines (`State.definingEnums`) until its
    -- enumerator list is closed, which this restores, also on failure.
    let saved := (← get).definingEnums
    return .ofType (← whileDefining id (fun s => { s with definingEnums := saved })
      (enumSpec H l.pos spec declOnly))
  | .typedefName l n =>
    match ← lookupOrdinary n with
    | some (.typedef t) => return t.withWritten (some n)
    | _ => fail l.pos "decl.unknown-type" s!"unknown type name '{n}'"
  | .typeofExpr l unqual std e =>
    -- The operand is not a use (C11 6.9p5) unless the result is variably
    -- modified: C23 6.9.1p5's exemption, for GNU `__typeof__` too in every
    -- dialect (decision 78).
    exemptUses (exempt := fun t => return !(← isVMM t.ty)) do
    -- The operand's entry, reserved before the operands inside it
    -- (`State.typeofOperands`).
    -- (Through `modifyGet`: a state read for the size would be held while
    -- the array is pushed to, which would copy it, quadratic in the
    -- operands of a translation unit; emit-c-typeof-params in tests/perf.)
    let slot ← modifyGet fun s =>
      (s.typeofOperands.size, { s with typeofOperands := s.typeofOperands.push none })
    let x ← H.raw e
    -- C23 6.7.2.5p2; GCC rejects it in every dialect.
    if isBitFieldOperand x then fail x.loc "expr.typeof-bitfield" "typeof applied to a bit-field"
    bitFieldTypeCheck l.pos x "the operand of typeof"
    -- An operand of variably modified type is evaluated (C23 6.7.2.5p2),
    -- with the bounds of the declaration: a pending bound without a name
    -- (`boundStmts`).
    -- An operand that only designates through a null pointer constant,
    -- `*(0 ? p : 0)` (`VLA.nullDesignator`), which `--emit=c` prints for a
    -- bound a later parameter shares with an earlier one, evaluates
    -- nothing (as `sizeof`'s, `trivialSizeofOperand`).
    -- Any other operand is kept, not evaluated (`State.typeofOperands`).
    -- (Decided before the state is updated: a state read in the condition
    -- would be held while the arrays are pushed to, which would copy them.)
    refuseUnsetBound x l.pos "typeof"
    let evaluated ← do
      if !(← isVMM x.ty.ty) || x.node matches .var _ then pure false
      else pure !VLA.nullDesignator (x.toAst (← get).lowerCtx)
    if evaluated then
      modify fun s => { s with pendingBounds := s.pendingBounds.push ("", x, l.pos),
                               vmSizeExprs := s.vmSizeExprs + 1 }
    else
      dropped x
      modify fun s => { s with typeofOperands := s.typeofOperands.set! slot (some x) }
    let xt ← operandType x
    -- GCC's `may_alias` at the top of the operand's type, which the type
    -- of an rvalue does not record (`operandMayAlias`).
    let xt := if ← operandMayAlias x l.pos "typeof" then xt.withQuals { xt.quals with mayAlias := true } else xt
    modify fun s => { s with typeofExprSeen := true }
    let t := if unqual then unqualDeep xt else xt.withWritten none
    return if std then dropFnQuals t else t
  | .typeofType l unqual std tn =>
    exemptUses (exempt := fun t => return !(← isVMM t.ty)) do
    let t ← elabTypeName H tn
    -- The operand as written, with its typedef names, which
    -- `typeof_unqual` removes (`TypedSource.WrittenPart.typeofType`, #514).
    keepWritten (.typeofType unqual t l.pos (.ofPair l.first l.last))
    -- And the operand's own span (#530).
    let .mk tl _ _ := tn
    keepWritten (.typeName none t tl.pos (.ofPair tl.first tl.last))
    let t := if unqual then unqualDeep t else t
    return if std then dropFnQuals t else t
  | .atomic l tn =>
    let t ← elabTypeName H tn
    -- The operand as written, with its typedef name, which the atomic
    -- type's base does not keep (`TypedSource.WrittenPart.atomicBase`, #518).
    keepWritten (.atomicBase t l.pos (.ofPair l.first l.last))
    if !t.quals.isNone || t.ty.isAtomic then
      fail l.pos "decl.atomic-qualified" "'_Atomic(T)' applied to a qualified type"
    -- `may_alias` stays (GCC 14: `_Atomic(D) *` points to a `may_alias` type).
    makeAtomic (t.unqual.withQuals { mayAlias := t.quals.mayAlias }) l.pos (record := true)

-- ### Structures and unions

partial def structSpec (H : Hooks) (pos : SrcPos) (spec : StructSpec) (declOnly : Bool) :
    ElabM CType := do
  let .mk isUnion attrs0 tag members trailing close := spec
  -- Attributes before the tag and after the closing brace both apply to
  -- the type (GCC manual, "Type Attributes"). Those after the brace are
  -- processed after the members, whose declarations they may see.
  let kw := if isUnion then "union" else "struct"
  let attrs0 ← if members.isSome then pure attrs0 else ignoredOfTagReference H attrs0
  let ai ← processAttrs H .composite attrs0
  let newIncomplete : ElabM CompositeId :=
    newComposite { tag, isUnion, members := #[], size := 0, align := 1, complete := false,
                   hasFlexibleArray := false, packed := false }
  let checkKind (id : CompositeId) : ElabM Unit := do
    let c ← getComposite id
    if c.isUnion != isUnion then
      fail pos "decl.tag-kind" s!"'{tag.getD ""}' defined as the wrong kind of tag"
  -- No tag is declared in the initialiser of a `constexpr` object, an
  -- underspecified declaration (C23 6.7.1p12, 6.7.2.3), as in GCC.
  let underspecified (what : String) : ElabM Unit := do
    if (← get).inConstexprInit then
      fail pos "decl.constexpr-tag-definition"
        s!"'{kw}{(tag.map (" " ++ ·)).getD " <anonymous>"}' {what} in the initializer of a constexpr object"
  match members with
  | none =>
    if let some p := ai.transparentUnion then
      fail p "unsupported.attribute" "attribute 'transparent_union' is only supported on a union definition"
    -- GCC 14 ignores `may_alias` on a structure or union that is not
    -- being defined, silently (black-box tests: `struct
    -- __attribute__((may_alias)) S *p;` before or after the definition
    -- of `S` changes nothing).
    if let some p := ai.mayAlias then warn p "attr.ignored" "attribute 'may_alias' ignored"
    let some n := tag | fail pos "decl.invalid-type-spec" s!"{kw} without a tag or members"
    let found ← if declOnly then lookupTagHere n else lookupTag n
    match found with
    | some (.composite id) => checkKind id; return .composite id
    | some (.enum _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
    | none =>
      underspecified "declared"
      let id ← newIncomplete
      bindTag n (.composite id)
      return .composite id
  | some ms =>
    underspecified "defined"
    let id ← match tag with
      | some n =>
        match ← lookupTagHere n with
        | some (.composite id) =>
          checkKind id
          if (← get).definingComposites.contains id then
            fail pos "decl.nested-redefinition" s!"nested redefinition of '{kw} {n}'"
          if (← getComposite id).complete then
            fail pos "decl.redefinition" s!"redefinition of '{kw} {n}'"
          pure id
        | some (.enum _) => fail pos "decl.tag-kind" s!"'{n}' defined as the wrong kind of tag"
        | none =>
          let id ← newIncomplete
          bindTag n (.composite id)
          pure id
      | none => newIncomplete
    let pending0 := (← get).pendingMemberDeps
    let (mems, specs, flexible, alignSpecs, declRanges) ← whileDefining
      (fun s => { s with definingComposites := s.definingComposites.insert id,
                         pendingMemberDeps := #[] })
      (fun s => { s with definingComposites := s.definingComposites.erase id })
      (structMembers H isUnion ms)
    let memberDeps := (← get).pendingMemberDeps
    modify fun s => { s with pendingMemberDeps := pending0 }
    let ai ← processAttrs H .composite (← dropStdDeprecated trailing) ai
    -- The deprecated members, and the type, deprecated by this definition
    -- or not (GCC 14 takes neither from a declaration without the members).
    modify fun s =>
      let ds := s.deprecations
      let members := memberDeps.foldl (fun m (n, i) => m.insert (id, n) i) ds.members
      let composites := match ai.deprecated with
        | some (msg, _) => ds.composites.insert id { name := tag.getD "", msg, declared := some pos }
        | none => ds.composites.erase id
      { s with deprecations := { ds with members, composites } }
    if mems.isEmpty && !(← gnuOk pos) then
      error pos "decl.empty-struct" s!"{kw} has no members"
    -- Only unnamed bit-fields: no named member, which is undefined (C11
    -- 6.7.2.1p8), and which GCC diagnoses as it does an empty member list
    -- (`-pedantic`). As in GCC, an anonymous structure or union member
    -- counts as a named one (its own definition is diagnosed instead).
    else if !mems.isEmpty && !(mems.any fun (n, _, isBit, _) => n.isSome || !isBit) &&
        !(← gnuOk pos) then
      error pos "decl.no-named-members" s!"{kw} has no named members"
    -- A bit-field whose type has the alignment of an aligned typedef
    -- (`Quals.align`) starts at a multiple of it, as with `aligned` on the
    -- bit-field, unless it is packed; a zero-width one moves the next
    -- member to a multiple of it. This is GCC's layout.
    let specs := (specs.zip mems).map fun (f, (_, ty, isBit, _)) =>
      let qa := ty.quals.align
      if !isBit || qa == 0 then f
      else if f.bitWidth == some 0 then { f with natAlign := max f.natAlign qa }
      else if ai.packed || f.packed then f
      else { f with explicitAlign := max f.explicitAlign qa, alignGiven := true }
    let cspec : Layout.CompositeSpec :=
      { isUnion, packed := ai.packed, alignAttr := ai.aligned.getD 1, fields := specs.toList }
    -- The layout theorems about flexible array members hold for the specs
    -- that satisfy this, which the member checks above guarantee.
    if !cspec.flexibleOk then
      fail pos "internal.flexible-array" "internal error: a flexible array member that is not last"
    let res ← match (← target).compositeLayout with
      | .sysv => pure (Layout.layout cspec)
      | .aapcs64 => pure (Layout.layout { cspec with abi := .aapcs64 })
    let tg ← target
    if res.size > tg.intMax tg.ptrdiffT then
      fail pos "decl.type-too-large" s!"type '{kw} {tag.getD "<anonymous>"}' is too large"
    let placements := res.placements.toArray
    -- Every storage unit at once, in one linear pass (`Layout.bitFieldUnits`,
    -- whose properties `Layout.Theorems` proves for exactly these units).
    let units := (Layout.bitFieldUnits isUnion res.align res.size res.placements).toArray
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
      let align := p.spec.effAlign (p.spec.isPacked ai.packed)
      let (alignas, gnuAligned) := alignSpecs[i]!
      let declRange := declRanges[i]!
      if isBit then
        let (uo, us) := units[i]!
        members := members.push
          { name, type := ty, offset := p.start / 8, align, alignas, gnuAligned, declRange,
            bitField := some { unitOffset := uo, unitSize := us, bitPos := p.start - 8 * uo,
                               width := p.spec.bits, signed } }
      else
        members := members.push
          { name, type := ty, offset := p.start / 8, align, alignas, gnuAligned, declRange }
    setComposite id { tag, isUnion, members, size := res.size, align := res.align,
                      complete := true, hasFlexibleArray := flexible, packed := ai.packed,
                      defRange := some ⟨pos, close.pos⟩, mayAlias := ai.mayAlias.isSome }
    noteFlexContaining id
    noteAtomicContaining id
    if let some p := ai.transparentUnion then makeTransparent id p
    return .composite id


/-- Elaborate a member list: each member's name, type, whether it is a
bit-field and its signedness, with its layout description, whether there
is a flexible array member, each member's own alignment specifiers
(`Member.alignas`, `Member.gnuAligned`; #117) and the range of the member
declaration it comes from (`Member.declRange`). -/
partial def structMembers (H : Hooks) (isUnion : Bool) (ms : Array StructMember) :
    ElabM (Array (Option String × QualType × Bool × Bool) × Array Layout.FieldSpec × Bool ×
      Array (Option Nat × Option Nat) × Array (Option SrcRange)) := do
  let mut out : Array (Option String × QualType × Bool × Bool) := #[]
  let mut declRanges : Array (Option SrcRange) := #[]
  let mut specs : Array Layout.FieldSpec := #[]
  -- `_Alignas(0)` alone has no effect (C11 6.7.5p6), so it gives none.
  let mut alignSpecs : Array (Option Nat × Option Nat) := #[]
  let mut names : Std.HashMap String SrcPos := {}
  let mut flexible := false
  let mut flexPos : Option SrcPos := none
  let t ← target
  let flexNotLast (p : SrcPos) : ElabM Unit :=
    fail p "decl.flexible-not-last" "flexible array member not at end of struct"
  for m in ms do
    match m with
    | .staticAssert l c msg => staticAssert H l c msg
    | .pragma l text =>
      elabPragma l.pos text
      modify fun st => { st with pragmas := st.pragmas.push { text, loc := l.pos } }
    | .field l sp decls =>
      if let some p := flexPos then flexNotLast p
      -- From the first specifier to the `;`, the declaration's last token,
      -- placed through the tokens typing has (`DeclSource`), as
      -- `declaredAt` places a scope's start.
      let declRange : Option SrcRange :=
        ((← get).declScopes.source.tokens[l.last]?).map fun tok => ⟨l.pos, tok.pos⟩
      let s ← elabSpecs H sp l.pos decls.isEmpty .member
      if s.storage.isSome || s.threadLocal || s.isInline || s.noreturn then
        error l.pos "decl.member-storage" "storage class or function specifier on a member"
      if decls.isEmpty then
        if hasAnonymousComposite sp then
          if !(← c11Ok l.pos) then
            error l.pos "dialect.c11-anonymous-member"
              "ISO C99 does not support anonymous structures and unions (they require -std=c11, a GNU dialect or '__extension__')"
          let some lay ← layoutOf? s.type.ty | fail l.pos "decl.incomplete-member" "incomplete member"
          -- (A use of a deprecated type, as a declarator's, GCC 14.)
          warnSpecDeprecated s l.pos
          checkMemberAlignas s lay.align l.pos
          if !isUnion then checkFlexibleMember s.type.ty l.pos
          -- Names of the anonymous member's members join this one's.
          for n in ← memberNames s.type.ty do
            if names.contains n then
              error l.pos "decl.duplicate-member" s!"duplicate member '{n}'"
            names := names.insert n l.pos
          out := out.push (none, s.type, false, false)
          declRanges := declRanges.push declRange
          -- GCC ignores the GNU attributes among the declaration specifiers
          -- of an anonymous member (`__attribute__((aligned(16))) struct {
          -- int q; };` places `q` as without it; so `packed`): there is no
          -- declarator for them to apply to. Those of the structure or union
          -- type itself are its own (`structSpec`). `_Alignas` applies.
          alignSpecs := alignSpecs.push (s.alignas.filter (· != 0), none)
          specs := specs.push { size := lay.size, natAlign := lay.align,
                                explicitAlign := s.alignas.getD 1,
                                alignGiven := s.alignas.isSome }
        else
          warn l.pos "decl.does-not-declare" "declaration does not declare anything"
          -- The type its specifiers give, as written, which no member has
          -- (`struct s { T; };`): at the declaration's span (#530).
          keepWritten (.typeName none s.type l.pos (.ofPair l.first l.last))
        continue
      for sd in decls do
        -- A flexible array member must be last, also among the declarators
        -- of one declaration.
        if let some p := flexPos then flexNotLast p
        let .mk dl decl width dattrs := sd
        let d ← match decl with
          | some d => declarator H s.type d .member
          | none => pure { name := none, type := s.type }
        let ai ← processAttrs H .member dattrs { s.attrs.merge d.attrs with modes := #[] }
        rejectSection ai d.name
        let d := { d with type := ← applyMode d.type (declModes s.attrs d.attrs ai) }
        let d := { d with type := ← applyMayAlias d.type (declMayAlias s.attrs d.attrs ai) }
        let explicitAlign := max (s.alignas.getD 1) (ai.aligned.getD 1)
        let mpos := (d.name.map (·.2)).getD dl.pos
        warnSpecDeprecated s mpos
        if let (some (n, p), some (msg, _)) := (d.name, ai.deprecated) then
          modify fun st => { st with pendingMemberDeps :=
            st.pendingMemberDeps.push (n, { name := n, msg, declared := some p }) }
        -- C11 6.7.2.1p9: a member has no variably modified type.
        if (← isVMM d.type.ty) then
          fail mpos "decl.vm-member" s!"member '{(d.name.map (·.1)).getD ""}' has a variably modified type"
        if let some (n, p) := d.name then
          if names.contains n then error p "decl.duplicate-member" s!"duplicate member '{n}'"
          names := names.insert n p
        let name := d.name.map (·.1)
        match width with
        | some we =>
          let some k ← intKindOfType d.type.ty
            | fail mpos "decl.bitfield-type" "bit-field has a non-integer type"
          -- An enum declared but not yet defined (GNU) has no compatible
          -- type yet, so no width or signedness.
          if !(← isComplete d.type.ty) then
            fail mpos "decl.incomplete-member" s!"bit-field '{name.getD ""}' has incomplete type"
          let w ← keptConstInt H (.bitWidth name) we "the bit-field width"
          let maxW := if k == .bool then 1 else t.intWidth k
          if w < 0 then fail mpos "decl.bitfield-width" "negative bit-field width"
          if w > maxW then fail mpos "decl.bitfield-width" "bit-field width exceeds its type"
          if w == 0 && name.isSome then
            fail mpos "decl.bitfield-width" "zero-width bit-field with a name"
          if s.alignas.isSome then
            error mpos "decl.alignas-bitfield" "_Alignas on a bit-field"
          let lay := t.intLayout k
          out := out.push (name, d.type, true, t.isSigned k)
          declRanges := declRanges.push declRange
          alignSpecs := alignSpecs.push (none, ai.aligned)
          specs := specs.push
            { size := lay.size, natAlign := lay.align,
              explicitAlign := ai.aligned.getD 1, alignGiven := ai.aligned.isSome,
              bitWidth := some w.toNat, named := name.isSome, packed := ai.packed }
        | none =>
          if name.isNone then
            fail mpos "decl.does-not-declare" "member has no name"
          match d.type.ty with
          | .function _ => fail mpos "decl.function-member" "member has function type"
          | .array e .incomplete =>
            if isUnion then fail mpos "decl.flexible-union" "flexible array member in a union"
            -- C11 6.7.2.1p18: more than one named member, counting the
            -- members of anonymous members.
            if names.size < 2 then
              fail mpos "decl.flexible-alone" "flexible array member in a struct with no named members"
            let some el ← qualLayoutOf? e | fail mpos "decl.incomplete-member" "member has incomplete type"
            checkMemberAlignas s el.align mpos
            flexible := true
            flexPos := some mpos
            out := out.push (name, d.type, false, false)
            declRanges := declRanges.push declRange
            alignSpecs := alignSpecs.push (s.alignas.filter (· != 0), ai.aligned)
            specs := specs.push { size := 0, natAlign := el.align, explicitAlign,
                                  alignGiven := s.alignas.isSome || ai.aligned.isSome,
                                  packed := ai.packed, flexible := true }
          | ty =>
            -- The alignment of an aligned typedef is the type's own here:
            -- packing ignores it, as GCC does.
            let some lay ← qualLayoutOf? d.type
              | fail mpos "decl.incomplete-member" s!"member '{name.getD ""}' has incomplete type"
            checkMemberAlignas s lay.align mpos
            if !isUnion then checkFlexibleMember ty mpos
            out := out.push (name, d.type, false, false)
            declRanges := declRanges.push declRange
            alignSpecs := alignSpecs.push (s.alignas.filter (· != 0), ai.aligned)
            specs := specs.push { size := lay.size, natAlign := lay.align, explicitAlign,
                                  alignGiven := s.alignas.isSome || ai.aligned.isSome,
                                  packed := ai.packed }
  return (out, specs, flexible, alignSpecs, declRanges)

/-- `_Alignas` cannot reduce a member's alignment below its type's (C11
6.7.5p4). -/
partial def checkMemberAlignas (s : Specs) (natural : Nat) (pos : SrcPos) : ElabM Unit := do
  if let some al := s.alignas then
    if al != 0 && al < natural then
      error pos "decl.alignas-too-small" "_Alignas cannot reduce the alignment of a member"

/-- A structure with a flexible array member, or a union containing one
(through unions), cannot be a member of a structure (C11 6.7.2.1p3), which
GNU C allows. -/
partial def checkFlexibleMember (t : CType) (pos : SrcPos) : ElabM Unit := do
  if (← containsFlexibleArray t) && !(← gnuOk pos) then
    error pos "decl.flexible-nested" "member with a flexible array member"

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
  let .mk attrs tag underlying enumerators trailing close := spec
  let attrs ← if enumerators.isSome then pure attrs else ignoredOfTagReference H attrs
  let ai0 ← processAttrs H .enum attrs
  -- `may_alias` on an enumeration's definition: GCC 14 gives it to the
  -- type, but not to a pointer to the type formed before the definition
  -- (`enum E *p;` before `enum __attribute__((may_alias)) E { ... }`),
  -- which an entry of the enum table cannot tell apart, and erasing the
  -- enumerated types would have to move it: not supported. On a reference
  -- to an enumeration GCC ignores it, silently.
  if let some p := ai0.mayAlias then
    if enumerators.isSome then
      fail p "unsupported.attribute" "attribute 'may_alias' on an enumeration is not supported"
    warn p "attr.ignored" "attribute 'may_alias' ignored"
  let t ← target
  let fixed ← match underlying with
    | none => pure none
    | some tn =>
      let ut ← elabTypeName H tn
      -- (As written, with its typedef names: the enum keeps the kind.)
      let .mk tl _ _ := tn
      keepWritten (.typeName none ut tl.pos (.ofPair tl.first tl.last))
      match ut.ty with
      | .int k => pure (some k)
      | _ => fail pos "decl.enum-underlying" "the underlying type of an enum must be an integer type"
  let underspecified (what : String) : ElabM Unit := do
    if (← get).inConstexprInit then
      fail pos "decl.constexpr-tag-definition"
        s!"'enum{(tag.map (" " ++ ·)).getD " <anonymous>"}' {what} in the initializer of a constexpr object"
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
      underspecified "declared"
      if let some k := fixed then
        let id ← newEnum { tag, compatible := k, fixedUnderlying := true, enumerators := #[],
                           complete := true }
        bindTag n (.enum id)
        return .enum id
      if !(← gnuOk pos) then
        error pos "decl.enum-forward" s!"forward reference to 'enum {n}'"
      let id ← newEnum { tag, compatible := .uint, fixedUnderlying := false, enumerators := #[],
                         complete := false }
      bindTag n (.enum id)
      return .enum id
  | some list =>
    underspecified "defined"
    let id ← match tag with
      | some n =>
        match ← lookupTagHere n with
        | some (.enum id) =>
          let e ← getEnum id
          if (← get).definingEnums.contains id then
            fail pos "decl.nested-redefinition" s!"nested redefinition of 'enum {n}'"
          if !e.enumerators.isEmpty || (e.complete && !e.fixedUnderlying) then
            fail pos "decl.redefinition" s!"redefinition of 'enum {n}'"
          -- C23 6.7.2.2p6: every declaration of an enum with a fixed
          -- underlying type specifies it, so neither kind of declaration
          -- can complete the other.
          if e.fixedUnderlying != fixed.isSome then
            fail pos "decl.enum-underlying"
              s!"enum '{n}' declared both with and without a fixed underlying type"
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
    modify fun s => { s with definingEnums := s.definingEnums.insert id }
    let enumTy : QualType := .ofType (.enum id)
    let mut values : Array (String × Int) := #[]
    -- The constants this definition bound (not those it failed to bind
    -- because the name was already declared).
    let mut bound : Array String := #[]
    let mut prev : Option (Int × IntKind) := none
    let c23 ← isC23
    for en in list do
      let .mk l name eattrs value := en
      let eai ← processAttrs H .enumerator eattrs
      let (v, vk) ← match value with
        | some e =>
          let x ← H.rvalue e
          let v ← constValue x "the enumerator value"
          keepConst (.enumerator id name) x v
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
            -- The previous constant's type, or if the value does not fit
            -- it, the first wider type of the same signedness that holds it
            -- (C23 6.7.2.2p11, which GCC also applies in earlier dialects).
            let wider := if t.isSigned pk then [IntKind.int, .long, .llong, .int128]
              else [IntKind.uint, .ulong, .ullong, .uint128]
            let some k := if fitsIn t pk v then some pk else wider.find? (fitsIn t · v)
              | fail l.pos "enum.overflow" s!"overflow in enumeration value '{name}'"
            if k == .int128 || k == .uint128 then profileCheck l.pos .int128 "an enumerator of that type"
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
              -- After `__extension__` (and in a system header) it is accepted
              -- silently, as GCC's -pedantic does; elsewhere in GNU dialects
              -- with a warning.
              let st ← get
              let quiet := st.systemFiles.contains l.pos.file ||
                st.extRegions.any fun (a, b) => l.pos.within st.order a b
              if quiet then pure ()
              else if st.dialect.gnu then
                warn l.pos "enum.value-out-of-range" s!"enumerator value for '{name}' is outside the range of int"
              else
                error l.pos "enum.value-out-of-range" s!"enumerator value for '{name}' is outside the range of int"
            pure (intType vk)
      -- On a clash the earlier declaration keeps the name, so that later
      -- diagnostics are about the program as written.
      if (← lookupOrdinaryHere name).isSome then
        error l.pos "decl.redeclared" s!"redeclaration of '{name}'"
      else
        bindOrdinary name (.enumConst v ty)
        bound := bound.push name
        if let some (msg, _) := eai.deprecated then noteDeclaration name l.pos (some msg)
      values := values.push (name, v)
      prev := some (v, (intKindOf? (← get) ty.ty).getD vk)
    -- Attributes after the closing brace see the constants.
    let ai ← processAttrs H .enum (← dropStdDeprecated trailing) ai0
    if let some p := ai.mayAlias then
      fail p "unsupported.attribute" "attribute 'may_alias' on an enumeration is not supported"
    -- The type, deprecated by this definition or not (as `structSpec`).
    modify fun s =>
      let ds := s.deprecations
      { s with deprecations := { ds with enums := match ai.deprecated with
        | some (msg, _) => ds.enums.insert id { name := tag.getD "", msg, declared := some pos }
        | none => ds.enums.erase id } }
    if ai.packed && fixed.isSome then
      fail pos "unsupported.attribute" "attribute 'packed' on an enum with a fixed underlying type is not supported"
    -- The compatible type: as GCC chooses it (see docs/AST.md); for a
    -- packed enum, the smallest such type, from the character types up.
    let compat ← match fixed, t.enumRule with
      | some k, _ => pure k
      | none, .gcc =>
        let lo := values.foldl (fun m (_, v) => min m v) 0
        let hi := values.foldl (fun m (_, v) => max m v) 0
        let small := if ai.packed then (if lo ≥ 0 then [IntKind.uchar, .ushort] else [IntKind.schar, .short])
          else []
        let cands := small ++ if lo ≥ 0 then [IntKind.uint, .ulong, .ullong, .uint128]
          else [IntKind.int, .long, .llong, .int128]
        match cands.find? (fun k => fitsIn t k lo && fitsIn t k hi) with
        | some k =>
          if k == .int128 || k == .uint128 then profileCheck pos .int128 "an enumeration of that type"
          pure k
        | none => fail pos "enum.value-out-of-range" "enumeration values do not fit any integer type"
    let allInt := values.all fun (_, v) => fitsIn t .int v
    setEnum id { tag, compatible := compat, fixedUnderlying := fixed.isSome,
                 enumerators := values, complete := true,
                 constantsHaveEnumType := fixed.isSome || !allInt, defRange := some ⟨pos, close.pos⟩ }
    if fixed.isNone && !allInt then
      for (n, v) in values do
        if bound.contains n then bindOrdinary n (.enumConst v enumTy)
    return .enum id

-- ### Declarators

/-- Type the parts of a declarator in source order (`DirectPre`), so that
each sees the tags and constants the parts before it declare, and not
those after it: `char (* __attribute__((aligned(N))) p[sizeof(enum { N =
16 })])[1]` aligns the pointers with the outer `N`, and in
`char[sizeof(enum { N = 2 })][N]` the second size is 2 (#347). -/
partial def declaratorPre (H : Hooks) (site : AttrSite) (d : Declarator) : ElabM DeclaratorPre := do
  let .mk ptrs dd := d
  let mut pas := #[]
  for p in ptrs do
    let .mk _ _ pattrs := p
    pas := pas.push (← processAttrs H .pointer pattrs)
  return (pas, ← directPre H site dd)

partial def directPre (H : Hooks) (site : AttrSite) : DirectDecl → ElabM DirectPre
  | .name _ _ attrs => return .name (← processAttrs H site attrs)
  | .abstract => return .abstract
  | .paren _ attrs d => do
    -- A `deprecated` attribute here has no effect GCC 14 shows.
    let ai := { (← processAttrs H site attrs) with deprecated := none }
    let (pas, dp) ← declaratorPre H site d
    return .paren ai pas dp
  | .array _ inner _ _ size attrs => do
    let ip ← directPre H site inner
    let x ← match size with
      | .expr e => some <$> H.rvalue e
      | _ => pure none
    return .array ip x (← processAttrs H .pointer attrs)
  | .func _ inner _ attrs => do
    let ip ← directPre H site inner
    -- A C23 `deprecated` here appertains to the function type, on which
    -- GCC 14 ignores it, with a warning.
    let ai ← processAttrs H .decl attrs
    if let some (_, p) := ai.deprecated then warn p "attr.ignored" "'deprecated' attribute ignored"
    if let some p := ai.mayAlias then warn p "attr.ignored" "attribute 'may_alias' ignored on a function type"
    return .func ip { ai with deprecated := none, mayAlias := none }

/-- Apply a declarator to a type, its parts typed first in source order
(`declaratorPre`). `ownDef` is set for a function definition's declarator:
the parameter list that applies to its name is the definition's own, whose
bounds are evaluated on entry and not kept as a prototype's
(`funParams`). -/
partial def declarator (H : Hooks) (t : QualType) (d : Declarator) (site : AttrSite)
    (ownDef : Bool := false) : ElabM Declared := do
  declaratorWith H t d site (← declaratorPre H site d) ownDef

/-- `declarator`, with what its parts give (`declaratorPre`). -/
partial def declaratorWith (H : Hooks) (t : QualType) (d : Declarator) (site : AttrSite)
    (pre : DeclaratorPre) (ownDef : Bool := false) : ElabM Declared := do
  let .mk ptrs dd := d
  let mut t := t
  for h : i in [0:ptrs.size] do
    let .mk l qs _ := ptrs[i]
    let pa := pre.1[i]?.getD {}
    let (q, a) := quals qs
    t := .mk (.pointer t) {} none
    if a then t ← makeAtomic t l.pos
    t := t.addQuals q
    checkRestrict t l.pos
    -- `aligned` at a pointer declarator gives the pointer type the
    -- alignment, as on a typedef of it (`Quals.align`); the last one wins.
    if let some al := pa.lastAligned then
      let natural := ((← layoutOf? t.ty).map (·.align)).getD 1
      if al < natural then
        fail l.pos "unsupported.attribute"
          s!"attribute 'aligned' lowering the alignment of a pointer to {al} is not supported"
      if al > natural then t := t.withAlign al
    -- So does `may_alias` (GCC 14: `double *__attribute__((may_alias)) p`
    -- is a `may_alias` pointer to `double`).
    t ← applyMayAlias t pa.mayAlias
  -- The `noreturn`-related attributes of the pointers: those in C23
  -- syntax, and those of a pointer another pointer follows, appertain to
  -- a pointer type (`startsWithPointer`), and the GNU ones of the last
  -- pointer, when none follows, to the declared entity, unless a suffix
  -- with C23 attributes follows (`hasSuffixAttrs`).
  let mut onDecl := #[]
  for h : i in [0:ptrs.size] do
    let xs := (pre.1[i]?.getD {}).noreturns
    if i + 1 == ptrs.size && !startsWithPointer.directStartsWithPointer dd && !hasSuffixAttrs dd then
      let (onType, gnu) := xs.partition (·.c23)
      warnTypeNoreturns onType
      onDecl := gnu
    else warnTypeNoreturns xs
  let r ← directDecl H t dd site pre.2 ownDef
  return r.addNoreturns onDecl

/-- `directDecl` for a parenthesised declarator (`ai`, `pas` and `dp` from
its `DirectPre.paren`), out of line as the rarer case (ledger 72). -/
@[noinline] partial def directDeclParen (H : Hooks) (t : QualType) (l : Loc) (d : Declarator)
    (site : AttrSite) (ai : AttrInfo) (pas : Array AttrInfo) (dp : DirectPre) (ownDef : Bool) :
    ElabM Declared := do
  -- The parentheses, which only group the declarator: the type does not
  -- keep them (`TypedSource.WrittenPart.parens`, #524).
  keepWritten (.parens #[.ofPair l.first l.last])
  -- A `mode` at the start of a parenthesised declarator applies to the
  -- type the declarator derives from (GCC 14: `int (__attribute__((mode(QI)))
  -- *p)` is a `signed char *`, and `sizeof(int (__attribute__((mode(QI)))
  -- [2]))` is 2; #351 review).
  let t ← applyMode t ai.modes
  -- So does a `may_alias` there (GCC 14: `double (__attribute__((may_alias))
  -- *p)` is a pointer to a `may_alias` `double`, which `--emit=c` prints).
  let t ← applyMayAlias t ai.mayAlias
  -- An `aligned` there (#543; GCC 14 and 11, black-box tests) applies to
  -- the declared entity when the parentheses hold just its name
  -- (`int (__attribute__((aligned(32))) x);`, also in more parentheses),
  -- but not to a function, which GCC leaves as it was (`void
  -- (__attribute__((aligned(32))) g)(void);` gives `__alignof__ (g)` 1, and
  -- an `aligned (4)` elsewhere on it 4); otherwise it applies to the type
  -- the declarator derives from, as a typedef's does (`parenAlignedType`:
  -- `int (__attribute__((aligned(32))) *p)` is a pointer to an `int`
  -- aligned to 32, `__alignof__ (p)` 8).
  let named := match d with | .mk ptrs dd' => ptrs.isEmpty && isDirectName dd'
  let (t, ai) ← if named then
      if t.ty matches .function _ then pure (t, { ai with aligned := none, lastAligned := none })
      else pure (t, ai)
    else match ai.lastAligned with
      | some al => pure (← parenAlignedType t al l.pos, { ai with aligned := none, lastAligned := none })
      | none => pure (t, ai)
  let r ← declaratorWith H t d site (pas, dp) ownDef
  if startsWithPointer d then
    -- The attributes there appertain to a type: GCC ignores those of a
    -- declaration, with a warning (`int (__attribute__((weak)) *p);`
    -- declares a `p` that is not weak; #543). Before a function or an
    -- array declarator they apply to the declaration (`void
    -- (__attribute__((weak)) g(void));` declares a weak `g`).
    warnDeclAttrsOnType ai l.pos
    warnTypeNoreturns ai.noreturns
    return r
  let r := { r with attrs := r.attrs.merge { ai with modes := #[], noreturns := #[], mayAlias := none } }
  if (match d with | .mk _ dd' => hasSuffixAttrs dd') then
    warnTypeNoreturns ai.noreturns
    return r
  return r.addNoreturns ai.noreturns

/-- `directDecl` for an array declarator (`innerPre`, `sizeX` and `arrAttrs`
from its `DirectPre.array`), out of line as the rarer case (ledger 72). -/
@[noinline] partial def directDeclArray (H : Hooks) (t : QualType) (l : Loc) (inner : DirectDecl)
    (qs : Array TypeQual) (isStatic : Bool) (size : ArraySize) (site : AttrSite)
    (innerPre : DirectPre) (sizeX : Option AExpr) (arrAttrs : AttrInfo) (ownDef : Bool) :
    ElabM Declared := do
  -- Attributes after the brackets appertain to the array type.
  warnTypeNoreturns arrAttrs.noreturns
  if arrAttrs.aligned.isSome then
    fail l.pos "unsupported.attribute" "attribute 'aligned' is not supported here"
  if let some p := arrAttrs.mayAlias then
    fail p "unsupported.attribute" "attribute 'may_alias' on an array type is not supported"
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
  match ← qualLayoutOf? t with
  | none =>
    if !t.ty.isVLA then
      fail pos "decl.array-incomplete-element" s!"array type has incomplete element type '{← showType t}'"
  | some l =>
    -- Only an aligned typedef can make the size not a multiple of the
    -- alignment; GCC rejects arrays of it.
    if l.size > 0 && l.align > l.size then
      fail pos "decl.array-alignment" "alignment of array elements is greater than element size"
    if l.size % l.align != 0 then
      fail pos "decl.array-alignment" "size of array element is not a multiple of its alignment"
  -- C11 6.7.2.1p3: a structure with a flexible array member (or a union
  -- containing one) is not an array element; GNU C allows it.
  if (← containsFlexibleArray t.ty) && !(← gnuOk pos) then
    error pos "decl.flexible-array-element" "array of a structure with a flexible array member"
  let len ← match size with
    | .none => pure ArrayLen.incomplete
    | .star sl =>
      profileCheck pos .vla "[*]"
      modify fun s => { s with starUses := s.starUses.push pos }
      -- `[*]` only in a function prototype (6.7.6.2p4).
      if (← currentScopeKind) != .prototype then
        fail pos "decl.vla-star" "'[*]' not allowed in other than function prototype scope"
      -- The `*` as written, which the adjustment of a parameter's own
      -- array drops (`TypedSource.WrittenPart.star`, #514).
      keepWritten (.star sl.pos (.ofPair sl.first sl.last))
      pure ArrayLen.unspecified
    | .expr _ =>
      let x ← match sizeX with
        | some x => pure x
        | none => fail pos "internal.declarator" "internal error: an array size not typed"
      if !x.ty.ty.isInteger then
        fail pos "decl.array-size-type" "size of array has non-integer type"
      let s ← get
      match (evalIntConstExpr s x.toAstConst).run false with
      | .error (.divByZero p) => fail p "const.div-by-zero" "division by zero in the array size"
      | .ok (_, true) =>
        -- GCC does not treat a size whose evaluation overflows as an
        -- integer constant expression: the array is variably modified,
        -- an error at file scope.
        fail pos "decl.array-size-overflow"
          "integer overflow in the array size, so it is not an integer constant expression"
      | .ok (v, false) =>
        -- The size gives its value only (`dropped`).
        dropped x
        recordFold x v
        keepConst .arrayBound x v
        if v < 0 then fail pos "decl.array-size-negative" "size of array is negative"
        if v == 0 && !(← gnuOk pos) then
          error pos "decl.array-size-zero" "zero-size array"
        pure (ArrayLen.fixed v.toNat)
      | .error _ => variableBound x pos
  -- A variable length array declarator as written, which the type does
  -- not keep (a parameter's is adjusted to a pointer), with its span
  -- (`TypedSource.WrittenPart.vlaDeclarator`, #530).
  match len with
  | .variable u => keepWritten (.vlaDeclarator (some u) l.pos (.ofPair l.first l.last))
  | .unspecified => keepWritten (.vlaDeclarator none l.pos (.ofPair l.first l.last))
  | _ => pure ()
  -- No object may be larger than the target's largest `ptrdiff_t` (GCC's
  -- limit), so neither may an array type.
  if let (.fixed n, some el) := (len, ← layoutOf? t.ty) then
    let tg ← target
    if n * el.size > tg.intMax tg.ptrdiffT then
      fail pos "decl.array-too-large" "size of array exceeds the maximum object size"
  -- Nor may its length, when the element is a variable length array
  -- (GCC: "size of array is too large"), so that the length, which a
  -- parameter declared as an array keeps (`Ast.OuterBound`), is a
  -- constant `--emit=c` can print.
  if let .fixed n := len then
    let tg ← target
    if n > tg.intMax tg.ptrdiffT then
      fail pos "decl.array-too-large" "size of array exceeds the maximum object size"
  let (aq, aa) := quals qs
  let outer := isDirectName inner
  if (!aq.isNone || aa || isStatic) && !(outer && site == .param) then
    error pos "decl.array-qualifier" "qualifiers or 'static' in an array declarator outside a parameter"
  let a := CType.array t len
  recordArray t len a rfl
  let r ← directDecl H (.ofType a) inner site innerPre ownDef
  return if outer then
    { r with arrayQuals := aq, arrayAtomic := if aa then some pos else none, arrayStatic := isStatic }
  else r

partial def directDecl (H : Hooks) (t : QualType) (dd : DirectDecl) (site : AttrSite)
    (pre : DirectPre) (ownDef : Bool := false) : ElabM Declared := do
  match dd, pre with
  | .name l n _, .name ai =>
    return { name := some (n, l.pos), type := t, attrs := ai, nameNoreturns := ai.noreturns.size }
  | .abstract, _ => return { name := none, type := t }
  | .paren l _ d, .paren ai pas dp =>
    directDeclParen H t l d site ai pas dp ownDef
  | .array l inner qs isStatic size _, .array innerPre sizeX arrAttrs =>
    directDeclArray H t l inner qs isStatic size site innerPre sizeX arrAttrs ownDef
  | .func l inner ps _, .func innerPre ai =>
    let pos := l.pos
    match t.ty with
    | .function _ => fail pos "decl.function-returning-function" "function cannot return a function"
    | .array .. => fail pos "decl.function-returning-array" "function cannot return an array"
    | _ => pure ()
    let ret := t.unqual.withWritten t.written
    if t.quals.mayAlias then
      modify fun s => if s.mayAliasResults.any (·.same t.ty) then s
        else { s with mayAliasResults := s.mayAliasResults.push t.ty }
    let (ft, infos, kr, scope) ← funParams H ret ps pos (own := ownDef && isDirectName inner)
    if t.quals.align > 0 then
      let n? := if site == .decl then directName? inner else none
      modify fun s => { s with alignedResults := s.alignedResults.push (ft, t.quals.align, n?) }
    -- C11 6.7.6.3p3: an identifier list only in the declarator of a
    -- function definition, so never in a nested function declarator.
    if let some ns := kr then
      if !ns.isEmpty && !isDirectName inner then
        error pos "decl.identifier-list" "parameter names (without types) in a function declaration"
    let r ← directDecl H (.ofType (.function ft)) inner site innerPre ownDef
    -- C23 attributes after the parameter list appertain to the function
    -- type, which GCC ignores `noreturn` and the attributes conflicting
    -- with it on (`int f(void) [[gnu::noreturn]]`).
    warnTypeNoreturns ai.noreturns
    let r := { r with attrs := r.attrs.merge { ai with noreturns := #[] } }
    if isDirectName inner then
      return { r with params := some infos, krNames := kr, paramScope := scope,
                      resultAlign := some t.quals.align }
    return r
  | _, _ => fail default "internal.declarator" "internal error: a declarator typed as another"

/-- A variable length array declarator with the (non-constant) size
expression `x`: a fresh hidden bound, whose size expression is pending
until the enclosing declaration takes it. Only inside a function or in a
function prototype (C11 6.7.6.2p2). -/
partial def variableBound (x : AExpr) (pos : SrcPos) : ElabM ArrayLen := do
  profileCheck pos .vla
  if (← getFn).isNone && (← currentScopeKind) != .prototype && !(← get).vmTypeName then
    fail pos "decl.vla-file-scope" "variably modified type at file scope"
  -- A size that reads a bound (a `__vla_bound` object, in the reserved
  -- name space, of the --emit=c output, or a hidden bound) is that bound.
  if let .conv .lvalue y _ _ _ := x.node then
   if let .mk (.var (.local u)) ut _ _ _ := y.unparen then
    if (u.startsWith "__vla_bound" || TypedSource.TempId.kind? u == some .vlaBound) &&
        ut.ty == (← sizeTType).ty && ut.quals == Quals.none then
      if (← getFn).isSome then
        -- (The size as written, #514.)
        keepWritten (.boundSize u x)
        return .variable u
  -- A hidden bound, which lowering makes (`TypedSource.TempId`).
  let b ← freshTemp .vlaBound
  modify fun s => { s with pendingBounds := s.pendingBounds.push (b, x, pos),
                           vmSizeExprs := s.vmSizeExprs + 1 }
  return .variable b

/-- Elaborate a parameter list into a function type. `own` is set for a
function definition's own parameter list (`declarator`'s `ownDef`). -/
partial def funParams (H : Hooks) (ret : QualType) (ps : Params) (pos : SrcPos) (own : Bool := false) :
    ElabM (FunType × Array ParamInfo × Option (Array (String × SrcPos)) ×
      (Array (String × OrdBinding) × Array (String × TagBinding))) := do
  match ps with
  | .empty as =>
    -- (GNU attributes alone there, which GCC 14 ignores, typing their
    -- arguments, #548.)
    keepIgnoredAttrArgs H.raw as
    -- C23: `()` is `(void)`.
    return (.mk ret [] false (← isC23), #[], none, (#[], #[]))
  | .identList names =>
    if (← isC23) then
      fail pos "decl.identifier-list" "identifier lists are not allowed in C23"
    return (.mk ret [] false false, #[], some (names.map fun (l, n) => (n, l.pos)), (#[], #[]))
  | .prototype params variadic =>
    -- The parameters whose addresses later declarators take
    -- (`ProtoParams`).
    -- The record of its parameters, for the bounds as written that refer
    -- to them (`ProtoParams`, `TypedSource.WrittenPart.prototypeParams`):
    -- the span of its parameter declarations, and the prototype it is in,
    -- if any, with how many of that one's parameters are in scope.
    let pspan : TypedSource.Span := match (params[0]? : Option Syntax.ParamDecl), params.back? with
      | some (.mk l0 ..), some (.mk l1 ..) => .ofPair l0.first l1.last
      | _, _ => {}
    let st ← get
    let outer := if (st.scopes.back?.map (·.kind)) == some .prototype then
      st.protoParams.head?.map fun pp => (pp.span, pp.locals.size) else none
    set { st with protoParams := { span := pspan, outer } :: st.protoParams }
    let popProto : ElabM ProtoParams := do
      let s ← get
      set { s with protoParams := s.protoParams.tail }
      return s.protoParams.headD {}
    let r ← tryCatch (withScope .prototype do
      let mut infos : Array ParamInfo := #[]
      let n := params.size
      for h : i in [0:n] do
        let .mk l specs decl attrs := params[i]
        -- The bounds of the whole parameter declaration: its specifiers
        -- (`typeof`) and its declarator.
        let pending0 := (← get).pendingBounds
        let stars0 := (← get).starUses
        modify fun s => { s with pendingBounds := #[], starUses := #[] }
        let s ← tryCatch (elabSpecs H specs l.pos false .param) fun e => do
          modify fun s => { s with pendingBounds := pending0, starUses := stars0 }
          throw e
        if (s.storage.isSome && s.storage != some .register) || s.threadLocal then
          error l.pos "decl.param-storage" "invalid storage class for a parameter"
        if s.constexpr then error l.pos "decl.constexpr-param" "'constexpr' on a parameter"
        if s.isInline || s.noreturn || s.alignas.isSome then
          error l.pos "decl.param-specifier" "invalid specifier for a parameter"
        let d ← tryCatch (declarator H s.type decl .param) fun e => do
          modify fun s => { s with pendingBounds := pending0, starUses := stars0 }
          throw e
        let bounds := (← get).pendingBounds
        let stars := (← get).starUses
        modify fun s => { s with pendingBounds := pending0, starUses := stars0 }
        -- Inside a function, the prototype is not a definition's: its size
        -- expressions are treated as `*` (6.7.6.2p5) and not evaluated
        -- (GCC 14 evaluates none, as a black box), and the objects typing
        -- made in them are declared all the same (`dropped`, #509). A
        -- definition's are evaluated on entry (`ParamInfo.bounds`).
        if (← getFn).isSome then
          for (_, x, _) in bounds do dropped x
        -- The bounds as written, which only a definition evaluates, of its
        -- own parameters: kept (`TypedSource.WrittenPart.prototypeBound`,
        -- #508), except a definition's own (`own`), which it evaluates on
        -- entry (6.9.1p10). (Each lists the parameters in scope, so
        -- keeping and then dropping them would be quadratic in the number
        -- of parameters, #539.)
        if !bounds.isEmpty && !own then
          -- (Each refers to the record of the prototype's parameters,
          -- kept once when it ends, by its span, and to those declared so
          -- far, by their number: listing them at each bound was quadratic
          -- in the number of parameters, #546.)
          let (sc, k) ← modifyGet fun st => match st.protoParams with
            | pp :: rest => ((pp.span, pp.locals.size), { st with protoParams := { pp with used := true } :: rest })
            | [] => (({}, 0), st)
          for (b, x, _) in bounds do keepWritten (.prototypeBound b x sc k)
        -- The GNU attributes after the declarator, with the parameter's
        -- others, as after a K&R parameter's declarator.
        let ta ← processAttrs H .param attrs { s.attrs.merge d.attrs with modes := #[] }
        rejectSection ta d.name
        let d := { d with attrs := { ta with modes := declModes s.attrs d.attrs ta } }
        let dpos := (d.name.map (·.2)).getD l.pos
        warnSpecDeprecated s dpos
        warnIgnoredParamAttrs ta d.type dpos
        if d.type.ty.isVoid then
          if n == 1 && d.name.isNone && !variadic && d.type.quals.isNone then
            -- (`(void)`, and `(V)` with `typedef void V;`: the parameter
            -- as written, with the typedef name, which the function type,
            -- without parameters, does not keep, and which C23's `()`,
            -- the same type, does not have,
            -- `TypedSource.WrittenPart.voidParam`, #518, #527.)
            keepWritten (.voidParam d.type l.pos (.ofPair l.first l.last))
            return (.mk ret [] false true, #[], none, (#[], #[]))
          fail dpos "decl.void-param" "parameter has type void"
        if let some ns := d.krNames then
          if !ns.isEmpty then
            error dpos "decl.identifier-list" "parameter names (without types) in a function declaration"
        let declared := d.type
        -- `mode` gives the parameter its type before the adjustment, as in
        -- GCC (`double x __attribute__((mode(SF)))` is a `float`).
        let d := { d with type := ← applyMode d.type d.attrs.modes }
        -- `may_alias` applies to the parameter's type after the adjustment,
        -- as in GCC 14 (`double a[2] __attribute__((may_alias))` is a
        -- may-alias `double *`, and so is the pointer a function
        -- parameter's type becomes).
        let adjusts := d.type.ty matches .array .. | .function _
        let d ← if adjusts then pure d else do pure { d with type := ← applyMayAlias d.type d.attrs.mayAlias }
        let adj := adjustParam d.type d.arrayQuals
        -- `_Atomic` in the brackets makes the adjusted pointer atomic.
        let adj ← match d.arrayAtomic with
          | some p => makeAtomic adj p
          | none => pure adj
        let adj ← if adjusts then applyMayAlias adj d.attrs.mayAlias else pure adj
        -- The declaration as written: its identifier, which only a
        -- definition's parameter is an object for, its type before the
        -- adjustment, and its qualifiers, which the function type does not
        -- keep (`TypedSource.WrittenPart.param`, #524). (For every
        -- declaration, so that the list as written is there.)
        keepWritten (.param (d.name.map (·.1)) declared adj d.arrayStatic l.pos (.ofPair l.first l.last))
        if let some (nm, p) := d.name then
          if (← lookupOrdinaryHere nm).isSome then
            error p "decl.redeclared" s!"redefinition of parameter '{nm}'"
          -- Later parameters see the adjusted type (C11 6.7.6.3p7): in
          -- `int a[], int b[sizeof a]`, `sizeof a` is the size of a pointer.
          bindOrdinary nm (.local nm adj)
          -- Deprecated for the later parameters' declarators too (GCC 14:
          -- `int n __attribute__((deprecated)), int a[n]`).
          if let some (msg, _) := ta.deprecated then noteDeclaration nm p (some msg)
          modify fun st => { st with protoParams := match st.protoParams with
            | pp :: rest =>
              { pp with declared := pp.declared.insert nm, locals := pp.locals.push (nm, adj),
                        registers := if s.storage == some .register then pp.registers.insert nm
                                     else pp.registers.erase nm } :: rest
            | [] => [] }
        infos := infos.push { name := d.name.map (·.1), declared := d.type, adjusted := adj, pos := dpos,
                              register := s.storage == some .register, bounds, stars,
                              outerStatic := d.arrayStatic, deprecated := ta.deprecated.map (·.1) }
      -- A variably modified parameter's type in the function type has
      -- unspecified bounds (6.7.6.3p12): callers do not see the bounds.
      -- Any other parameter's type is kept as it is, shared with the
      -- type it was written with (`eraseBounds` would copy it along its
      -- pointers and return types; issue #19).
      -- (Parameters of one variably modified type, as through one
      -- typedef, share its erased type: erased once, not once for each,
      -- #539.)
      let mut psA : Array QualType := #[]
      let mut prev : Option (QualType × QualType) := none
      for i in infos do
        let q := i.adjusted.unqual.withWritten i.adjusted.written
        if (← isVMM q.ty) then
          let e := match prev with
            | some (pq, pe) =>
              if q.quals == pq.quals && q.written == pq.written &&
                  withPtrEq q.ty pq.ty (fun _ => CType.beqS q.ty pq.ty)
                    (fun h => h ▸ (Ast.CType.beqS_iff _ _).2 rfl) then pe
              else eraseBounds q
            | none => eraseBounds q
          prev := some (q, e)
          psA := psA.push e
        else psA := psA.push q
      let ps := psA.toList
      let ft : FunType := .mk ret ps variadic true
      let (ords, tags) ← innermostBindings
      let ords := ords.filter fun | (_, .local ..) => false | _ => true
      let st ← get
      let depth := st.scopes.size - 1
      let deps := ords.filterMap fun (n, _) => (st.deprecations.byScope[(n, depth)]?).map (n, ·)
      modify fun st => { st with paramScopeDeps := deps }
      return (ft, infos, none, (ords, tags))) fun e => do let _ ← popProto; throw e
    let pp ← popProto
    -- The record of its parameters, when a bound as written refers to it
    -- (or to a prototype in it), and then the prototype around it is
    -- referred to too (`TypedSource.WrittenPart.prototypeParams`, #546).
    if pp.used then
      keepWritten (.prototypeParams pp.span pp.locals pp.outer)
      if pp.outer.isSome then
        modify fun st => { st with protoParams := match st.protoParams with
          | o :: rest => { o with used := true } :: rest
          | [] => [] }
    let (ft, infos, kr, binds) := r
    return (ft, infos.map fun i => { i with addrTaken := i.name.any pp.addrTaken.contains }, kr, binds)

partial def elabTypeName (H : Hooks) (tn : TypeName) : ElabM QualType := do
  let .mk l specs decl := tn
  let s ← elabSpecs H specs l.pos false .decl
  if s.autoType then fail l.pos "decl.auto-type" "'__auto_type' in a type name"
  if s.storage.isSome || s.threadLocal || s.constexpr then
    error l.pos "decl.typename-storage" "storage class in a type name"
  warnSpecDeprecated s l.pos
  let d ← declarator H s.type decl .decl
  if let some ns := d.krNames then
    if !ns.isEmpty then
      error l.pos "decl.identifier-list" "parameter names (without types) in a type name"
  -- `mode` applies in a type name as in a declaration (#351):
  -- `sizeof(int __attribute__((mode(QI))))` is 1. So does `may_alias`
  -- (GCC 14: `(double __attribute__((may_alias)) *) p` is a `may_alias`
  -- pointer to `double`).
  applyMayAlias (← applyMode d.type (declModes s.attrs d.attrs)) (declMayAlias s.attrs d.attrs)

end

end LeanCFrontend.Elab
