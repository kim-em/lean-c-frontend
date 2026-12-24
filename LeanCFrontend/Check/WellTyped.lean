/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Ast.HelperSites
import LeanCFrontend.Float.CView
import LeanCFrontend.Util.KString
import LeanCFrontend.Util.KMap

/-!
# The `WellTyped` judgement

This file is the trust base of the checker (PLAN.md, *Proofs*, checker
soundness). It transcribes the typing constraints of C11 as they apply to
*elaborated* terms: every conversion is explicit, every operator is resolved
to a typed form, and so each rule is a local condition on a node, its
children's types and value categories, and the tables of the program.

`LeanCFrontend.Check.Checker` decides it, and
`LeanCFrontend.Check.Soundness` proves the checker sound. Nothing here is
used by, or uses, the elaborator. Changes to this file need human review.

How to read it:

* `WellTyped t p` (at the end) is the judgement for a whole program, for the
  target `t`. It takes the `Target` explicitly (the program only records its
  name, and `WellTyped` requires `p.target = t.name`).
* Expressions, statements and automatic-initialisation steps are judged by
  the mutually inductive predicates `ExprWT`, `StmtWT` and `InitStepWT`, in
  an environment `Env` (the program, the current function's objects, the
  names in scope, the labels visible, the enclosing loops and `switch`).
  Each constructor is one node kind. Its local condition is a separate
  definition (`ArithOK`, `ConvOK`, ...) whose doc comment cites the C11
  clauses it transcribes.
* Static initialisers are judged by denotation: both the typed and the
  flattened forms denote the contents of the object (bytes and relocations),
  and the two contents must be equal (`InitAgrees`).

Conventions. Types are compared with `QualType.erase`/`CType.erase`, which
forget the typedef names types were written with (they are for diagnostics
only). "Rvalue" is the AST's value category `.rvalue`; function designators
are recorded with category `.lvalue`. `long double` values are supported
on a target whose `long double` format the frontend has values of
(`Target.floatSupported`, `Target.longDoubleValues`): binary64 (GCC's
`-mlong-double-64`), where they compute as `double` does (the arithmetic and
comparison kinds `double`), binary128 (AArch64) and x87 extended
(x86-64), which compute with the kinds `longDouble`; elsewhere `long double` is not an arithmetic type of values
here, and no rvalue has it. No rvalue has type `long double _Complex`.
Complex types (`float _Complex`, `double _Complex`) are arithmetic and
scalar but not real types (6.2.5p17, p18, p21): `isRealTy` excludes them,
`isArithTy` and `isScalarTy` include them, and the complex rules
(docs/AST.md, *Complex arithmetic*) are the `complexOf?` branches of
`ArithOK`, `UnaryOK`, `CmpOK` and `CompoundAssignOK`.
-/

namespace LeanCFrontend.Ast

/-! ## Type identity -/

mutual
/-- Forget the typedef names a type was written with. -/
def CType.erase : CType → CType
  | .pointer q => .pointer q.erase
  | .array q n => .array q.erase n
  | .function f => .function f.erase
  | .atomic b sz al => .atomic b.erase sz al
  | t => t
def QualType.erase : QualType → QualType
  | .mk t q _ => .mk t.erase q none
def FunType.erase : FunType → FunType
  | .mk r ps v p => .mk r.erase (QualType.eraseList ps) v p
def QualType.eraseList : List QualType → List QualType
  | [] => []
  | q :: qs => q.erase :: QualType.eraseList qs
end

/-- The type an array object of known length has in its own initialiser
when its declarator gave no length: the same array type, of unknown size,
which only the end of the initialiser completes (C11 6.2.1p7, 6.7.9p22).
`none` for a type that is not an array of known length. -/
def QualType.incompleteView : QualType → Option QualType
  | .mk (.array e (.fixed _)) q w => some (.mk (.array e .incomplete) q w)
  | _ => none

/-! The kernel decides type equality (`DecidableEq`) through `CType.beqK`,
`CType.beqS` written with the recursors: unfolding a structural recursion
costs the kernel its `brecOn` table at every step, which made type equality
a large part of deciding `checkFunction` (issue #410). The typedef names are
compared by `strEqK`. The compiled code uses `CType.beqS` (`@[csimp]`). -/

/-- `decide (q = q')`, field by field (`Quals.beqK_eq`). -/
def Quals.beqK (q q' : Quals) : Bool :=
  q.const == q'.const && q.volatile == q'.volatile && q.restrict == q'.restrict &&
    Nat.beq q.align q'.align && q.mayAlias == q'.mayAlias

theorem Quals.beqK_eq (q q' : Quals) : Quals.beqK q q' = decide (q = q') := by
  cases q; cases q'; apply Bool.eq_iff_iff.2; simp [Quals.beqK, Nat.beq_eq, and_assoc]

/-- `decide (w = w')`, the names compared by `strEqK` (`optStrEqK_eq`). -/
def optStrEqK : Option String → Option String → Bool
  | none, none => true
  | some s, some s' => strEqK s s'
  | _, _ => false

theorem optStrEqK_eq (w w' : Option String) : optStrEqK w w' = decide (w = w') := by
  cases w <;> cases w' <;> simp only [optStrEqK] <;> first | rfl |
    exact Bool.eq_iff_iff.2 (by simp [strEqK_iff])

/-! The minor premises of `CType.beqK`, by constructor: each compares the
constructor's fields with those of the other type, the recursive ones
through the induction hypothesis. -/

namespace BeqK
def void : CType → Bool | .void => true | _ => false
def int (k : IntKind) : CType → Bool | .int k' => decide (k = k') | _ => false
def enum (k : EnumId) : CType → Bool | .enum k' => decide (k = k') | _ => false
def float (k : FloatKind) : CType → Bool | .float k' => decide (k = k') | _ => false
def complex (k : FloatKind) : CType → Bool | .complex k' => decide (k = k') | _ => false
def pointer (_ : QualType) (ih : QualType → Bool) : CType → Bool
  | .pointer b => ih b | _ => false
def array (_ : QualType) (n : ArrayLen) (ih : QualType → Bool) : CType → Bool
  | .array b m => ih b && decide (n = m) | _ => false
def function (_ : FunType) (ih : FunType → Bool) : CType → Bool
  | .function g => ih g | _ => false
def composite (k : CompositeId) : CType → Bool | .composite k' => decide (k = k') | _ => false
def nullptr : CType → Bool | .nullptr => true | _ => false
def atomic (_ : CType) (s x : Nat) (ih : CType → Bool) : CType → Bool
  | .atomic b s' y => ih b && decide (s = s') && decide (x = y) | _ => false
def qmk (_ : CType) (q : Quals) (w : Option String) (ih : CType → Bool) : QualType → Bool
  | .mk t' q' w' => ih t' && Quals.beqK q q' && optStrEqK w w'
def fmk (_ : QualType) (_ : List QualType) (v p : Bool) (ihr : QualType → Bool)
    (ihp : List QualType → Bool) : FunType → Bool
  | .mk r' ps' v' p' => ihr r' && ihp ps' && decide (v = v') && decide (p = p')
def nil : List QualType → Bool | [] => true | _ => false
def cons (_ : QualType) (_ : List QualType) (ihh : QualType → Bool)
    (iht : List QualType → Bool) : List QualType → Bool
  | b :: bs => ihh b && iht bs | [] => false
end BeqK

/-- `CType.beqS` with the recursors (`CType.beqK_eq`). -/
noncomputable def CType.beqK : CType → CType → Bool :=
  @CType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic BeqK.qmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `QualType.beqS` with the recursors (`QualType.beqK_eq`). -/
noncomputable def QualType.beqK : QualType → QualType → Bool :=
  @QualType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic BeqK.qmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `FunType.beqS` with the recursors (`FunType.beqK_eq`). -/
noncomputable def FunType.beqK : FunType → FunType → Bool :=
  @FunType.rec (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic BeqK.qmk
    BeqK.fmk BeqK.nil BeqK.cons
/-- `QualType.beqListS` with the recursors (`QualType.beqListK_eq`). -/
noncomputable def QualType.beqListK : List QualType → List QualType → Bool :=
  @CType.rec_1 (fun _ => CType → Bool) (fun _ => QualType → Bool) (fun _ => FunType → Bool)
    (fun _ => List QualType → Bool) BeqK.void BeqK.int BeqK.enum BeqK.float BeqK.complex
    BeqK.pointer BeqK.array BeqK.function BeqK.composite BeqK.nullptr BeqK.atomic BeqK.qmk
    BeqK.fmk BeqK.nil BeqK.cons

mutual
theorem CType.beqK_eq : (a b : CType) → CType.beqK a b = CType.beqS a b
  | .pointer x, b => by
    cases b <;> simp only [CType.beqS] <;> first | rfl | exact QualType.beqK_eq x _
  | .array x n, b => by
    cases b <;> simp only [CType.beqS] <;> first | rfl | (rw [← QualType.beqK_eq x]; rfl)
  | .function f, b => by
    cases b <;> simp only [CType.beqS] <;> first | rfl | exact FunType.beqK_eq f _
  | .atomic x s a, b => by
    cases b <;> simp only [CType.beqS] <;> first | rfl | (rw [← CType.beqK_eq x]; rfl)
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b
  | .nullptr, b => by cases b <;> simp only [CType.beqS] <;> rfl
theorem QualType.beqK_eq : (a b : QualType) → QualType.beqK a b = QualType.beqS a b
  | .mk t q w, .mk t' q' w' => by
    simp only [QualType.beqS, ← CType.beqK_eq t t', ← Quals.beqK_eq, ← optStrEqK_eq]; rfl
theorem FunType.beqK_eq : (a b : FunType) → FunType.beqK a b = FunType.beqS a b
  | .mk r ps v p, .mk r' ps' v' p' => by
    simp only [FunType.beqS, ← QualType.beqK_eq r r', ← QualType.beqListK_eq ps ps']; rfl
theorem QualType.beqListK_eq : (a b : List QualType) → QualType.beqListK a b = QualType.beqListS a b
  | [], b => by cases b <;> simp only [QualType.beqListS] <;> rfl
  | x :: xs, b => by
    cases b <;> simp only [QualType.beqListS] <;> first | rfl |
      (rw [← QualType.beqK_eq x, ← QualType.beqListK_eq xs]; rfl)
end

@[csimp] theorem CType.beqK_eq_beqS : @CType.beqK = @CType.beqS := by
  funext a b; exact CType.beqK_eq a b

@[csimp] theorem QualType.beqK_eq_beqS : @QualType.beqK = @QualType.beqS := by
  funext a b; exact QualType.beqK_eq a b

@[csimp] theorem FunType.beqK_eq_beqS : @FunType.beqK = @FunType.beqS := by
  funext a b; exact FunType.beqK_eq a b

instance : DecidableEq CType := fun a b =>
  decidable_of_iff (CType.beqK a b) (by rw [CType.beqK_eq]; exact CType.beqS_iff a b)
instance : DecidableEq QualType := fun a b =>
  decidable_of_iff (QualType.beqK a b) (by rw [QualType.beqK_eq]; exact QualType.beqS_iff a b)
instance : DecidableEq FunType := fun a b =>
  decidable_of_iff (FunType.beqK a b) (by rw [FunType.beqK_eq]; exact FunType.beqS_iff a b)

/-! The `BEq` of types is `CType.beqS`, which is lawful (`CType.beqS_iff`).
(When `DecidableEq` was decided by `CType.beqS` itself, the elaborator found
this through `instLawfulBEq`, by unfolding.) -/

instance : LawfulBEq CType where
  eq_of_beq h := (CType.beqS_iff _ _).1 h
  rfl := (CType.beqS_iff _ _).2 rfl
instance : LawfulBEq QualType where
  eq_of_beq h := (QualType.beqS_iff _ _).1 h
  rfl := (QualType.beqS_iff _ _).2 rfl
instance : LawfulBEq FunType where
  eq_of_beq h := (FunType.beqS_iff _ _).1 h
  rfl := (FunType.beqS_iff _ _).2 rfl

end LeanCFrontend.Ast

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-! ## Integer types on the target (C11 6.2.5, 6.2.6.2, 6.3.1.1) -/

/-- The smallest value of an integer kind (C11 6.2.6.2; two's complement,
no padding bits, on both targets). -/
def minVal (t : Target) (k : IntKind) : Int :=
  if k = .bool then 0 else if t.isSigned k then -(2 ^ (t.intWidth k - 1) : Int) else 0

/-- The largest value of an integer kind. `_Bool` holds 0 and 1 (6.2.5p2). -/
def maxVal (t : Target) (k : IntKind) : Int :=
  if k = .bool then 1
  else if t.isSigned k then (2 ^ (t.intWidth k - 1) : Int) - 1
  else (2 ^ t.intWidth k : Int) - 1

/-- `v` is a value of integer kind `k`. -/
def Representable (t : Target) (k : IntKind) (v : Int) : Prop :=
  minVal t k ≤ v ∧ v ≤ maxVal t k

instance : Decidable (Representable t k v) := by unfold Representable; infer_instance

/-- Every value of `a` is a value of `b`. -/
def fitsAll (t : Target) (a b : IntKind) : Bool :=
  decide (minVal t b ≤ minVal t a ∧ maxVal t a ≤ maxVal t b)

/-- Integer promotion (C11 6.3.1.1p2): a type of rank below `int` becomes
`int` if `int` holds all its values, and `unsigned int` otherwise; `int`,
`unsigned int` and types of higher rank are unchanged. (An enumerated type
is promoted through its compatible type, see `promotedKindOf`.) -/
def promoteKind (t : Target) (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then (if fitsAll t k .int then .int else .uint) else k

/-- The unsigned type corresponding to a signed type (6.2.5p6). -/
def toUnsignedKind : IntKind → IntKind
  | .char | .schar => .uchar
  | .short => .ushort
  | .int => .uint
  | .long => .ulong
  | .llong => .ullong
  | .int128 => .uint128
  | .bits _ w => .bits false w
  | k => k

/-- The element kinds of an array that a string literal initialises
(6.7.9p14–15): a character type, or (either signedness of) `wchar_t`,
`char16_t` or `char32_t`. -/
def isStringElemKind (t : Target) (k : IntKind) : Bool :=
  k == .char || k == .schar || k == .uchar ||
  [t.wcharT, t.char16T, t.char32T].any fun w => toUnsignedKind w == toUnsignedKind k

/-- Code units that a string initialises elements of kind `k` with: each
fits the element's width. -/
def unitsFit (t : Target) (k : IntKind) (units : Array Nat) : Bool :=
  units.all (· < 2 ^ t.intWidth k)

/-- The common type of two promoted integer types, C11 6.3.1.8p1, the
integer part, rule by rule. -/
def commonInt (t : Target) (a b : IntKind) : IntKind :=
  -- "If both operands have the same type, then no further conversion".
  if a = b then a
  -- "both signed or both unsigned: the type of lesser rank is converted".
  else if t.isSigned a = t.isSigned b then (if a.rank ≥ b.rank then a else b)
  else
    let u := if t.isSigned a then b else a
    let s := if t.isSigned a then a else b
    -- "unsigned rank greater or equal: converted to the unsigned type".
    if u.rank ≥ s.rank then u
    -- "the signed type can represent all values of the unsigned type".
    else if fitsAll t u s then s
    -- "Otherwise, both ... the unsigned integer type corresponding to the
    -- type of the operand with signed integer type".
    else toUnsignedKind s

/-! ## Types of the program -/

section
variable (t : Target) (p : Program)

/-- The integer kind of an integer type: a standard kind, or an enumerated
type's compatible type (6.7.2.2p4). -/
def intKindOf : CType → Option IntKind
  | .int k => some k
  | .enum id => (p.enums[id]?).map (·.compatible)
  | _ => none

/-- Integer types (6.2.5p17): the standard kinds and enumerated types. -/
def isIntegerTy (ty : CType) : Bool := (intKindOf p ty).isSome

/-- GCC's type of a bit-field member's values: its declared type when the
field is as wide; otherwise the standard integer type of exactly its width
and signedness (`signed char`, `short`, `int`, `long` and their unsigned
versions), if there is one; otherwise GCC's type of that width
(`IntKind.bits`). `none` when the declared type is not an integer type.
(`Elab.bitFieldOwnType` computes it in the elaborator.) -/
def bitFieldOwnTy (m : Member) : Option CType := do
  let bf ← m.bitField
  let k ← intKindOf p m.type.ty
  if bf.width = t.intWidth k then return m.type.ty
  let std := [IntKind.schar, .uchar, .short, .ushort, .int, .uint, .long, .ulong]
  match std.find? fun k => t.intWidth k == bf.width && t.isSigned k == bf.signed with
  | some k => return .int k
  | none => return .int (.bits bf.signed bf.width)

/-- The type of the values a member of a transparent union receives as an
argument (docs/AST.md, *Transparent unions*): for an ordinary member, its
non-atomic type; for a bit-field, GCC's type of its values
(`bitFieldOwnTy`). -/
def transparentMemberTy (m : Member) : Option CType :=
  match m.bitField with
  | none => some m.type.ty.nonAtomic
  | some _ => bitFieldOwnTy t p m

/-- Real types of values (6.2.5p17): integer types, `float` and `double`,
and `long double` when the frontend has values of its format on the target
(`Target.longDoubleValues`; they are unsupported otherwise). -/
def isRealTy (ty : CType) : Bool :=
  isIntegerTy p ty || ty = .float .float || ty = .float .double ||
    (t.longDoubleValues && ty = .float .longDouble)

/-- Complex types of values (6.2.5p11): `float _Complex` and `double
_Complex` (not `long double _Complex`, whose values are unsupported). -/
def isComplexTy : CType → Bool
  | .complex .float | .complex .double => true
  | _ => false

/-- Arithmetic types of values (6.2.5p18): the real and the complex
types. -/
def isArithTy (ty : CType) : Bool := isRealTy t p ty || isComplexTy ty

/-- Scalar types (6.2.5p21), plus C23 `nullptr_t`. -/
def isScalarTy (ty : CType) : Bool :=
  isArithTy t p ty || (match ty with | .pointer _ | .nullptr => true | _ => false)

def isPointerTy : CType → Bool
  | .pointer _ => true
  | _ => false

def isArrayTy : CType → Bool
  | .array _ _ => true
  | _ => false

def isFunctionTy : CType → Bool
  | .function _ => true
  | _ => false

def isCompositeTy : CType → Bool
  | .composite _ => true
  | _ => false

/-- The alignment in bytes of a complete object type (6.2.8), `none` for
`void`, function types and incomplete types. For an atomic type it is the
recorded alignment, which `sizeOfTy` validates; `none` for the 0 one of
an atomic structure or union that is incomplete (`atomicTyOK`). -/
def alignOfTy : CType → Option Nat
  | .void | .function _ => none
  | .int k => some (t.intLayout k).align
  | .enum id =>
    match p.enums[id]? with
    | some e => if e.complete then some (t.intLayout e.compatible).align else none
    | none => none
  | .float k => some (t.floatLayout k).align
  | .complex k => some (t.complexLayout k).align
  | .pointer _ | .nullptr => some t.pointer.align
  | .array (.mk e _ _) (.fixed _) => alignOfTy e
  | .array _ .incomplete | .array _ .unspecified => none
  | .array (.mk e _ _) (.variable _) => alignOfTy e
  | .composite id =>
    match p.composites[id]? with
    | some c => if c.complete then some c.align else none
    | none => none
  | .atomic _ _ al => if al = 0 then none else some al

/-- The types that may be made atomic (6.7.2.4p3, 6.7.3p3): not an array,
a function, `void` or an atomic type. -/
def isAtomicBase : CType → Bool
  | .array .. | .function _ | .void | .atomic .. => false
  | _ => true

/-- The size in bytes of a complete object type, `none` for `void`,
function types and incomplete types (6.2.5p1, 6.5.3.4). An atomic type
(6.2.5p27) is complete when its base type is, and its recorded size and
alignment are the ones the target gives the atomic version of the base:
the base's size, and `Target.atomicAlign` of the base's size and
alignment; or, for a structure or union, the base's own alignment (that of
an atomic type formed while the base was incomplete, as GCC lays it out:
docs/AST.md, *Atomic types*). -/
def sizeOfTy : CType → Option Nat
  | .void | .function _ => none
  | .int k => some (t.intLayout k).size
  | .enum id =>
    match p.enums[id]? with
    | some e => if e.complete then some (t.intLayout e.compatible).size else none
    | none => none
  | .float k => some (t.floatLayout k).size
  | .complex k => some (t.complexLayout k).size
  | .pointer _ | .nullptr => some t.pointer.size
  | .array (.mk e _ _) (.fixed n) => (sizeOfTy e).map (n * ·)
  | .array _ _ => none
  | .composite id =>
    match p.composites[id]? with
    | some c => if c.complete then some c.size else none
    | none => none
  | .atomic b sz al =>
    match sizeOfTy b, alignOfTy t p b with
    | some s, some a =>
      if isAtomicBase b && decide (s = sz) &&
          (decide (al = t.atomicAlign s a) || (isCompositeTy b && decide (al = a))) then some sz
      else none
    | _, _ => none

/-- An atomic type `.atomic b sz al` is well formed: complete (`sizeOfTy`),
or of an incomplete structure or union, with the size and alignment 0 it
records then. -/
def atomicTyOK (b : CType) (sz al : Nat) : Bool :=
  (sizeOfTy t p (.atomic b sz al)).isSome ||
    (isCompositeTy b && (sizeOfTy t p b).isNone && sz == 0 && al == 0)

/-- A complete object type (6.2.5p1). -/
def isCompleteObj (ty : CType) : Bool := (sizeOfTy t p ty).isSome

/-- The value of a constant `sizeof` of a type (6.5.3.4p2): its size, or 1
for `void` and function types, as GCC gives them. `none` for an incomplete
type and a variable length array type. -/
def sizeofValue : CType → Option Nat
  | .void | .function _ => some 1
  | ty => sizeOfTy t p ty

/-- The value of `_Alignof` of a type (6.5.3.4p3): its alignment, raised by
the alignments of aligned types (`Quals.align`) on it and on its array
elements, or, as GCC gives them, 1 for `void` and `Target.functionAlign`
(4 on AArch64, 1 on x86-64) for function types themselves (not as array
elements). The alignment of an array of known, variable
or unspecified length is its element type's. `none` for an incomplete
type. -/
def alignofValue : QualType → Option Nat
  | .mk .void _ _ => some 1
  | .mk (.function _) _ _ => some t.functionAlign
  | q => objAlign q
where
  /-- The alignment of an object type, or of an array of one. -/
  objAlign : QualType → Option Nat
    | .mk (.array el n) q _ =>
      match n with
      | .incomplete => none
      | _ => (objAlign el).map (max · q.align)
    | .mk ty q _ => (alignOfTy t p ty).map (max · q.align)

/-- A length that is not an integer constant expression: a hidden bound,
or `[*]` (6.7.6.2p4). -/
def _root_.LeanCFrontend.Ast.ArrayLen.nonConst : ArrayLen → Bool
  | .variable _ | .unspecified => true
  | _ => false

/-- Variable length array types (6.7.6.2p4): arrays with a non-constant
length, or of a variable length array element type. -/
def isVLATy : CType → Bool
  | .array (.mk e _ _) n => n.nonConst || isVLATy e
  | _ => false

/-- The size of a variable length array type as the canonical expression
that computes it (`docs/AST.md`, *Variably modified types*): a `size_t`
product `len * elemSize`, where `len` reads the hidden bound (or is the
constant length) and `elemSize` is the element's size, computed the same
way for a variable length array element and constant otherwise. Source
positions are not compared. -/
def vlaSizeB : CType → Expr → Bool
  | .array (.mk el _ _) n, .mk (.arith .mul (.unsigned w) len esz _) T .rvalue _ =>
    w == t.intWidth t.sizeT && T.ty == .int t.sizeT &&
    (match n, len with
     | .variable b, .mk (.conv .lvalue (.mk (.var (.local b')) T' .lvalue _) _ _ _) T'' .rvalue _ =>
       b == b' && T'.ty == .int t.sizeT && T''.ty == .int t.sizeT
     | .fixed k, .mk (.intConst k') T' .rvalue _ => k == k' && T'.ty == .int t.sizeT
     | _, _ => false) &&
    (if isVLATy el then vlaSizeB el esz
     else
       match esz, sizeOfTy t p el with
       | .mk (.intConst k) T' .rvalue _, some sz => k == sz && T'.ty == .int t.sizeT
       | _, _ => false)
  | _, _ => false

mutual
/-- Every integer kind in a type occurs (`IntKind.wf`: a `bits` type has a
width no standard type has), every composite and enum reference in it is in
range of its table, and every atomic type in it, also under pointers, is well formed: its base
is a complete object type that is neither an array, a function nor atomic,
and its recorded size and alignment are the target's (`sizeOfTy`), or its
base is an incomplete structure or union (`atomicTyOK`). -/
def tyOK : CType → Bool
  | .int k => k.wf
  | .enum id => decide (id < p.enums.size)
  | .composite id => decide (id < p.composites.size)
  | .pointer q => qtyOK q
  | .array q _ => qtyOK q
  | .function f => funTyOK f
  | .atomic b sz al => tyOK b && atomicTyOK t p b sz al
  | _ => true
def qtyOK : QualType → Bool
  | .mk ty _ _ => tyOK ty
def funTyOK : FunType → Bool
  | .mk r ps _ _ => qtyOK r && qtysOK ps
def qtysOK : List QualType → Bool
  | [] => true
  | q :: qs => qtyOK q && qtysOK qs
end

/-- The arithmetic an operator on operands of a (promoted) type is performed
in: two's-complement or modular arithmetic at the type's width, or
binary32/binary64, or the target's `long double` format (a binary64 `long
double` computes as `double`, another with the kind `longDouble`). -/
def arithKindOf (ty : CType) : Option ArithKind :=
  match ty with
  | .float .float => some .float
  | .float .double => some .double
  | .float .longDouble =>
    if t.longDouble64 then some .double else if t.longDoubleValues then some .longDouble else none
  | _ =>
    (intKindOf p ty).map fun k =>
      if t.isSigned k then .signed (t.intWidth k) else .unsigned (t.intWidth k)

/-- The type an operand of an arithmetic operator has after the integer
promotions: `float`, `double`, or a standard integer type that promotes to
itself. -/
def isPromotedArith : CType → Bool
  | .float .float | .float .double => true
  | .float .longDouble => t.longDoubleValues
  | .int k => decide (promoteKind t k = k)
  | _ => false

/-- The usual arithmetic conversions (6.3.1.8p1): the common real type of
two arithmetic types. -/
def commonReal (a b : CType) : Option CType :=
  let rankF : FloatKind → Nat := fun | .float => 0 | .double => 1 | .longDouble => 2
  match a, b with
  | .float x, .float y => some (.float (if rankF x ≥ rankF y then x else y))
  | .float x, b => if isIntegerTy p b then some (.float x) else none
  | a, .float y => if isIntegerTy p a then some (.float y) else none
  | a, b =>
    match intKindOf p a, intKindOf p b with
    | some x, some y => some (.int (commonInt t (promoteKind t x) (promoteKind t y)))
    | _, _ => none

/-- The corresponding real type of a complex type (6.2.5p11); any other
type is its own. The usual arithmetic conversions compute the common real
type of the operands' corresponding real types (6.3.1.8p1). -/
def corrReal : CType → CType
  | .complex k => .float k
  | ty => ty

/-- The default argument promotions (6.5.2.2p6): `float` becomes `double`,
an integer type its integer promotion; other types are unchanged. -/
def defaultPromote (ty : CType) : CType :=
  match ty with
  | .float .float => .float .double
  | _ =>
    match intKindOf p ty with
    | some k => .int (promoteKind t k).carrier
    | none => ty

/-- The promoted type of a K&R parameter of type `ty` (6.9.1p10): its
default argument promotion, and for an atomic type the atomic version of
its base's promotion, with the size and the alignment the target gives it,
as GCC promotes it (`_Atomic short` to `_Atomic int`); an atomic type whose
base the promotions leave unchanged, or change only from an enumerated type
to its compatible integer type, stays as it is (`_Atomic enum E`, as in GCC,
for which `_Atomic enum E` and `_Atomic unsigned int` are different). -/
def knrPromote (ty : CType) : CType :=
  match ty with
  | .atomic b _ _ =>
    let b' := defaultPromote t p b
    if b' == b || (intKindOf p b).any (fun k => b' == .int k) then ty else
    match sizeOfTy t p b', alignOfTy t p b' with
    | some sz, some al => .atomic b' sz (t.atomicAlign sz al)
    | _, _ => ty
  | _ => defaultPromote t p ty

/-- A type that the default argument promotions leave unchanged: the type of
a variadic (or unprototyped) argument after promotion. -/
def isDefaultPromoted (ty : CType) : Bool := decide ((defaultPromote t p ty).erase = ty.erase)

/-- The element size of pointer arithmetic on a pointer type: the size of
the complete pointee type (6.5.6p2), or 1 for `void` and function pointees
(the GNU extension). -/
def ptrElemSize : CType → Option Nat
  | .pointer q =>
    match q.ty with
    | .void | .function _ => some 1
    | ty => sizeOfTy t p ty
  | _ => none

/-- A member that designates an object: not a zero-width bit-field, which
only affects the layout (6.7.2.1p12). -/
def _root_.LeanCFrontend.Ast.Member.designates (m : Member) : Bool :=
  match m.bitField with
  | some bf => decide (bf.width > 0)
  | none => true

/-- The member `i` of composite `c`, with its composite. -/
def memberOf (c : CompositeId) (i : Nat) : Option (Composite × Member) :=
  match p.composites[c]? with
  | some C => (C.members[i]?).map (C, ·)
  | none => none

end

/-- The type `ty` qualified by `q`. Qualifying an array type qualifies its
element type (6.7.3p9). -/
def qualifyT : QualType → Quals → QualType
  | .mk (.array e n) q w, qs => .mk (.array (qualifyT e qs) n) q w
  | .mk ty q w, qs => .mk ty (q.union qs) w

/-- An object type with a `const`-qualified part: the type itself, an array
element, or (recursively) a member of a structure or union (6.3.2.1p1). -/
inductive ConstWithin (p : Program) : QualType → Prop
  | const : q.quals.const = true → ConstWithin p q
  | elem : q.ty = .array e n → ConstWithin p e → ConstWithin p q
  | member : q.ty = .composite c → p.composites[c]? = some C → m ∈ C.members.toList →
      ConstWithin p m.type → ConstWithin p q
  | atomic : q.ty = .atomic b sz al → ConstWithin p (.mk b {} none) → ConstWithin p q

/-- Variably modified types (6.7.6p3): a variable length array type, or
derived from one through arrays, pointers, function return types and
atomic types. -/
def isVMTy : CType → Bool
  | .array (.mk e _ _) n => n.nonConst || isVMTy e
  | .pointer (.mk e _ _) => isVMTy e
  | .function (.mk (.mk r _ _) _ _ _) => isVMTy r
  | .atomic b _ _ => isVMTy b
  | _ => false

/-- The hidden bounds a type reads: those of its variable length arrays,
through arrays, pointers, function return types and atomic types. -/
def typeBounds : CType → List String
  | .array (.mk e _ _) (.variable b) => b :: typeBounds e
  | .array (.mk e _ _) _ => typeBounds e
  | .pointer (.mk e _ _) => typeBounds e
  | .function (.mk (.mk r _ _) _ _ _) => typeBounds r
  | .atomic b _ _ => typeBounds b
  | _ => []

/-- The base of an atomic type, and any other type itself. -/
def atomicBase : CType → CType
  | .atomic b _ _ => b
  | ty => ty

/-- A parameter type that is compatible with its default argument promotion
(6.7.6.3p15): not `float`, and an integer or enumerated type only if the
integer promotions leave its kind unchanged; an atomic type when its base
is (its promotion is the atomic version of its base's, `knrPromote`). -/
def SelfPromoting (t : Target) (p : Program) (ty : CType) : Prop :=
  atomicBase ty ≠ .float .float ∧
  match intKindOf p (atomicBase ty) with
  | some k => promoteKind t k = k
  | none => True

instance : Decidable (SelfPromoting t p ty) := by
  unfold SelfPromoting; repeat' (first | infer_instance | split)

mutual
/-- Compatible types (6.2.7p1): the same type; an enumerated type and its
compatible integer type (6.7.2.2p4); pointers to compatible, identically
qualified types (6.7.6.1p2); arrays of compatible, identically qualified
element types whose lengths agree when both are integer constants
(6.7.6.2p6: when one is not, the program is undefined if they differ when
evaluated); function
types with compatible, identically qualified return types whose parameters
agree as 6.7.6.3p15 requires: with both prototyped, the same number of
parameters, each pair compatible (unqualified), and the same variadicness;
with one prototyped, that one not variadic and each of its parameter types
compatible with its default promotion (`SelfPromoting`); with neither,
nothing more; atomic versions of compatible types; and, in a linked
program, the entries of a structure or union that separate translation
units declare with the same tag, one only incomplete, or of definitions of
separate units compatible though not the same type (`linkedTag`, decision
95a). "Identically
qualified" compares the C qualifiers alone (`Quals.cvr`): the alignment of
an aligned typedef (`Quals.align`) does not affect compatibility, as in
GCC. -/
inductive Compatible (t : Target) (p : Program) : CType → CType → Prop
  | same : a.erase = b.erase → Compatible t p a b
  | enumInt : intKindOf p (.enum e) = some k → Compatible t p (.enum e) (.int k)
  | intEnum : intKindOf p (.enum e) = some k → Compatible t p (.int k) (.enum e)
  | pointer : a.quals.cvr = b.quals.cvr → Compatible t p a.ty b.ty → Compatible t p (.pointer a) (.pointer b)
  | array : a.quals.cvr = b.quals.cvr → Compatible t p a.ty b.ty →
      (n = m ∨ n = .incomplete ∨ m = .incomplete ∨ n.nonConst ∨ m.nonConst) →
      Compatible t p (.array a n) (.array b m)
  | funProto : r.quals.cvr = r'.quals.cvr → Compatible t p r.ty r'.ty → ParamsCompatible t p ps qs →
      Compatible t p (.function (.mk r ps v true)) (.function (.mk r' qs v true))
  | funOld : r.quals.cvr = r'.quals.cvr → Compatible t p r.ty r'.ty →
      Compatible t p (.function (.mk r ps v false)) (.function (.mk r' qs v' false))
  | funProtoOld : r.quals.cvr = r'.quals.cvr → Compatible t p r.ty r'.ty →
      (∀ q ∈ ps, SelfPromoting t p q.ty) →
      Compatible t p (.function (.mk r ps false true)) (.function (.mk r' qs v' false))
  | funOldProto : r.quals.cvr = r'.quals.cvr → Compatible t p r.ty r'.ty →
      (∀ q ∈ qs, SelfPromoting t p q.ty) →
      Compatible t p (.function (.mk r ps v false)) (.function (.mk r' qs false true))
  /-- Atomic versions of compatible types (6.2.7p1, 6.7.3p10), of the same
  size: their alignments may differ, as those of the atomic versions of a
  structure or union GCC lays out before and after its completion do,
  which GCC treats as compatible (docs/AST.md, *Atomic types*). -/
  | atomic : Compatible t p a b → Compatible t p (.atomic a sz al) (.atomic b sz al')
  /-- In a linked program, an entry standing for the forward declarations
  of units linked with several completions of its tag, and one of those
  completions (`Composite.linkedForward`); or two complete entries of
  definitions of separate units, of one kind and tag, compatible though not
  the same type (`Composite.linkedCompatible`, decision 95a: an array of
  unknown and one of constant length, a function type with and one without
  a prototype, an enumerated type and its compatible integer type, a
  union's members in another order, or a composite reached through such
  members or through a tag one unit leaves incomplete) (6.2.7p1, across
  translation units, which is not transitive; `Program.linkedTagCompat`). -/
  | linkedTag : p.linkedTagCompat i j = true → Compatible t p (.composite i) (.composite j)
  /-- Their atomic versions, whatever their sizes: the atomic version of
  the incomplete entry has size 0 (docs/AST.md, *Atomic types*). -/
  | atomicLinkedTag : p.linkedTagCompat i j = true →
      Compatible t p (.atomic (.composite i) sz al) (.atomic (.composite j) sz' al')

/-- Parameter lists of equal length whose types are pairwise compatible,
qualifiers aside (6.7.6.3p15). -/
inductive ParamsCompatible (t : Target) (p : Program) : List QualType → List QualType → Prop
  | nil : ParamsCompatible t p [] []
  | cons : Compatible t p a.ty b.ty → ParamsCompatible t p as bs →
      ParamsCompatible t p (a :: as) (b :: bs)
end

/-- Two pointer types to compatible types, qualifiers of the pointees
aside (6.5.6p3). -/
def PointeesCompatible (t : Target) (p : Program) : CType → CType → Prop
  | .pointer a, .pointer b => Compatible t p a.ty b.ty
  | _, _ => False

/-! ## Environments -/

/-- The variably modified declarations in scope at a point of a function
body (`docs/AST.md`, *Variably modified types*): innermost first, each
marked when it is a variable length array object (whose storage a jump out
of its scope frees). A `vlaBound` or `vlaAlloc` statement of a block's or
statement expression's body begins the scope of its declaration, which
lasts to the end of that body. -/
abbrev Live := List (String × Bool)

/-- The scope after statement `s` of a body. -/
def Live.after (live : Live) : Stmt → Live
  | .vlaBound b _ => (b, false) :: live
  | .vlaAlloc x _ _ => (x, true) :: live
  | .vmDecl x => (x, false) :: live
  | .vmStatic x _ => (x, false) :: live
  | _ => live

/-- The variable length array objects among declarations. -/
def vlaNames (l : Live) : List String := l.filterMap fun d => if d.2 then some d.1 else none

/-- What an expression or statement is judged in. -/
structure Env where
  target : Target
  prog : Program
  /-- The automatic objects of the current function: parameters, then the
  other locals. Empty outside functions. -/
  vars : List LocalVar := []
  /-- The names of the automatic objects in scope: the parameters and the
  `locals` of the enclosing blocks and statement expressions. -/
  scope : List String := []
  /-- The current function's return type. -/
  ret : QualType := .ofType .void
  /-- Whether the current function is variadic. -/
  variadic : Bool := false
  /-- Whether the current function is an inline definition only
  (`DefStatus.inlineOnly`), where `__builtin_va_arg_pack` may be used. -/
  inlineOnly : Bool := false
  /-- The labels a `goto` may target, each with the variably modified
  declarations in scope at it. -/
  labels : List (String × Live) := []
  /-- The variably modified declarations in scope. -/
  vmLive : Live := []
  /-- `vmLive` at the start of the innermost block or statement expression
  body. -/
  blockLive : Live := []
  /-- The `locals` of the innermost block or statement expression: the
  objects an `init` statement may declare (not parameters). -/
  blockLocals : List String := []
  /-- `vmLive` at the innermost enclosing loop or `switch`, and loop. -/
  breakLive : Live := []
  continueLive : Live := []
  /-- The variable length arrays the jump being judged frees (inside its
  `vlaExit`). -/
  frees : List String := []
  /-- Inside a loop or `switch` (6.8.6.3p1). -/
  canBreak : Bool := false
  /-- Inside a loop (6.8.6.2p1). -/
  canContinue : Bool := false
  /-- The promoted type of the controlling expression of the innermost
  enclosing `switch`, if any (6.8.4.2p3, p5). -/
  switchKind : Option IntKind := none
  /-- The symbol of the current function; none outside functions. -/
  fnSymbol : Option String := none
  /-- The labels of the current function's body outside its statement
  expressions, each with the variably modified declarations in scope at it:
  those whose address `&&label` takes (`ExprNode.labelAddr`) and a computed
  goto may go to. Statement expressions do not change it. -/
  fnLabels : List (String × Live) := []
  /-- Whether the expressions judged are the scalars of a static
  initialiser (`Env.global`), the only place a conversion records the
  source's conversions it replaces (`ReplacedOK`). -/
  staticInit : Bool := false

/-- The environment of a static initialiser: no automatic objects. -/
def Env.global (t : Target) (p : Program) : Env := { target := t, prog := p, staticInit := true }

/-! ## Labels and `case` labels -/

mutual
/-- The labels of a statement, with the variably modified declarations in
scope at each (starting from `live`), onto `acc`. Labels inside statement
expressions belong to those statement expressions (GCC does not allow
jumping into one). -/
def labelsAcc (live : Live) (acc : List (String × Live)) : Stmt → List (String × Live)
  | .label n s => labelsAcc live ((n, live) :: acc) s
  | .block _ ⟨body⟩ => labelsList live acc body
  | .ite _ a b => labelsAcc live (labelsAcc live acc a) b
  | .while _ s | .doWhile s _ | .for _ _ s _ | .switch _ s | .case _ _ s | .default s =>
    labelsAcc live acc s
  | _ => acc
def labelsList (live : Live) (acc : List (String × Live)) : List Stmt → List (String × Live)
  | [] => acc
  | s :: ss => labelsList (live.after s) (labelsAcc live acc s) ss
end

/-- The labels of a statement list, with their scopes. -/
def labelsOf (live : Live) (ss : List Stmt) : List (String × Live) :=
  labelsList live [] ss

mutual
/-- The binders of an expression, onto `acc`: the locals of its blocks and
statement expressions (first component) and its labels (second), across the
whole expression, whatever the scope. -/
def bindersE (acc : List String × List String) : Expr → List String × List String
  | .mk n _ _ _ => bindersN acc n
def bindersN (acc : List String × List String) : ExprNode → List String × List String
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    bindersE acc e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    bindersE (bindersE acc a) b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    bindersE (bindersE (bindersE acc a) b) c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    bindersE (bindersE acc a) b
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .call f ⟨args⟩ _ _ => bindersEs (bindersE acc f) args
  | .builtin _ ⟨args⟩ _ _ => bindersEs acc args
  | .compoundLit _ ⟨steps⟩ => bindersIs acc steps
  | .stmtExpr ls ⟨body⟩ v => bindersO (bindersSs (ls.toList ++ acc.1, acc.2) body) v
def bindersO (acc : List String × List String) : Option Expr → List String × List String
  | none => acc
  | some e => bindersE acc e
def bindersEs (acc : List String × List String) : List Expr → List String × List String
  | [] => acc
  | e :: es => bindersEs (bindersE acc e) es
def bindersIs (acc : List String × List String) : List InitStep → List String × List String
  | [] => acc
  | .store _ v :: ss => bindersIs (bindersE acc v) ss
  | _ :: ss => bindersIs acc ss
def bindersS (acc : List String × List String) : Stmt → List String × List String
  | .expr e => bindersE acc e
  | .init _ ⟨steps⟩ => bindersIs acc steps
  | .block ls ⟨body⟩ => bindersSs (ls.toList ++ acc.1, acc.2) body
  | .ite c a b => bindersS (bindersS (bindersE acc c) a) b
  | .while c s | .switch c s => bindersS (bindersE acc c) s
  | .doWhile s c => bindersE (bindersS acc s) c
  | .for c st s _ => bindersS (bindersO (bindersO acc c) st) s
  | .case _ _ s | .default s => bindersS acc s
  | .label n s => bindersS (acc.1, n :: acc.2) s
  | .ret e => bindersO acc e
  | .computedGoto e => bindersE acc e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => acc
  | .vlaBound _ e => bindersE acc e
  | .vlaAlloc n e _ => bindersE (n :: acc.1, acc.2) e
  | .vlaExit _ j => bindersS acc j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => bindersEs (bindersEs acc outs) ins
def bindersSs (acc : List String × List String) : List Stmt → List String × List String
  | [] => acc
  | s :: ss => bindersSs (bindersS acc s) ss
end

/-- The locals bound by the blocks and statement expressions of a function
body, and its labels, wherever they are. -/
def bodyBinders (body : Stmt) : List String × List String := bindersS ([], []) body

mutual
/-- The symbols the `vmStatic` statements of an expression declare, onto
`acc`, wherever they are (statement expressions included). -/
def vmStaticsE (acc : List String) : Expr → List String
  | .mk n _ _ _ => vmStaticsN acc n
def vmStaticsN (acc : List String) : ExprNode → List String
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    vmStaticsE acc e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    vmStaticsE (vmStaticsE acc a) b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    vmStaticsE (vmStaticsE (vmStaticsE acc a) b) c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    vmStaticsE (vmStaticsE acc a) b
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .call f ⟨args⟩ _ _ => vmStaticsEs (vmStaticsE acc f) args
  | .builtin _ ⟨args⟩ _ _ => vmStaticsEs acc args
  | .compoundLit _ ⟨steps⟩ => vmStaticsIs acc steps
  | .stmtExpr _ ⟨body⟩ v => vmStaticsO (vmStaticsSs acc body) v
def vmStaticsO (acc : List String) : Option Expr → List String
  | none => acc
  | some e => vmStaticsE acc e
def vmStaticsEs (acc : List String) : List Expr → List String
  | [] => acc
  | e :: es => vmStaticsEs (vmStaticsE acc e) es
def vmStaticsIs (acc : List String) : List InitStep → List String
  | [] => acc
  | .store _ v :: ss => vmStaticsIs (vmStaticsE acc v) ss
  | _ :: ss => vmStaticsIs acc ss
def vmStaticsS (acc : List String) : Stmt → List String
  | .expr e => vmStaticsE acc e
  | .init _ ⟨steps⟩ => vmStaticsIs acc steps
  | .block _ ⟨body⟩ => vmStaticsSs acc body
  | .ite c a b => vmStaticsS (vmStaticsS (vmStaticsE acc c) a) b
  | .while c s | .switch c s => vmStaticsS (vmStaticsE acc c) s
  | .doWhile s c => vmStaticsE (vmStaticsS acc s) c
  | .for c st s _ => vmStaticsS (vmStaticsO (vmStaticsO acc c) st) s
  | .case _ _ s | .default s | .label _ s => vmStaticsS acc s
  | .ret e => vmStaticsO acc e
  | .computedGoto e => vmStaticsE acc e
  | .vmStatic x _ => x :: acc
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .pragma _ => acc
  | .vlaBound _ e | .vlaAlloc _ e _ => vmStaticsE acc e
  | .vlaExit _ j => vmStaticsS acc j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => vmStaticsEs (vmStaticsEs acc outs) ins
def vmStaticsSs (acc : List String) : List Stmt → List String
  | [] => acc
  | s :: ss => vmStaticsSs (vmStaticsS acc s) ss
end

/-- The symbols the `vmStatic` statements of the program's function bodies
declare, one per statement: the bodies of `Program.functions` and those of
the inline definitions among `Program.sharedFunctions`. -/
def programVMStatics (p : Program) : List String :=
  (p.functions ++ p.sharedFunctions).foldl (fun acc f => match f.body with
    | some b => vmStaticsS acc b.body
    | none => acc) []

/-! ## The first clauses of `for` statements -/

/-- The objects a `for` declaration may declare (`ForInit.decl`): those its
block binds (`locals`), and the variable length arrays the declaration
allocates (`pre`, the statements before the loop). -/
def forDeclObjectOK (locals : List String) (pre : List Stmt) (x : String) : Bool :=
  locals.contains x || pre.any fun
    | .vlaAlloc n _ _ => n == x
    | _ => false

/-- A statement of a `for` declaration that declares `objs`: the
initialisation, allocation or variably modified declaration of one of
them, a bound of a variably modified type, or a pragma among the members of
a structure it defines. -/
def forDeclStmtOK (objs : List String) : Stmt → Bool
  | .init x _ | .vlaAlloc x _ _ | .vmDecl x => objs.contains x
  | .vlaBound _ _ | .pragma _ => true
  | _ => false

/-- The first clause of the `for` statement that ends a block body (`pre`,
the statements before it; `locals`, the block's): for an expression, the
one statement `expr e`; for a declaration, at least one object, distinct
and accepted by `forDeclObjectOK`, and statements that `forDeclStmtOK`
accepts. -/
def forClauseOK (locals : List String) (pre : List Stmt) : ForInit → Bool
  | .none => true
  | .expr => match pre with
    | [.expr _] => true
    | _ => false
  | .decl objs => !objs.isEmpty && objs.toList.Nodup && objs.toList.all (forDeclObjectOK locals pre) &&
      pre.all (forDeclStmtOK objs.toList)

/-- Whether a statement is a `for` with a first clause. -/
def isForWithInit : Stmt → Bool
  | .for _ _ _ i => i != .none
  | _ => false

/-- The body of a block: a `for` with a first clause (`Stmt.for`) may only
be its last statement, or the last before a final `vlaFree`, as
`forClauseOK` says. -/
def forClausePlaced (locals : List String) (body : List Stmt) : Bool :=
  let body' := match body.getLast? with
    | some (.vlaFree _) => body.dropLast
    | _ => body
  match body'.getLast? with
  | some (.for _ _ _ i) =>
    !body'.dropLast.any isForWithInit && forClauseOK locals body'.dropLast i
  | _ => !body'.any isForWithInit

mutual
/-- Every `for` with a first clause is placed as `forClausePlaced` says:
it ends the body of a block (not a statement expression's, and not as a
sub-statement), wherever the block is, statement expressions included. -/
def forInitsE : Expr → Bool
  | .mk n _ _ _ => forInitsN n
def forInitsN : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => true
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    forInitsE e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    forInitsE a && forInitsE b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    forInitsE a && forInitsE b && forInitsE c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    forInitsE a && forInitsE b
  | .atomicFence _ | .atomicSignalFence _ => true
  | .call f ⟨args⟩ _ _ => forInitsE f && forInitsEs args
  | .builtin _ ⟨args⟩ _ _ => forInitsEs args
  | .compoundLit _ ⟨steps⟩ => forInitsIs steps
  | .stmtExpr _ ⟨body⟩ v => forInitsSs body && forInitsO v
def forInitsO : Option Expr → Bool
  | none => true
  | some e => forInitsE e
def forInitsEs : List Expr → Bool
  | [] => true
  | e :: es => forInitsE e && forInitsEs es
def forInitsIs : List InitStep → Bool
  | [] => true
  | .store _ v :: ss => forInitsE v && forInitsIs ss
  | _ :: ss => forInitsIs ss
def forInitsS : Stmt → Bool
  | .expr e => forInitsE e
  | .init _ ⟨steps⟩ => forInitsIs steps
  | .block ls ⟨body⟩ => forClausePlaced ls.toList body && forInitsBody body
  | .ite c a b => forInitsE c && forInitsS a && forInitsS b
  | .while c s | .switch c s | .doWhile s c => forInitsE c && forInitsS s
  | .for c st s i => i == .none && forInitsO c && forInitsO st && forInitsS s
  | .case _ _ s | .default s | .label _ s => forInitsS s
  | .ret e => forInitsO e
  | .computedGoto e => forInitsE e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => true
  | .vlaBound _ e | .vlaAlloc _ e _ => forInitsE e
  | .vlaExit _ j => forInitsS j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => forInitsEs outs && forInitsEs ins
/-- The statements of a statement expression's body (none a `for` with a
first clause). -/
def forInitsSs : List Stmt → Bool
  | [] => true
  | s :: ss => forInitsS s && forInitsSs ss
/-- The statements of a block's body, whose `for` statements with a first
clause `forClausePlaced` checks. -/
def forInitsBody : List Stmt → Bool
  | [] => true
  | .for c st s _ :: ss => forInitsO c && forInitsO st && forInitsS s && forInitsBody ss
  | s :: ss => forInitsS s && forInitsBody ss
end

mutual
/-- The buffer forms of the atomic nodes (`buffer`, GCC's generic builtins,
which copy bytes) are where their results are bytes for a buffer: a load
or exchange is the right operand of an assignment to the result buffer,
whose value is discarded, `(void)(*r = node)`; a store has type `void`.
Their results are used nowhere else. -/
def bufferFormsE : Expr → Bool
  | .mk (.conv .toVoid (.mk (.assign rd (.mk (.atomicLoad x _ true) _ _ _)) _ _ _) _ _ _) _ _ _ =>
    bufferFormsE rd && bufferFormsE x
  | .mk (.conv .toVoid (.mk (.assign rd (.mk (.atomicExchange x v _ true) _ _ _)) _ _ _) _ _ _) _ _ _ =>
    bufferFormsE rd && bufferFormsE x && bufferFormsE v
  | .mk (.atomicStore x v _ true) T _ _ => (T.ty matches .void) && bufferFormsE x && bufferFormsE v
  | .mk n _ _ _ => bufferFormsN n
def bufferFormsN : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => true
  | .atomicLoad e _ b => !b && bufferFormsE e
  | .atomicExchange a v _ b => !b && bufferFormsE a && bufferFormsE v
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e =>
    bufferFormsE e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicRMW _ a b _ _ =>
    bufferFormsE a && bufferFormsE b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    bufferFormsE a && bufferFormsE b && bufferFormsE c
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    bufferFormsE a && bufferFormsE b
  | .atomicFence _ | .atomicSignalFence _ => true
  | .call f ⟨args⟩ _ _ => bufferFormsE f && bufferFormsEs args
  | .builtin _ ⟨args⟩ _ _ => bufferFormsEs args
  | .compoundLit _ ⟨steps⟩ => bufferFormsIs steps
  | .stmtExpr _ ⟨body⟩ v => bufferFormsSs body && bufferFormsO v
def bufferFormsO : Option Expr → Bool
  | none => true
  | some e => bufferFormsE e
def bufferFormsEs : List Expr → Bool
  | [] => true
  | e :: es => bufferFormsE e && bufferFormsEs es
def bufferFormsIs : List InitStep → Bool
  | [] => true
  | .store _ v :: ss => bufferFormsE v && bufferFormsIs ss
  | _ :: ss => bufferFormsIs ss
def bufferFormsS : Stmt → Bool
  | .expr e => bufferFormsE e
  | .init _ ⟨steps⟩ => bufferFormsIs steps
  | .block _ ⟨body⟩ => bufferFormsSs body
  | .ite c a b => bufferFormsE c && bufferFormsS a && bufferFormsS b
  | .while c s | .switch c s | .doWhile s c => bufferFormsE c && bufferFormsS s
  | .for c st s _ => bufferFormsO c && bufferFormsO st && bufferFormsS s
  | .case _ _ s | .default s | .label _ s => bufferFormsS s
  | .ret e => bufferFormsO e
  | .computedGoto e => bufferFormsE e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => true
  | .vlaBound _ e | .vlaAlloc _ e _ => bufferFormsE e
  | .vlaExit _ j => bufferFormsS j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => bufferFormsEs outs && bufferFormsEs ins
def bufferFormsSs : List Stmt → Bool
  | [] => true
  | s :: ss => bufferFormsS s && bufferFormsSs ss
end

/-- A `case` range or `default` label. -/
inductive CaseLabel where
  | range (lo hi : Int)
  | dflt
  deriving DecidableEq, Repr

mutual
/-- The `case` and `default` labels belonging to a `switch` whose body is the
statement: those not inside a nested `switch` (6.8.4.2p3) or a statement
expression; each with the variably modified declarations in scope at it. -/
def casesAcc (live : Live) (acc : List (CaseLabel × Live)) : Stmt → List (CaseLabel × Live)
  | .case lo hi s => casesAcc live ((.range lo hi, live) :: acc) s
  | .default s => casesAcc live ((.dflt, live) :: acc) s
  | .block _ ⟨body⟩ => casesList live acc body
  | .ite _ a b => casesAcc live (casesAcc live acc a) b
  | .while _ s | .doWhile s _ | .for _ _ s _ | .label _ s => casesAcc live acc s
  | _ => acc
def casesList (live : Live) (acc : List (CaseLabel × Live)) : List Stmt → List (CaseLabel × Live)
  | [] => acc
  | s :: ss => casesList (live.after s) (casesAcc live acc s) ss
end

def CaseLabel.range? : CaseLabel → Option (Int × Int)
  | .range lo hi => some (lo, hi)
  | .dflt => none

/-- The variably modified jump rule (6.8.6.1p1, 6.8.4.2p2, 6.8.6p4): a jump
to a point whose variably modified declarations in scope are `target` does
not enter the scope of one, i.e. `target` is what is in scope at the jump
less the innermost declarations `pre` it leaves; and `fs` are the variable
length arrays among those, which the jump frees (6.2.4p7). -/
def LeavesOK (Γ : Env) (target : Live) (fs : List String) : Prop :=
  ∃ pre, Γ.vmLive = pre ++ target ∧ fs = vlaNames pre

/-- The labels of one `switch` (6.8.4.2p3): no two `case` ranges share a
value, there is at most one `default`, and no label is a jump into the scope
of a variably modified declaration (6.8.4.2p2): each has the switch's
declarations in scope. -/
structure CasesOK (Γ : Env) (cs : List (CaseLabel × Live)) : Prop where
  distinct : (cs.filterMap (·.1.range?)).Pairwise fun a b => a.2 < b.1 ∨ b.2 < a.1
  oneDefault : (cs.filter (·.1 = .dflt)).length ≤ 1
  vm : ∀ c ∈ cs, c.2 = Γ.vmLive

/-! ## Environment updates -/

namespace Env
/-- Entering a block whose lifetime bounds `locals` (6.2.4p6, 6.2.1p4). -/
def enterBlock (Γ : Env) (locals : Array String) : Env :=
  { Γ with scope := locals.toList ++ Γ.scope, blockLive := Γ.vmLive, blockLocals := locals.toList }
/-- Entering a loop body. -/
def enterLoop (Γ : Env) : Env :=
  { Γ with canBreak := true, canContinue := true, breakLive := Γ.vmLive, continueLive := Γ.vmLive }
/-- Entering a `switch` body with promoted controlling type `k`. -/
def enterSwitch (Γ : Env) (k : IntKind) : Env :=
  { Γ with canBreak := true, switchKind := some k, breakLive := Γ.vmLive }
/-- Entering a GNU statement expression: its locals come into scope, its
labels become visible, and `case` labels of an enclosing `switch` may not
appear in it. -/
def enterStmtExpr (Γ : Env) (locals : Array String) (body : Array Stmt) : Env :=
  { Γ with scope := locals.toList ++ Γ.scope, labels := labelsOf Γ.vmLive body.toList ++ Γ.labels,
           switchKind := none, blockLive := Γ.vmLive, frees := [], blockLocals := locals.toList }
/-- The environment after statement `s` of a body. -/
def after (Γ : Env) (s : Stmt) : Env := { Γ with vmLive := Γ.vmLive.after s }
end Env

/-- The `locals` of a block or statement expression: distinct automatic
objects of the function, none of them already in scope (so each object is
bound once on any path, and no parameter is rebound), of complete types (a
variable length array is allocated by `vlaAlloc` instead). -/
def BlockLocalsOK (Γ : Env) (locals : Array String) : Prop :=
  locals.toList.Nodup ∧ ∀ x ∈ locals.toList, x ∉ Γ.scope ∧
    ∃ v ∈ Γ.vars, v.name = x ∧ isCompleteObj Γ.target Γ.prog v.type.ty = true

/-! ## Integer constant expressions (6.6p6) and null pointer constants (6.3.2.3p3) -/

section
variable (t : Target)

/-- Conversion of an integer value to an integer kind (6.3.1.2, 6.3.1.3):
to `_Bool`, 0 or 1; otherwise modulo 2^width (for signed kinds this is the
implementation-defined result GCC documents). -/
def convertInt (k : IntKind) (v : Int) : Int :=
  if k = .bool then (if v = 0 then 0 else 1)
  else
    let r := v % (2 ^ t.intWidth k : Int)
    if r > maxVal t k then r - (2 ^ t.intWidth k : Int) else r

/-- `v` as a `w`-bit two's-complement bit pattern. -/
def toBits (w : Nat) (v : Int) : Nat := (v % (2 ^ w : Int)).toNat

/-- A `w`-bit pattern read as a signed value. -/
def ofBitsSigned (w : Nat) (n : Nat) : Int :=
  if n ≥ 2 ^ (w - 1) then (n : Int) - (2 ^ w : Int) else n

/-- Integer arithmetic at a width (6.5.5–6.5.7, 6.5.10–6.5.12); `none` where
the behaviour is undefined (signed overflow, division by zero, shifts out of
range, left shift of a negative value). -/
def evalArith (k : ArithKind) (op : ArithOp) (a b : Int) : Option Int :=
  match k with
  | .signed w =>
    let fit (r : Int) : Option Int :=
      if -(2 ^ (w - 1) : Int) ≤ r ∧ r < (2 ^ (w - 1) : Int) then some r else none
    match op with
    | .add => fit (a + b)
    | .sub => fit (a - b)
    | .mul => fit (a * b)
    | .div => if b = 0 then none else fit (a.tdiv b)
    | .rem => if b = 0 then none else (fit (a.tdiv b)).map fun _ => a.tmod b
    | .shl => if 0 ≤ b ∧ b < w ∧ 0 ≤ a then fit (a * 2 ^ b.toNat) else none
    | .shr => if 0 ≤ b ∧ b < w then some (a / 2 ^ b.toNat) else none
    | .bitAnd => some (ofBitsSigned w (toBits w a &&& toBits w b))
    | .bitXor => some (ofBitsSigned w (toBits w a ^^^ toBits w b))
    | .bitOr => some (ofBitsSigned w (toBits w a ||| toBits w b))
  | .unsigned w =>
    let m : Int := 2 ^ w
    match op with
    | .add => some ((a + b) % m)
    | .sub => some ((a - b) % m)
    | .mul => some ((a * b) % m)
    | .div => if b = 0 then none else some (a / b)
    | .rem => if b = 0 then none else some (a % b)
    | .shl => if 0 ≤ b ∧ b < w then some ((a * 2 ^ b.toNat) % m) else none
    | .shr => if 0 ≤ b ∧ b < w then some (a / 2 ^ b.toNat) else none
    | .bitAnd => some (toBits w a &&& toBits w b : Nat)
    | .bitXor => some (toBits w a ^^^ toBits w b : Nat)
    | .bitOr => some (toBits w a ||| toBits w b : Nat)
  | _ => none

/-- Unary `-` and `~` at a width (6.5.3.3). -/
def evalUnary (k : ArithKind) (op : UnaryArith) (v : Int) : Option Int :=
  match k, op with
  | .signed w, .neg =>
    if -(2 ^ (w - 1) : Int) ≤ -v ∧ -v < (2 ^ (w - 1) : Int) then some (-v) else none
  | .signed _, .bitNot => some (-v - 1)
  | .unsigned w, .neg => some ((-v) % (2 ^ w : Int))
  | .unsigned w, .bitNot => some ((2 ^ w : Int) - 1 - v)
  | _, _ => none

/-- The comparison of two integer values. -/
def evalCmp (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b) | .gt => decide (a > b) | .le => decide (a ≤ b)
  | .ge => decide (a ≥ b) | .eq => decide (a = b) | .ne => decide (a ≠ b)

/-- A `float` or `double` constant converted to an integer kind: to
`_Bool`, 0 for a zero and 1 otherwise (6.3.1.2); otherwise the value
truncated toward zero, which must be representable (6.3.1.4p1; `none`
where the conversion is undefined). The truncation is
`lean-hardware-float`'s (`FloatBits.toInt?`, whose specification is
`IEEEFloat.Spec.toInt?`: `FloatBits.toInt?_eq_spec`). -/
def floatToInt (fk : FloatKind) (k : IntKind) (v : FloatBits) : Option Int :=
  if t.floatSupported fk = false then none
  else if k = .bool then some (if v.isZero then 0 else 1)
  else v.toInt? (minVal t k) (maxVal t k)

variable (p : Program)

/-- The conversion kinds an integer constant expression may contain. -/
def iceConvKind (k : ConvKind) : Bool :=
  k = .intPromotion || k = .usualArith || k = .assign || k = .cast || k = .toBool ||
    k = .defaultArgPromotion

/-- The form of an integer constant expression (6.6p6), whatever its
operands' values: the nodes `iceVal` evaluates, and the comma operator. It
is the form an operand that is not evaluated (of `&&`, `||` or `?:`) must
have: 6.6p3 lets it divide by zero or contain a comma operator, not read an
object. An evaluated comma has no value (`iceVal`). -/
def iceForm : Expr → Bool
  | .mk (.intConst _) T _ _ | .mk (.sizeofType ..) T _ _ | .mk (.alignofType ..) T _ _ =>
    isIntegerTy p T.ty
  | .mk (.conv k x fc _ _) T _ _ =>
    iceConvKind k && isIntegerTy p T.ty &&
      match x with
      | .mk (.floatConst _) X _ _ =>
        -- The immediate operand of a cast (6.6p6): `fromCast`.
        fc && (k = .cast || k = .toBool) &&
          (X.ty = .float .float || X.ty = .float .double || X.ty = .float .longDouble)
      | _ => isIntegerTy p x.ty.ty && iceForm x
  | .mk (.unary _ _ x) _ _ _ | .mk (.logNot x) _ _ _ => iceForm x
  | .mk (.arith _ _ a b _) _ _ _ | .mk (.logAnd a b) _ _ _ | .mk (.logOr a b) _ _ _ =>
    iceForm a && iceForm b
  | .mk (.cmp _ k a b _) _ _ _ =>
    (match k with | .signed _ | .unsigned _ => true | _ => false) && iceForm a && iceForm b
  | .mk (.cond c a b) _ _ _ => iceForm c && iceForm a && iceForm b
  | .mk (.comma a b) T _ _ => isIntegerTy p T.ty && iceForm a && iceForm b
  | .mk (.builtin b ⟨[x]⟩ _ _) T _ _ =>
    b.bitWidth?.isSome && isIntegerTy p T.ty && isIntegerTy p x.ty.ty && iceForm x
  | .mk (.builtin (.overflowP ..) ⟨[a, b, c]⟩ _ _) T _ _ =>
    isIntegerTy p T.ty && isIntegerTy p a.ty.ty && isIntegerTy p b.ty.ty && c.effectFree &&
      iceForm a && iceForm b
  | _ => false

/-- The value of an integer constant expression (6.6p6): integer constants
(the elaborator has already folded enumeration and character constants
into them), constant `sizeof` and `_Alignof` (`sizeofType`, `alignofType`,
with their values), conversions between integer types, a
floating constant as the immediate operand of a cast to an integer type
(a conversion with `fromCast`),
and the integer operators. `none` for anything else, or where evaluation is
undefined. Operands that are not evaluated (`&&`, `||`, `?:`) must have the
form of one (`iceForm`), but are not evaluated. -/
def iceVal : Expr → Option Int
  | .mk (.intConst v) T _ _ => if isIntegerTy p T.ty then some v else none
  | .mk (.sizeofType _ v _) T _ _ | .mk (.alignofType _ v _) T _ _ =>
    if isIntegerTy p T.ty then some (v : Int) else none
  | .mk (.conv k x fc _ _) T _ _ =>
    if k = .intPromotion ∨ k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .toBool ∨
        k = .defaultArgPromotion then
      match intKindOf p T.ty with
      | some kt =>
        match x with
        | .mk (.floatConst b) X _ _ =>
          -- The immediate operand of a cast (`fromCast`; a cast to `_Bool`
          -- is a `toBool` node).
          match k, fc, X.ty with
          | .cast, true, .float fk | .toBool, true, .float fk => floatToInt t fk kt b
          | _, _, _ => none
        | _ =>
          match iceVal x with
          | some v => if isIntegerTy p x.ty.ty then some (convertInt t kt v) else none
          | none => none
      | none => none
    else none
  | .mk (.unary op k x) _ _ _ => (iceVal x).bind (evalUnary k op)
  | .mk (.arith op k a b _) _ _ _ =>
    match iceVal a, iceVal b with
    | some va, some vb => evalArith k op va vb
    | _, _ => none
  | .mk (.cmp op k a b _) _ _ _ =>
    match k, iceVal a, iceVal b with
    | .signed _, some va, some vb | .unsigned _, some va, some vb =>
      some (if evalCmp op va vb then 1 else 0)
    | _, _, _ => none
  | .mk (.logNot x) _ _ _ => (iceVal x).map fun v => if v = 0 then 1 else 0
  | .mk (.logAnd a b) _ _ _ =>
    match iceVal a with
    | some 0 => if iceForm p b then some 0 else none
    | some _ => (iceVal b).map fun v => if v = 0 then 0 else 1
    | none => none
  | .mk (.logOr a b) _ _ _ =>
    match iceVal a with
    | some 0 => (iceVal b).map fun v => if v = 0 then 0 else 1
    | some _ => if iceForm p b then some 1 else none
    | none => none
  | .mk (.cond c a b) _ _ _ =>
    match iceVal c with
    | some 0 => if iceForm p a then iceVal b else none
    | some _ => if iceForm p b then iceVal a else none
    | none => none
  | .mk (.builtin b ⟨[x]⟩ _ _) T _ _ =>
    -- A bit builtin of a constant operand (GCC folds them; lean-c-frontend#104),
    -- where it is defined.
    match b.bitWidth?, intKindOf p T.ty, iceVal x with
    | some w, some k, some vx =>
      if isIntegerTy p x.ty.ty then
        match b.bitValue (toBits w vx) with
        | some r => if Representable t k r then some (r : Int) else none
        | none => none
      else none
    | _, _, _ => none
  | .mk (.builtin (.overflowP op sg w) ⟨[a, b, c]⟩ _ _) T _ _ =>
    -- An overflow predicate of constant operands, whatever its third
    -- operand is, as GCC folds it, when that has no side effect (it is not
    -- evaluated then).
    match intKindOf p T.ty, iceVal a, iceVal b with
    | some k, some va, some vb =>
      if isIntegerTy p a.ty.ty && isIntegerTy p b.ty.ty && c.effectFree then
        if Representable t k (Builtin.overflowPValue op sg w va vb) then
          some (Builtin.overflowPValue op sg w va vb)
        else none
      else none
    | _, _, _ => none
  | _ => none

/-- A null pointer constant (6.3.2.3p3, C23 6.3.2.4): an integer constant
expression with value 0, such an expression converted to `void *`, or a
value of type `nullptr_t`. A cast of a null pointer constant, even to its
own type (`(void *)(void *)0`, an identity `conv cast`), is not one, as in
GCC 14 (#494). -/
def isNullPtrConst (x : Expr) : Bool :=
  x.cat = .rvalue &&
  (x.ty.ty = .nullptr ||
   (isIntegerTy p x.ty.ty && iceVal t p x = some 0) ||
   match x with
   | .mk (.conv .nullToPointer y _ _ _) T _ _ =>
     T.ty.erase = .pointer (.mk .void {} none) && isIntegerTy p y.ty.ty && iceVal t p y = some 0
   | _ => false)

end

section
variable (t : Target) (p : Program)

/-- The value of a pointer constant: an integer (a null pointer is 0), or
a symbol's address plus an offset in bytes. -/
inductive PtrVal where
  | int (v : Int)
  | addr (sym : String) (off : Int)
  /-- The address of label `label` of the function whose symbol is `fn`
  (`ExprNode.labelAddr`), with no offset. -/
  | label (fn label : String)
  deriving DecidableEq, Repr

/-- The static initialiser of the object whose symbol is `sym`, when its
type is const-qualified (so that its value is that initialiser's). -/
def constInit (sym : String) : Option StaticInit :=
  match p.globals.find? (·.symbol = sym) with
  | some g => if g.type.quals.const then g.init.map (·.typed) else none
  | none => none

/-- The initialiser of a named constant (C23 6.6p7): a const object with
a static initialiser, or a member of one. -/
def namedInit : Expr → Option StaticInit
  -- (Through the entry's own name only: the elaborator does not fold a
  -- read through another name of the symbol.)
  | .mk (.var (.global s none)) _ _ _ => constInit p s
  | .mk (.member y _ i) _ _ _ =>
    match namedInit y with
    | some (.struct ms) => ms[i]?
    | some (.union j v) => if i = j then some v else none
    | some .zero => some .zero
    | _ => none
  | _ => none

/-- Whether an arithmetic constant expression (6.6p8) is nonzero, for the
condition of a conditional in a pointer constant: an integer constant
expression (`iceVal`), or a floating constant (nonzero unless it is a zero
of either sign) or complex constant (nonzero unless both parts are),
possibly negated. -/
def arithTruth : Expr → Option Bool
  | .mk (.floatConst b) C _ _ =>
    match C.ty with
    | .float fk => if t.floatSupported fk = false then none else some !b.isZero
    | _ => none
  | .mk (.complexConst re im) C _ _ =>
    match C.ty with
    | .complex fk =>
      if fk = .longDouble then none else some (!re.isZero || !im.isZero)
    | _ => none
  | .mk (.unary .neg .float x) _ _ _ | .mk (.unary .neg .double x) _ _ _
  | .mk (.unary .neg .longDouble x) _ _ _
  | .mk (.unary .neg .complexFloat x) _ _ _ | .mk (.unary .neg .complexDouble x) _ _ _ =>
    arithTruth x
  | c => (iceVal t p c).map (· ≠ 0)

/-- The bound on the steps of `lvalAddr` and `ptrVal`: an expression whose
value takes more steps is not accepted. -/
def addrFuel : Nat := 2 ^ 20

/-- Whether the address of the symbol `sym` may be null: it is a weak
symbol (`SymbolAttrs.weak`) that the program does not define (nor alias),
which may resolve to nothing when linked, as GCC assumes. -/
def weakUndefined (sym : String) : Bool :=
  p.globals.any (fun g => g.symbol == sym && g.attrs.weak && g.status == .declaration && g.attrs.aliasOf.isNone) ||
  p.functions.any fun f => f.symbol == sym && f.attrs.weak && f.attrs.aliasOf.isNone &&
    (f.definition == .none || f.definition == .inlineOnly)

mutual
/-- The address an lvalue of an address constant designates (6.6p9):
`symbol + offset`. A part of a complex lvalue (`__real__`, `__imag__`) is
at offset 0 or the size of the real type. -/
def lvalAddr (ld : Bool) : Nat → Expr → Option (String × Int)
  | 0, _ => none
  | n + 1, .mk (.var (.global s _)) _ _ _ => some (s, 0)
  | n + 1, .mk (.stringLit s) _ _ _ => some (s, 0)
  | n + 1, .mk (.member x c i) _ _ _ =>
    match lvalAddr ld n x, memberOf p c i with
    | some (s, o), some (_, m) => if m.bitField.isNone then some (s, o + m.offset) else none
    | _, _ => none
  | n + 1, .mk (.deref x _) _ _ _ =>
    match ptrVal ld n x with
    | some (.addr s o) => some (s, o)
    | _ => none
  | n + 1, .mk (.complexPart im x) _ _ _ =>
    match lvalAddr ld n x, x.ty.ty with
    | some (s, o), .complex fk => some (s, if im then o + (t.floatLayout fk).size else o)
    | _, _ => none
  | _ + 1, _ => none
/-- The value of a pointer constant (6.6p7, p9): `&` of an lvalue, a
decayed array or function (`&*q` being `q`), a pointer conversion, a null pointer constant
converted to a pointer, an integer constant expression (`iceVal`)
converted to a pointer, a named constant (`namedInit`; only with `ld`, which
lets the value read an object), the selected arm of a conditional whose
condition is constant (a pointer constant, whose address is not null
unless it may be that of an undefined weak symbol, `weakUndefined`, or an
arithmetic constant, `arithTruth`), or such a pointer plus or minus
an integer constant expression scaled by the element size. An integer
value is a pointer's bits: converting an integer to a pointer, or moving an
integer-valued pointer, keeps the value modulo 2^(pointer width)
(6.3.2.3p5, as GCC converts), so a value that is zero there is null. -/
def ptrVal (ld : Bool) : Nat → Expr → Option PtrVal
  | 0, _ => none
  -- `&*q` is `q`, which is not dereferenced (6.5.3.2p3), also when it is
  -- an integer value.
  | n + 1, .mk (.addrOf (.mk (.deref q _) _ _ _)) _ _ _ => ptrVal ld n q
  | n + 1, .mk (.conv .arrayDecay x _ _ _) _ _ _ | n + 1, .mk (.conv .functionDecay x _ _ _) _ _ _
  | n + 1, .mk (.addrOf x) _ _ _ => (lvalAddr ld n x).map fun (s, o) => .addr s o
  | n + 1, .mk (.conv .pointerToPointer x _ _ _) _ _ _ => ptrVal ld n x
  | n + 1, .mk (.conv .cast x _ _ _) T _ _ => if isPointerTy T.ty then ptrVal ld n x else none
  | _ + 1, .mk (.conv .nullToPointer x _ _ _) _ _ _ => if isNullPtrConst t p x then some (.int 0) else none
  | _ + 1, .mk (.conv .intToPointer x _ _ _) _ _ _ =>
    (iceVal t p x).map fun v => .int (toBits (8 * t.pointer.size) v)
  | n + 1, .mk (.conv .lvalue x _ _ _) _ _ _ =>
    if !ld then none else
    match namedInit p x with
    | some (.scalar v) => ptrVal ld n v
    | some .zero => some (.int 0)
    | _ => none
  | n + 1, .mk (.cond c a b) _ _ _ =>
    let nz : Option Bool :=
      if (match c.ty.ty with | .pointer _ | .nullptr => true | _ => false) then
        (ptrVal ld n c).bind fun
          | .int v => some (v ≠ 0)
          | .addr s _ => if weakUndefined p s then none else some true
          -- (The address of a label is never null.)
          | .label .. => some true
      else arithTruth t p c
    match nz with
    | some true => ptrVal ld n a
    | some false => ptrVal ld n b
    | none => none
  | n + 1, .mk (.ptrAdd q k sz sub) _ _ _ =>
    match ptrVal ld n q, iceVal t p k with
    | some (.addr s o), some k => some (.addr s (if sub then o - k * sz else o + k * sz))
    | some (.int v), some k =>
      some (.int (toBits (8 * t.pointer.size) (if sub then v - k * sz else v + k * sz)))
    | _, _ => none
  | _ + 1, .mk (.intConst v) T _ _ => if T.ty = .nullptr then some (.int v) else none
  | _ + 1, .mk (.labelAddr f l) _ _ _ => some (.label f l)
  | _ + 1, _ => none
end

/-! `ptrVal` asks `weakUndefined` at each conditional whose condition is
an address, and `weakUndefined` scans every object and function of the
program: a static initialiser whose pointer conditionals nest `d` deep in
their conditions took time `d` times the size of the program (#551).
`ptrValW` is `ptrVal` with that question asked of `wk`, and the code of
`ptrVal` (`ptrVal_eq_ptrValT`) asks it of the undefined weak symbols,
collected once per evaluation, at its first conditional of an address. -/

mutual
/-- `lvalAddr`, with `wk` in place of `weakUndefined p` (`ptrValW`). -/
def lvalAddrW (wk : String → Bool) (ld : Bool) : Nat → Expr → Option (String × Int)
  | 0, _ => none
  | _ + 1, .mk (.var (.global s _)) _ _ _ => some (s, 0)
  | _ + 1, .mk (.stringLit s) _ _ _ => some (s, 0)
  | n + 1, .mk (.member x c i) _ _ _ =>
    match lvalAddrW wk ld n x, memberOf p c i with
    | some (s, o), some (_, m) => if m.bitField.isNone then some (s, o + m.offset) else none
    | _, _ => none
  | n + 1, .mk (.deref x _) _ _ _ =>
    match ptrValW wk ld n x with
    | some (.addr s o) => some (s, o)
    | _ => none
  | n + 1, .mk (.complexPart im x) _ _ _ =>
    match lvalAddrW wk ld n x, x.ty.ty with
    | some (s, o), .complex fk => some (s, if im then o + (t.floatLayout fk).size else o)
    | _, _ => none
  | _ + 1, _ => none
/-- `ptrVal`, with `wk s` in place of `weakUndefined p s`. -/
def ptrValW (wk : String → Bool) (ld : Bool) : Nat → Expr → Option PtrVal
  | 0, _ => none
  | n + 1, .mk (.addrOf (.mk (.deref q _) _ _ _)) _ _ _ => ptrValW wk ld n q
  | n + 1, .mk (.conv .arrayDecay x _ _ _) _ _ _ | n + 1, .mk (.conv .functionDecay x _ _ _) _ _ _
  | n + 1, .mk (.addrOf x) _ _ _ => (lvalAddrW wk ld n x).map fun (s, o) => .addr s o
  | n + 1, .mk (.conv .pointerToPointer x _ _ _) _ _ _ => ptrValW wk ld n x
  | n + 1, .mk (.conv .cast x _ _ _) T _ _ => if isPointerTy T.ty then ptrValW wk ld n x else none
  | _ + 1, .mk (.conv .nullToPointer x _ _ _) _ _ _ => if isNullPtrConst t p x then some (.int 0) else none
  | _ + 1, .mk (.conv .intToPointer x _ _ _) _ _ _ =>
    (iceVal t p x).map fun v => .int (toBits (8 * t.pointer.size) v)
  | n + 1, .mk (.conv .lvalue x _ _ _) _ _ _ =>
    if !ld then none else
    match namedInit p x with
    | some (.scalar v) => ptrValW wk ld n v
    | some .zero => some (.int 0)
    | _ => none
  | n + 1, .mk (.cond c a b) _ _ _ =>
    let nz : Option Bool :=
      if (match c.ty.ty with | .pointer _ | .nullptr => true | _ => false) then
        (ptrValW wk ld n c).bind fun
          | .int v => some (v ≠ 0)
          | .addr s _ => if wk s then none else some true
          | .label .. => some true
      else arithTruth t p c
    match nz with
    | some true => ptrValW wk ld n a
    | some false => ptrValW wk ld n b
    | none => none
  | n + 1, .mk (.ptrAdd q k sz sub) _ _ _ =>
    match ptrValW wk ld n q, iceVal t p k with
    | some (.addr s o), some k => some (.addr s (if sub then o - k * sz else o + k * sz))
    | some (.int v), some k =>
      some (.int (toBits (8 * t.pointer.size) (if sub then v - k * sz else v + k * sz)))
    | _, _ => none
  | _ + 1, .mk (.intConst v) T _ _ => if T.ty = .nullptr then some (.int v) else none
  | _ + 1, .mk (.labelAddr f l) _ _ _ => some (.label f l)
  | _ + 1, _ => none
end

theorem ptrValW_weakUndefined :
    lvalAddrW t p (weakUndefined p) = lvalAddr t p ∧ ptrValW t p (weakUndefined p) = ptrVal t p := by
  have h1 : lvalAddrW._f t p (weakUndefined p) = lvalAddr._f t p := by
    funext ld n f
    delta lvalAddrW._f lvalAddr._f
    with_unfolding_all rfl
  have h2 : ptrValW._f t p (weakUndefined p) = ptrVal._f t p := by
    funext ld n f
    delta ptrValW._f ptrVal._f
    with_unfolding_all rfl
  constructor <;> funext ld n x
  · delta lvalAddrW lvalAddr; rw [h1, h2]
  · delta ptrValW ptrVal; rw [h1, h2]

/-- The symbols for which `weakUndefined` holds (`weakUndefinedSymbols`),
filtered from the arrays (which allocates only for those symbols). -/
def weakUndefinedList : List String :=
  ((p.globals.filter fun g => g.attrs.weak && g.status == .declaration && g.attrs.aliasOf.isNone).map
    (·.symbol)).toList ++
  ((p.functions.filter fun f => f.attrs.weak && f.attrs.aliasOf.isNone &&
    (f.definition == .none || f.definition == .inlineOnly)).map (·.symbol)).toList

theorem weakUndefinedList_contains (s : String) :
    (weakUndefinedList p).contains s = weakUndefined p s := by
  simp only [weakUndefinedList, weakUndefined, Array.toList_map, Array.toList_filter,
    List.contains_eq_any_beq, ← Array.any_toList,
    List.any_append, List.any_map, List.any_filter, Function.comp_def]
  congr 1 <;> congr 1 <;> funext x
  all_goals
    rw [show (s == x.symbol) = (x.symbol == s) from Bool.eq_iff_iff.2 (by simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩)]
    cases (x.symbol == s) <;> simp

/-- Whether the program has a weak object or function: without one, no
symbol is an undefined weak one (`weakUndefined_anyWeak`). -/
def anyWeak : Bool :=
  p.globals.any (·.attrs.weak) || p.functions.any (·.attrs.weak)

theorem weakUndefined_anyWeak (s : String) : weakUndefined p s = true → anyWeak p = true := by
  simp only [weakUndefined, anyWeak, Bool.or_eq_true, Array.any_eq_true, Bool.and_eq_true]
  rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
  · exact Or.inl ⟨i, hi, h.1.1.2⟩
  · exact Or.inr ⟨i, hi, h.1.1.2⟩

/-- `ptrVal`, asking `weakUndefined` of the undefined weak symbols, which
are collected (`weakUndefinedList`) when first asked, and only if the
program has a weak symbol at all (`anyWeak`, which allocates nothing): so
an evaluation scans the program once at most, where `ptrVal` scanned it
at each conditional of an address. (Not more than once per evaluation:
each static initialiser's pointer constants are evaluated apart.) -/
def ptrValT (ld : Bool) (n : Nat) (e : Expr) : Option PtrVal :=
  let hasWeak : Thunk Bool := Thunk.mk fun _ => anyWeak p
  let weak : Thunk KSet := Thunk.mk fun _ => KSet.ofList (weakUndefinedList p)
  ptrValW t p (fun s => hasWeak.get && weak.get.contains s) ld n e

@[csimp] theorem ptrVal_eq_ptrValT : @ptrVal = @ptrValT := by
  funext t p ld n e
  have : (fun s => anyWeak p && (KSet.ofList (weakUndefinedList p)).contains s) = weakUndefined p := by
    funext s
    rw [KSet.contains_ofList, weakUndefinedList_contains]
    cases h : weakUndefined p s
    · simp
    · simp [weakUndefined_anyWeak p s h]
  show ptrVal t p ld n e =
    ptrValW t p (fun s => anyWeak p && (KSet.ofList (weakUndefinedList p)).contains s) ld n e
  rw [this, (ptrValW_weakUndefined t p).2]

/-! ## Local conditions of expression nodes -/

section
variable (Γ : Env)

/-- Every node: its type refers only to existing composites and enums; no
value has type `long double` or `long double _Complex`; no value has an
atomic type (the value of an atomic object has the non-atomic type,
6.3.2.1p2); and the hidden bounds its type reads are objects in scope. -/
def Common (T : QualType) (cat : ValueCat) : Prop :=
  tyOK Γ.target Γ.prog T.ty = true ∧
    (cat = .rvalue → (T.ty = .float .longDouble → Γ.target.longDoubleValues = true) ∧
      T.ty ≠ .complex .longDouble ∧ T.ty.isAtomic = false) ∧
    ∀ b ∈ typeBounds T.ty, b ∈ Γ.scope

/-- An integer constant (6.4.4.1, 6.4.4.3, 6.4.4.4): an rvalue whose value is
representable in its integer type; or C23 `nullptr` (the constant 0 of type
`nullptr_t`). -/
def IntConstOK (v : Int) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧
  match T.ty with
  | .nullptr => v = 0
  | ty => match intKindOf Γ.prog ty with
    | some k => Representable Γ.target k v
    | none => False

/-- A floating constant (6.4.4.2): a `float`, `double` or `long double`
rvalue whose bit pattern is in the type's format on the target (binary32,
binary64, or the target's `long double` format, `Target.floatFormat`, when
the frontend has its values, `Target.longDoubleValues`). -/
def FloatConstOK (v : FloatBits) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧
  match T.ty, v with
  | .float .float, .binary32 _ => True
  | .float .double, .binary64 _ => True
  | .float .longDouble, v =>
    Γ.target.longDoubleValues = true ∧ v.format = Γ.target.floatFormat .longDouble
  | _, _ => False

/-- A complex constant (docs/AST.md, *Complex arithmetic*): a `float
_Complex` or `double _Complex` rvalue whose two bit patterns, the real and
imaginary parts, are in the format of the corresponding real type. -/
def ComplexConstOK (re im : FloatBits) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧
  match T.ty, re, im with
  | .complex .float, .binary32 _, .binary32 _ => True
  | .complex .double, .binary64 _, .binary64 _ => True
  | _, _, _ => False

/-- The type of a string literal's array object (6.4.5p6): array of the
element type with one element per code unit, the null included. -/
def stringType (sd : StringData) : QualType :=
  .mk (.array (.mk (.int sd.elem) {} none) (.fixed sd.units.size)) {} none

/-- The types through which a string-literal object may be designated: its
own type (6.4.5p6), or that type with `const` elements. The second is the
type of `__func__` (6.4.2.2p1, `static const char __func__[]`), which the
AST represents as a string-literal object; since a string literal's object
must not be modified anyway (6.4.5p7), viewing it with `const` elements
adds no behaviour. -/
def StringTypeOK (sd : StringData) (T : QualType) : Prop :=
  T.erase = (stringType sd).erase ∨
  T.erase = (QualType.mk (.array (.mk (.int sd.elem) { const := true } none)
    (.fixed sd.units.size)) {} none).erase

instance : Decidable (StringTypeOK sd T) := by unfold StringTypeOK; infer_instance

/-- The type part of the conversions that relate two types only:
* integer promotion (6.3.1.1p2): to the promotion of an integer type;
* the usual arithmetic conversions (6.3.1.8): from an arithmetic type to a
  target whose corresponding real type (`corrReal`) is the common real type
  of it and the source's, and which is complex if the source is. So a real
  operand converts to the common real type, a complex one to the complex
  type of it (6.3.1.8p1); and a real operand may also convert to the
  complex type of the common real type, as the operands of `==`, `!=` and
  `?:` with a complex other operand do (docs/AST.md, *Complex
  arithmetic*). The other operand is not seen here, so this is looser than
  6.3.1.8 for complex targets;
* conversion as if by assignment (6.5.16.1p2) and by a cast (6.5.4p2):
  between arithmetic types (6.3.1.6, 6.3.1.7 for complex types); and an
  explicit cast that needs no conversion (6.5.4, docs/AST.md,
  *Conversions*), from a pointer, structure or union type to the same
  type (typedef names aside);
* conversion to `_Bool` (6.3.1.2): from a scalar type. -/
def ConvPairOK (k : ConvKind) (src dst : CType) : Prop :=
  match k with
  | .intPromotion =>
    match intKindOf Γ.prog src with
    | some s => dst = .int (promoteKind Γ.target s)
    | none => False
  | .usualArith =>
    isArithTy Γ.target Γ.prog src ∧ isArithTy Γ.target Γ.prog dst ∧ (isComplexTy src = true → isComplexTy dst = true) ∧
      commonReal Γ.target Γ.prog (corrReal src) (corrReal dst) = some (corrReal dst)
  | .assign => isArithTy Γ.target Γ.prog src ∧ isArithTy Γ.target Γ.prog dst
  | .cast =>
    (isArithTy Γ.target Γ.prog src ∧ isArithTy Γ.target Γ.prog dst) ∨
      (src.erase = dst.erase ∧ (isPointerTy src = true ∨ isCompositeTy src = true))
  | .toBool => isScalarTy Γ.target Γ.prog src ∧ dst = .int .bool
  | _ => False

/-- The bit-field member a bit-field lvalue designates. -/
def bitFieldOf? (l : Expr) : Option Member :=
  match l.node with
  | .bitField _ c i =>
    match memberOf Γ.prog c i with
    | some (_, m) => if m.bitField.isSome then some m else none
    | none => none
  | _ => none

/-- The bit-field member whose value an rvalue is, which has the field's
type as GCC types it (promoting by the width, `bitFieldPromotion?`): the
lvalue conversion of a bit-field member, a bit-field member of an rvalue
(`f().x`), an assignment, compound assignment, increment or decrement of a
bit-field, and a comma or statement expression whose value is one of
these. -/
def bitFieldRead? (x : Expr) : Option Member :=
  match _h : x.node with
  | .conv .lvalue l _ _ _ => bitFieldOf? Γ l
  | .bitField .. => if x.cat = .rvalue then bitFieldOf? Γ x else none
  | .assign l _ | .compoundAssign _ _ l .. | .incDec _ _ l .. => bitFieldOf? Γ l
  | .comma _ r => bitFieldRead? r
  | .stmtExpr _ _ (some v) => bitFieldRead? v
  | _ => none
termination_by sizeOf x
decreasing_by all_goals (have := Ast.Expr.sizeOf_node_lt x; rw [_h] at this; simp at this; omega)

/-- The integer promotion of a bit-field (6.3.1.1p2, applied as GCC applies
it to bit-fields of every integer type): `int` when `int` represents every
value of the field's width and signedness, `unsigned int` for an unsigned
field as wide as `int`; for a wider field, `none` (no promotion by width;
the declared type promotes as usual) when it is as wide as its declared
type, and otherwise the type of exactly its width that GCC computes in:
`long` or `unsigned long` for 64 bits, else `IntKind.bits`. -/
def bitFieldPromotion? (m : Member) : Option IntKind :=
  match m.bitField with
  | none => none
  | some bf =>
    let w := Γ.target.intWidth .int
    if bf.width < w ∨ (bf.signed = true ∧ bf.width = w) then some .int
    else if bf.width = w then some .uint
    else match intKindOf Γ.prog m.type.ty with
      | none => none
      | some k =>
        if bf.width = Γ.target.intWidth k then none
        else if bf.width = Γ.target.intWidth .long then some (if bf.signed then .long else .ulong)
        else some (.bits bf.signed bf.width)

/-- An rvalue the integer promotions leave unchanged, as an operand that
they apply to must be (6.3.1.1p2): not a bit-field read whose promotion by
width (`bitFieldPromotion?`) is another type. -/
def NoPendingPromotion (x : Expr) : Prop :=
  match bitFieldRead? Γ x with
  | some bf =>
    match bitFieldPromotion? Γ bf with
    | some k => x.ty.ty = .int k
    | none => True
  | none => True

instance : Decidable (NoPendingPromotion Γ x) := by
  unfold NoPendingPromotion; repeat' (first | infer_instance | split)

/-- The type part of the integer promotion of an rvalue (6.3.1.1p2): for a
bit-field read with a promotion by width, that one (as GCC applies it to
bit-fields of every integer type: `bitFieldPromotion?`); otherwise the
promotion of its type. -/
def IntPromotionOK (x : Expr) (T : CType) : Prop :=
  match (bitFieldRead? Γ x).bind (bitFieldPromotion? Γ) with
  | some k => T = .int k
  | none => ConvPairOK Γ .intPromotion x.ty.ty T

/-- A conversion node `conv k x : T`, by kind (the source type is `x`'s, the
target type `T`, which is unqualified):
* `lvalue` (6.3.2.1p2): `x` is an lvalue of a complete non-array object type
  (or `void`), and `T` is its unqualified type;
* `arrayDecay` (6.3.2.1p3): `x` has array type, `T` is pointer to its
  element type;
* `functionDecay` (6.3.2.1p4): `x` is a function designator, `T` is pointer
  to its function type;
* `intPromotion` (6.3.1.1p2): `IntPromotionOK` (for a bit-field read with
  a promotion by width, exactly that one);
* `usualArith`, `assign`, `cast`, `toBool`: see `ConvPairOK`;
* `nullToPointer` (6.3.2.3p3): `x` is a null pointer constant and `T` a
  pointer type or `nullptr_t`;
* `pointerToInt` (6.3.2.3p6), `intToPointer` (6.3.2.3p5),
  `pointerToPointer` (6.3.2.3p1, p2, p7): between the named type classes;
* `defaultArgPromotion` (6.5.2.2p6): `float` to `double`, or an integer
  type to its integer promotion, as for `intPromotion`;
* `toVoid` (6.3.2.2): to `void`;
* `toTransparentUnion` (GCC's `transparent_union`): never a conversion
  node of its own; it is only an argument of a call (`CallOK`,
  `TransparentArgOK`).
Every kind but the first three takes an rvalue. -/
def ConvOK (k : ConvKind) (x : Expr) (T : QualType) : Prop :=
  T.quals = {} ∧
  match k with
  | .lvalue =>
    x.cat = .lvalue ∧ isArrayTy x.ty.ty = false ∧ T.ty.erase = x.ty.ty.erase ∧
      (x.ty.ty = .void ∨ isCompleteObj Γ.target Γ.prog x.ty.ty)
  | .arrayDecay =>
    match x.ty.ty with
    | .array e _ => T.ty.erase = (CType.pointer e).erase
    | _ => False
  | .functionDecay =>
    x.cat = .lvalue ∧
    match x.ty.ty with
    | .function f => T.ty.erase = (CType.pointer (.mk (.function f) {} none)).erase
    | _ => False
  | .intPromotion => x.cat = .rvalue ∧ IntPromotionOK Γ x T.ty
  | .usualArith | .assign | .cast | .toBool => x.cat = .rvalue ∧ ConvPairOK Γ k x.ty.ty T.ty
  | .nullToPointer =>
    isNullPtrConst Γ.target Γ.prog x ∧ (isPointerTy T.ty ∨ T.ty = .nullptr)
  | .pointerToInt => x.cat = .rvalue ∧ isPointerTy x.ty.ty ∧ isIntegerTy Γ.prog T.ty
  | .intToPointer => x.cat = .rvalue ∧ isIntegerTy Γ.prog x.ty.ty ∧ isPointerTy T.ty
  | .pointerToPointer => x.cat = .rvalue ∧ isPointerTy x.ty.ty ∧ isPointerTy T.ty
  | .defaultArgPromotion =>
    x.cat = .rvalue ∧
    ((x.ty.ty = .float .float ∧ T.ty = .float .double) ∨ IntPromotionOK Γ x T.ty ∨
      -- A value of GCC's type of a bit-field's width is passed as one of
      -- the standard type that carries it.
      (match x.ty.ty with
       | .int (.bits sg w) => T.ty = .int (IntKind.bits sg w).carrier
       | _ => False))
  | .toVoid => x.cat = .rvalue ∧ T.ty = .void
  | .toTransparentUnion => False

/-- The cast flag of a conversion node `conv k x fromCast : T`
(`ExprNode.conv`): the conversion of a cast expression (6.5.4) has a kind
a cast performs (`ConvKind.castable`); a `cast` conversion that is not one
is between arithmetic types (an identity cast of a pointer, structure or
union, which converts nothing, is only kept for a cast expression). -/
def CastFlagOK (k : ConvKind) (fromCast : Bool) (x : Expr) (T : QualType) : Prop :=
  if fromCast then k.castable = true
  else k = .cast → isArithTy Γ.target Γ.prog x.ty.ty = true ∧ isArithTy Γ.target Γ.prog T.ty = true

/-- The kinds of the conversions between integers that an address
converted to an integer passes through on its way back to a pointer, in
an address the frontend folds (`Elab.addrSumWith`). -/
def _root_.LeanCFrontend.Ast.ConvKind.isIntConv : ConvKind → Bool
  | .intPromotion | .usualArith | .cast | .assign => true
  | _ => false

/-- The source conversions a folded pointer constant may replace
(`ExprNode.conv`, `replaced`): `pointerToInt`, conversions between
integers (`ConvKind.isIntConv`), then `intToPointer`. -/
def replacedShape : List ConvKind → Bool
  | .pointerToInt :: rest => go rest
  | _ => false
where
  go : List ConvKind → Bool
    | [.intToPointer] => true
    | k :: rest => k.isIntConv && go rest
    | [] => false

/-- The record of the source conversions a conversion replaces
(`ExprNode.conv`, `replaced`, #451): none, or, on a `pointerToPointer`
conversion in a static initialiser (`Env.staticInit`), the address
converted to an integer and back that it was folded from
(`replacedShape`). -/
def ReplacedOK (k : ConvKind) (rp : List ConvKind) : Prop :=
  rp = [] ∨ (k = .pointerToPointer ∧ Γ.staticInit = true ∧ replacedShape rp = true)

instance : Decidable (ReplacedOK Γ k rp) := by unfold ReplacedOK; infer_instance

/-- The floating kind of the parts of a complex arithmetic. -/
def _root_.LeanCFrontend.Ast.ArithKind.complexOf? : ArithKind → Option FloatKind
  | .complexFloat => some .float
  | .complexDouble => some .double
  | _ => none

/-- The floating kind of the parts of a complex comparison. -/
def _root_.LeanCFrontend.Ast.CmpKind.complexOf? : CmpKind → Option FloatKind
  | .complexFloat => some .float
  | .complexDouble => some .double
  | _ => none

/-- An operand of complex arithmetic whose parts have floating kind `fk`:
of the complex type or of its corresponding real type (docs/AST.md,
*Complex arithmetic*). -/
def isComplexOperand (fk : FloatKind) (ty : CType) : Bool :=
  ty = .complex fk || ty = .float fk

/-- Whether `x` is an implicit conversion (`usualArith`) of a real value to a
complex type. An operand of complex arithmetic keeps its domain (Annex
G.5.1: a real operand takes part as a real value, without a zero imaginary
part), so this is not one; an explicit cast is. -/
def isRealToComplexUsual (x : Expr) : Bool :=
  match x.node with
  | .conv .usualArith y _ _ _ => !isComplexTy y.ty.ty && isComplexTy x.ty.ty
  | _ => false

/-- Unary `-` and `~` (6.5.3.3): on a promoted arithmetic rvalue (an integer
one for `~`), giving an unqualified rvalue of the same type, computed in that
type's arithmetic. With a complex kind, only `-`, on a value of that complex
type (`~`, GCC's conjugation, is not supported). -/
def UnaryOK (op : UnaryArith) (k : ArithKind) (x : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ x.cat = .rvalue ∧ T.quals = {} ∧
  match k.complexOf? with
  | some fk => op = .neg ∧ T.ty = .complex fk ∧ x.ty.ty = .complex fk
  | none =>
    NoPendingPromotion Γ x ∧ T.ty.erase = x.ty.ty.erase ∧
      isPromotedArith Γ.target T.ty ∧ arithKindOf Γ.target Γ.prog T.ty = some k ∧
      (op = .bitNot → isIntegerTy Γ.prog T.ty)

/-- `!x` (6.5.3.3p5): a scalar rvalue; the result is an `int` rvalue. -/
def LogNotOK (x : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ x.cat = .rvalue ∧ isScalarTy Γ.target Γ.prog x.ty.ty ∧ T.ty = .int .int

def _root_.LeanCFrontend.Ast.ArithOp.isShift : ArithOp → Bool
  | .shl | .shr => true
  | _ => false

/-- `%`, `&`, `^`, `|`, `<<`, `>>` need integer operands (6.5.5p2, 6.5.7p2,
6.5.10–6.5.12). -/
def _root_.LeanCFrontend.Ast.ArithOp.needsInteger : ArithOp → Bool
  | .rem | .bitAnd | .bitXor | .bitOr | .shl | .shr => true
  | _ => false

/-- The operators of complex arithmetic: `+`, `-`, `*`, `/` (6.5.5p2,
6.5.6p2). -/
def _root_.LeanCFrontend.Ast.ArithOp.isComplexOp : ArithOp → Bool
  | .add | .sub | .mul | .div => true
  | _ => false

/-- A binary arithmetic operator (6.5.5–6.5.7, 6.5.10–6.5.12). The result
type `T` is a promoted arithmetic type and the tag `k` is its arithmetic.
For all but the shifts both operands have type `T` (after the usual
arithmetic conversions, 6.3.1.8); for shifts the left operand has type `T`
and the right one its own promoted integer type (6.5.7p3).

With a complex kind (docs/AST.md, *Complex arithmetic*), the operator is
`+`, `-`, `*` or `/`, the result type `T` is the kind's complex type, and
each operand has type `T` or its corresponding real type `R` (which takes
part as a real value, Annex G.5.1), at least one of them `T`, and neither
is an implicit conversion of a real value to `T` (`isRealToComplexUsual`). -/
def ArithOK (op : ArithOp) (k : ArithKind) (l r : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧
  match k.complexOf? with
  | some fk =>
    op.isComplexOp = true ∧ T.ty = .complex fk ∧ isComplexOperand fk l.ty.ty = true ∧
      isComplexOperand fk r.ty.ty = true ∧ (l.ty.ty = .complex fk ∨ r.ty.ty = .complex fk) ∧
      isRealToComplexUsual l = false ∧ isRealToComplexUsual r = false
  | none =>
    NoPendingPromotion Γ l ∧ NoPendingPromotion Γ r ∧
      isPromotedArith Γ.target T.ty ∧ arithKindOf Γ.target Γ.prog T.ty = some k ∧
      l.ty.ty.erase = T.ty.erase ∧
      (if op.isShift then isPromotedArith Γ.target r.ty.ty ∧ isIntegerTy Γ.prog r.ty.ty
       else r.ty.ty.erase = T.ty.erase) ∧
      (op.needsInteger → isIntegerTy Γ.prog T.ty)

def _root_.LeanCFrontend.Ast.CmpOp.isRelational : CmpOp → Bool
  | .lt | .gt | .le | .ge => true
  | _ => false

def cmpKindOf : ArithKind → CmpKind
  | .signed w => .signed w
  | .unsigned w => .unsigned w
  | .float => .float
  | .double => .double
  | .longDouble => .longDouble
  | .complexFloat => .complexFloat
  | .complexDouble => .complexDouble

/-- Relational and equality operators (6.5.8, 6.5.9): both operands are
rvalues of the same type; either a promoted arithmetic type whose arithmetic
the tag names (after the usual arithmetic conversions), or, with tag
`pointer`, a pointer type (not to a function, for the relational operators,
6.5.8p2), or for `==` and `!=` C23 `nullptr_t` (6.5.9p2); or, with a complex
tag, for `==` and `!=` only, the tag's complex type (6.5.9p2, 6.5.8p2). The
result is an `int` rvalue. -/
def CmpOK (op : CmpOp) (k : CmpKind) (l r : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.ty = .int .int ∧
    NoPendingPromotion Γ l ∧ NoPendingPromotion Γ r ∧ l.ty.ty.erase = r.ty.ty.erase ∧
    (if k = .pointer then
      (isPointerTy l.ty.ty ∨ l.ty.ty = .nullptr) ∧
        (op.isRelational → match l.ty.ty with
          | .pointer q => isFunctionTy q.ty = false
          | _ => False)
     else match k.complexOf? with
       | some fk => op.isRelational = false ∧ l.ty.ty = .complex fk
       | none => isPromotedArith Γ.target l.ty.ty ∧
           (arithKindOf Γ.target Γ.prog l.ty.ty).map cmpKindOf = some k)

/-- Pointer plus or minus an integer (6.5.6p2, p8): a pointer rvalue and a
promoted integer rvalue; the result has the pointer's (unqualified) type and
the element size is the pointee's size. -/
def PtrAddOK (ptr idx : Expr) (sz : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ ptr.cat = .rvalue ∧ idx.cat = .rvalue ∧ NoPendingPromotion Γ idx ∧ T.quals = {} ∧
    T.ty.erase = ptr.ty.ty.erase ∧ isIntegerTy Γ.prog idx.ty.ty ∧
    isPromotedArith Γ.target idx.ty.ty ∧ ptrElemSize Γ.target Γ.prog ptr.ty.ty = some sz

/-- Pointer plus or minus integer where the pointee is a variable length
array type (6.5.6p8): as `PtrAddOK`, scaled by `elemSize`, the canonical
expression of the pointee's size. -/
def VMPtrAddOK (ptr idx elemSize : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ ptr.cat = .rvalue ∧ idx.cat = .rvalue ∧ NoPendingPromotion Γ idx ∧ T.quals = {} ∧
    T.ty.erase = ptr.ty.ty.erase ∧ isIntegerTy Γ.prog idx.ty.ty ∧
    isPromotedArith Γ.target idx.ty.ty ∧
    ∃ q, ptr.ty.ty = .pointer q ∧ vlaSizeB Γ.target Γ.prog q.ty elemSize = true

/-- A pointee type that pointer subtraction may scale by: complete, or a
variable length array type. -/
def SizedPointee (ty : CType) : Prop :=
  ∃ q, ty = .pointer q ∧ (isCompleteObj Γ.target Γ.prog q.ty = true ∨ isVLATy q.ty = true)

/-- Pointer minus pointer where a pointee is a variable length array type
(6.5.6p9): as `PtrDiffOK`, scaled by `elemSize`, the canonical expression
of the size of one of the pointees (both have it when the program is
defined, 6.7.6.2p6). -/
def VMPtrDiffOK (l r elemSize : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.ty = .int Γ.target.ptrdiffT ∧
    SizedPointee Γ l.ty.ty ∧ SizedPointee Γ r.ty.ty ∧
    PointeesCompatible Γ.target Γ.prog l.ty.ty r.ty.ty ∧
    ∃ q, (l.ty.ty = .pointer q ∨ r.ty.ty = .pointer q) ∧
      vlaSizeB Γ.target Γ.prog q.ty elemSize = true

/-- The size of a `vlaBound` statement (6.7.6.2p5): an rvalue of promoted
integer type. -/
def BoundSizeOK (e : Expr) : Prop :=
  e.cat = .rvalue ∧ NoPendingPromotion Γ e ∧ isIntegerTy Γ.prog e.ty.ty ∧
    isPromotedArith Γ.target e.ty.ty

instance : Decidable (BoundSizeOK Γ e) := by unfold BoundSizeOK; infer_instance

/-- Pointer minus pointer (6.5.6p3, p9): rvalues pointing to compatible types
(qualifiers aside), both complete, of nonzero size `sz`; the result has type
`ptrdiff_t`. -/
def PtrDiffOK (l r : Expr) (sz : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.ty = .int Γ.target.ptrdiffT ∧
    ptrElemSize Γ.target Γ.prog l.ty.ty = some sz ∧
    ptrElemSize Γ.target Γ.prog r.ty.ty = some sz ∧ sz > 0 ∧
    PointeesCompatible Γ.target Γ.prog l.ty.ty r.ty.ty

/-- `&&` and `||` (6.5.13, 6.5.14): scalar rvalues, an `int` result. -/
def LogicOK (l r : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ isScalarTy Γ.target Γ.prog l.ty.ty ∧
    isScalarTy Γ.target Γ.prog r.ty.ty ∧ T.ty = .int .int

/-- `c ? a : b` (6.5.15): a scalar condition; both arms are rvalues already
converted to the (unqualified) result type, which is `void`, a scalar type
or a structure or union type (6.5.15p3, p5, p6). -/
def CondOK (c a b : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ c.cat = .rvalue ∧ isScalarTy Γ.target Γ.prog c.ty.ty ∧ a.cat = .rvalue ∧
    b.cat = .rvalue ∧ T.quals = {} ∧ a.ty.ty.erase = T.ty.erase ∧ b.ty.ty.erase = T.ty.erase ∧
    (T.ty = .void ∨ isScalarTy Γ.target Γ.prog T.ty ∨ isCompositeTy T.ty)

/-- The comma operator (6.5.17): the result is the right operand's value.
The left operand, evaluated as a void expression, is an rvalue: an lvalue
there has its lvalue conversion (6.3.2.1p2), as the elaborator gives it. -/
def CommaOK (l r : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧ T.erase = r.ty.erase

/-- An operand a subscript `E1[E2]` (6.5.2.1p2) dereferences: the sum of
a pointer and an index (`ptrAdd` or `vmPtrAdd`, adding), not a pointer to
function. -/
def subscriptOperandB (x : Expr) : Bool :=
  (match x.node with
    | .ptrAdd _ _ _ false | .vmPtrAdd _ _ _ false => true
    | _ => false) &&
  -- Not a pointer to function, which GCC does not subscript.
  !(x.ty.ty matches .pointer (.mk (.function _) _ _))

/-- `*x` (6.5.3.2p2, p4): `x` is a pointer rvalue; the result is an lvalue
(or function designator) of the pointee type. A subscript (`sub`) has an
operand that `subscriptOperandB` accepts. -/
def DerefOK (x : Expr) (sub : Bool) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .lvalue ∧ x.cat = .rvalue ∧ (sub = true → subscriptOperandB x = true) ∧
    match x.ty.ty with
    | .pointer q => T.erase = q.erase
    | _ => False

def _root_.LeanCFrontend.Ast.Expr.isBitFieldB (x : Expr) : Bool :=
  match x.node with
  | .bitField .. => true
  | _ => false

/-- `&x` (6.5.3.2p1, p3): an lvalue or function designator that is not a
bit-field; the result is an unqualified pointer to its type. -/
def AddrOfOK (x : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ x.cat = .lvalue ∧ x.isBitFieldB = false ∧ T.quals = {} ∧
    T.ty.erase = (CType.pointer x.ty).erase

/-- The labels of a function body that `&&label` may name and a computed
goto go to: those outside its statement expressions. -/
def bodyLabels (b : FunctionBody) : List String := (labelsOf [] [b.body]).map (·.1)

/-- Whether the program has a definition of symbol `f` (in `functions`, or
an inline definition among `sharedFunctions`) whose body has the label `l`
outside its statement expressions (`bodyLabels`), and, with `name = some
n`, whose C name is `n`. -/
def funHasLabel (p : Program) (f l : String) (name : Option String := none) : Bool :=
  (p.functions.toList ++ p.sharedFunctions.toList).any fun fd =>
    fd.symbol == f && name.all (fd.name == ·) && match fd.body with
    | some b => (bodyLabels b).contains l
    | none => false

/-- GNU `&&l` of function `f` (`ExprNode.labelAddr`): an unqualified
`void *` rvalue. In a function, `f` is the function and `l` a label of its
body outside its statement expressions (`Env.fnLabels`); in a static
initialiser, `f` is a function the program defines whose body has the
label `l` so (`funHasLabel`), and the object is the block-scope static of
that definition (`staticLabelsOK`, in `GlobalWT`). -/
def LabelAddrOK (f l : String) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ T.quals = {} ∧ T.ty.erase = .pointer (.mk .void {} none) ∧
  match Γ.fnSymbol with
  | some s => f = s ∧ l ∈ Γ.fnLabels.map (·.1)
  | none => funHasLabel Γ.prog f l = true

/-- GNU `goto *e` (`Stmt.computedGoto`): `e` is an unqualified `void *`
rvalue, in a function; no variably modified declaration is in scope at the
jump nor at any label it may go to (`Env.fnLabels`), so that it neither
enters nor leaves the scope of one. -/
def ComputedGotoOK (e : Expr) : Prop :=
  e.cat = .rvalue ∧ e.ty.quals = {} ∧ e.ty.ty.erase = .pointer (.mk .void {} none) ∧
    Γ.fnSymbol.isSome ∧ Γ.vmLive = [] ∧ Γ.frees = [] ∧ ∀ x ∈ Γ.fnLabels, x.2 = []

/-- Member access `x.m` (6.5.2.3p1, p3; `->` is `.` on `*p`): `x` has the
structure or union type the node names, which is complete; the member index
is in range; the member is a bit-field exactly when the node is a
`bitField` node (`bit`); the result has the member's type qualified with
`x`'s qualifiers, and `x`'s value category. A zero-width bit-field is no
member to access (`Member.designates`). -/
def MemberOK (bit : Bool) (x : Expr) (c : CompositeId) (i : Nat) (T : QualType) (cat : ValueCat) :
    Prop :=
  cat = x.cat ∧ x.ty.ty = .composite c ∧
  match memberOf Γ.prog c i with
  | some (C, m) => C.complete = true ∧ m.bitField.isSome = bit ∧ m.designates = true ∧
      T.erase = (qualifyT m.type x.ty.quals).erase
  | none => False

/-- GNU `__real__ x` and `__imag__ x` of an operand of complex type
(docs/AST.md, *Complex arithmetic*): the part has the corresponding real
type with `x`'s qualifiers, and `x`'s value category (the part's object
when `x` is an lvalue). -/
def ComplexPartOK (x : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = x.cat ∧
  match x.ty.ty with
  | .complex fk => T.erase = (QualType.mk (.float fk) x.ty.quals none).erase
  | _ => False

/-- The lvalue part of a modifiable lvalue (6.3.2.1p1): an lvalue of complete
object type that is not an array. (The other part, that no part of the type
is `const`, is `¬ ConstWithin`, a separate premise.) -/
def LvalueShapeOK (l : Expr) : Prop :=
  l.cat = .lvalue ∧ isCompleteObj Γ.target Γ.prog l.ty.ty ∧ isArrayTy l.ty.ty = false

/-- Simple assignment (6.5.16.1): the right operand is an rvalue already
converted to the unqualified type of the left; the result is an unqualified
rvalue of that type (6.5.16p3). -/
def AssignOK (l r : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ r.cat = .rvalue ∧ r.ty.ty.erase = l.ty.ty.erase ∧
    T.quals = {} ∧ T.ty.erase = l.ty.ty.erase

/-- The type the value of an lvalue takes part in arithmetic with, when it
is not the lvalue's own: for a bit-field, its promotion by width
(`bitFieldPromotion?`, 6.3.1.1p2). -/
def bitFieldOperandTy? (l : Expr) : Option CType :=
  ((bitFieldOf? Γ l).bind (bitFieldPromotion? Γ)).map CType.int

/-- The type the value of an integer lvalue has after the integer
promotions (6.3.1.1p2): its promotion by width for a bit-field that has one
(`bitFieldOperandTy?`), otherwise its type's promotion. -/
def promotedLvalueTy? (l : Expr) : Option CType :=
  match bitFieldOperandTy? Γ l with
  | some bt => some bt
  | none => (intKindOf Γ.prog l.ty.ty).map fun k => .int (promoteKind Γ.target k)

/-- The computation type of GCC's atomic fetch builtins on an object of
integer type `A` (docs/AST.md, *Atomic operations*): the unsigned version
of `A`'s promoted type, so that the operation wraps. -/
def fetchComputeTy? (A : CType) : Option CType :=
  (intKindOf Γ.prog A).map fun k => .int (toUnsignedKind (promoteKind Γ.target k))

/-- Compound assignment on arithmetic operands (6.5.16.2): the left operand's
value is converted to the computation type `ct` with `toC`, combined with the
right operand in `ct`'s arithmetic (the right operand has type `ct`, or its
own promoted type for shifts), and converted back with `fromC`. For a
bit-field, `toC` may instead be a conversion from its promoted type
(`bitFieldOperandTy?`), the type its value takes part with. A shift is
computed in the promoted type of the left operand (6.5.7p3).

With a complex kind (docs/AST.md, *Complex arithmetic*), whose complex type
is `T'` and corresponding real type `R`: the operator is `+`, `-`, `*` or
`/`; the left operand has a (real or complex) arithmetic type, and `ct` is
complex exactly when it is; `ct` and the right operand each have type `T'`
or `R`, at least one of them `T'`, the right operand not converted
implicitly from a real type (`isRealToComplexUsual`); `toC` is the usual
arithmetic conversion (so the left operand is not narrowed); the
operation's result has type `T'`, so `fromC` converts from `T'` (not from
`ct`) to the left operand's type, as if by assignment (or to `_Bool`).

With a real kind, the conversions are those of 6.5.16.2p3: `toC` is the
usual arithmetic conversion (the integer promotion of a shift's left
operand, 6.5.7p3), and `fromC` is the conversion as if by assignment. The
one exception is the operation of GCC's atomic fetch builtins on a copy of
an object that is not lock-free (`__atomic_fetch_add`, docs/AST.md,
*Atomic operations*): an operator other than a shift on an integer left
operand, computed in the unsigned version of its promoted type
(`fetchComputeTy?`), to which `toC` converts as if by assignment. -/
def CompoundAssignOK (op : ArithOp) (k : ArithKind) (l r : Expr) (ct : QualType)
    (toC fromC : ConvKind) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ r.cat = .rvalue ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase ∧
  match k.complexOf? with
  | some fk =>
    op.isComplexOp = true ∧ isArithTy Γ.target Γ.prog l.ty.ty = true ∧
      isComplexTy ct.ty = isComplexTy l.ty.ty ∧
      isComplexOperand fk ct.ty = true ∧ isComplexOperand fk r.ty.ty = true ∧
      (ct.ty = .complex fk ∨ r.ty.ty = .complex fk) ∧ isRealToComplexUsual r = false ∧
      toC = .usualArith ∧ ConvPairOK Γ toC l.ty.ty ct.ty ∧
      (fromC = .assign ∨ fromC = .toBool) ∧ ConvPairOK Γ fromC (.complex fk) l.ty.ty
  | none =>
    isRealTy Γ.target Γ.prog l.ty.ty ∧ isRealTy Γ.target Γ.prog r.ty.ty ∧ isPromotedArith Γ.target ct.ty ∧
      arithKindOf Γ.target Γ.prog ct.ty = some k ∧
      (toC = .usualArith ∨ toC = .intPromotion ∨
        (toC = .assign ∧ op.isShift = false ∧ fetchComputeTy? Γ l.ty.ty = some ct.ty)) ∧
      fromC = .assign ∧
      (if op.isShift then isPromotedArith Γ.target r.ty.ty ∧ isIntegerTy Γ.prog r.ty.ty ∧
         NoPendingPromotion Γ r ∧ promotedLvalueTy? Γ l = some ct.ty
       else r.ty.ty.erase = ct.ty.erase) ∧
      (op.needsInteger → isIntegerTy Γ.prog l.ty.ty ∧ isIntegerTy Γ.prog r.ty.ty) ∧
      (ConvPairOK Γ toC l.ty.ty ct.ty ∨
        match bitFieldOperandTy? Γ l with
        | some bt => ConvPairOK Γ toC bt ct.ty
        | none => False) ∧
      ConvPairOK Γ fromC ct.ty l.ty.ty

/-- `p += n`, `p -= n` (6.5.16.2p1, 6.5.6): a pointer lvalue and a promoted
integer rvalue, with the pointee's element size. -/
def PtrCompoundAssignOK (l idx : Expr) (sz : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ idx.cat = .rvalue ∧ isIntegerTy Γ.prog idx.ty.ty ∧
    isPromotedArith Γ.target idx.ty.ty ∧ ptrElemSize Γ.target Γ.prog l.ty.ty = some sz ∧
    T.quals = {} ∧ T.ty.erase = l.ty.ty.erase

/-- The conversion of a pointer sum back to the integer type `A` of `x += p`
(`intPtrAddAssign`, `AtomicRMWOp.intPtrAdd`): `toBool` to `_Bool`,
otherwise `pointerToInt` (6.3.2.3p6). -/
def IntPtrFromOK (fromC : ConvKind) (A : CType) : Prop :=
  (fromC = .toBool ∧ A.erase = .int .bool) ∨ (fromC = .pointerToInt ∧ A.erase ≠ .int .bool)

/-- `x += p` on an integer lvalue and a pointer (a GNU extension, which C11
6.5.16.2p1 does not allow; `intPtrAddAssign`): an integer lvalue, a pointer
rvalue whose element size is `sz`, the index being the lvalue's value, and
the sum converted back to the lvalue's type. -/
def IntPtrAddAssignOK (l q : Expr) (sz : Nat) (fromC : ConvKind) (T : QualType) (cat : ValueCat) :
    Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ isIntegerTy Γ.prog l.ty.ty ∧ q.cat = .rvalue ∧
    ptrElemSize Γ.target Γ.prog q.ty.ty = some sz ∧ IntPtrFromOK fromC l.ty.ty ∧
    T.quals = {} ∧ T.ty.erase = l.ty.ty.erase

/-- `++`/`--` on a real lvalue (6.5.2.4, 6.5.3.1; not a complex one, which
GCC accepts as an extension): computed as `+= 1`,
in the common type of the operand and `int` (for a bit-field with a
promotion by width, of that type and `int`, `bitFieldOperandTy?`, so that
the arithmetic is done at the field's width when GCC does it there). -/
def IncDecOK (l : Expr) (k : ArithKind) (ct : QualType) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ isRealTy Γ.target Γ.prog l.ty.ty ∧
    (match bitFieldOperandTy? Γ l with
      | some bt => commonReal Γ.target Γ.prog bt (.int .int) = some ct.ty
      | none => commonReal Γ.target Γ.prog l.ty.ty (.int .int) = some ct.ty) ∧
    arithKindOf Γ.target Γ.prog ct.ty = some k ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase

/-- `++`/`--` on a pointer lvalue, with the pointee's element size. -/
def PtrIncDecOK (l : Expr) (sz : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ ptrElemSize Γ.target Γ.prog l.ty.ty = some sz ∧
    T.quals = {} ∧ T.ty.erase = l.ty.ty.erase

/-- A pointer type to a variable length array type whose size `elemSize`
computes (its canonical expression, `vlaSizeB`, which a fixed array also
has: the pointee must be a variable length array type). -/
def VMPointeeSize (ty : CType) (elemSize : Expr) : Prop :=
  ∃ q, ty = .pointer q ∧ isVLATy q.ty = true ∧ vlaSizeB Γ.target Γ.prog q.ty elemSize = true

/-- `lhs += n` or `lhs -= n` on a pointer lvalue to a variable length array
type (6.5.16.2p1, p3; `vmPtrCompoundAssign`): as `PtrCompoundAssignOK`,
scaled by `elemSize`, the canonical expression of the pointee's size. -/
def VMPtrCompoundAssignOK (l idx elemSize : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ idx.cat = .rvalue ∧ NoPendingPromotion Γ idx ∧
    isIntegerTy Γ.prog idx.ty.ty ∧ isPromotedArith Γ.target idx.ty.ty ∧ T.quals = {} ∧
    T.ty.erase = l.ty.ty.erase ∧ VMPointeeSize Γ l.ty.ty elemSize

/-- `++`/`--` on a pointer lvalue to a variable length array type
(6.5.2.4, 6.5.3.1; `vmPtrIncDec`): as `PtrIncDecOK`, scaled by `elemSize`,
the canonical expression of the pointee's size. -/
def VMPtrIncDecOK (l elemSize : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ LvalueShapeOK Γ l ∧ T.quals = {} ∧ T.ty.erase = l.ty.ty.erase ∧
    VMPointeeSize Γ l.ty.ty elemSize

/-- The bound of a type name in an expression (`vlaBoundExpr`, 6.7.6.2p5):
as a `vlaBound` statement, the `size_t` object `v` named `b`, set from a
promoted integer size, then `rest`, an rvalue whose type the node has. -/
def VlaBoundExprOK (v : LocalVar) (b : String) (size rest : Expr) (T : QualType) (cat : ValueCat) :
    Prop :=
  cat = .rvalue ∧ rest.cat = .rvalue ∧ T.erase = rest.ty.erase ∧ v.name = b ∧
    v.type.ty = .int Γ.target.sizeT ∧ v.type.quals = {} ∧ BoundSizeOK Γ size

/-- An argument for a parameter of type `P` that is converted into a
transparent union (`ConvKind.toTransparentUnion`, GCC's
`transparent_union`; docs/AST.md, *Transparent unions*), which only a
fixed argument of a prototyped call is: the parameter's (non-atomic) type
is a complete transparent union, the node is an rvalue of its unqualified
type and not a cast, replacing no source conversions (`ReplacedOK`), and
the operand is an rvalue of the type of one of the union's members
(`transparentMemberTy`). Any other argument satisfies it. -/
def TransparentArgOK (a : Expr) (P : QualType) : Prop :=
  match a.node with
  | .conv .toTransparentUnion x fc _ rp =>
    fc = false ∧ rp = [] ∧ Common Γ a.ty a.cat ∧ a.cat = .rvalue ∧ a.ty.quals = {} ∧ x.cat = .rvalue ∧
    a.ty.ty.erase = P.ty.nonAtomic.erase ∧
    match a.ty.ty with
    | .composite c =>
      match Γ.prog.composites[c]? with
      | some C => C.transparentUnion = true ∧ C.complete = true ∧
          ∃ m ∈ C.members.toList, (transparentMemberTy Γ.target Γ.prog m).map CType.erase = some x.ty.ty.erase
      | none => False
    | _ => False
  | _ => True

/-- `__builtin_va_arg_pack()` (`Builtin.vaArgPack`) as the last argument of
a call with `n` other arguments, of the function type `ft`: a `void`
rvalue with no operands, after at least the fixed arguments of a variadic
prototype, in the body of a variadic inline definition only. -/
def VaArgPackOK (ft : FunType) (n : Nat) (pack : Expr) : Prop :=
  pack.cat = .rvalue ∧ pack.ty.ty = .void ∧ Γ.variadic = true ∧ Γ.inlineOnly = true ∧
    ft.prototyped = true ∧ ft.variadic = true ∧ ft.params.length ≤ n ∧
    match pack.node with
    | .builtin .vaArgPack args _ _ => args.size = 0
    | _ => False

/-- Whether the function types `a` and `b` are the same but for typedef
names and the qualifiers of the result and the parameters (which a
compatible redeclaration may add, 6.7.6.3p15). -/
def funTypeSameUnqual (a b : FunType) : Bool :=
  a.ret.ty.erase == b.ret.ty.erase && a.params.map (·.ty.erase) == b.params.map (·.ty.erase) &&
    a.variadic == b.variadic && a.prototyped == b.prototyped

/-- The condition on a call's `generated` flag (`ExprNode.call`, #228), as
a `Bool`, which a consumer may evaluate on its own: a call that is not
generated is unconstrained; a generated one is a direct call
(`Expr.directCallee?`: of the function, or of one declared without a
prototype through the prototype) of one of the generic `libatomic`
helpers (`generatedHelpers`), or of one as the linker renames an internal
symbol (`generatedHelperOf?`), with that helper's type for `size_t` of
kind `sizeT` (`libatomicType`, up to `funTypeSameUnqual`). -/
def generatedCallOK (sizeT : IntKind) (fn : Expr) (ft : FunType) (generated : Bool) : Bool :=
  !generated ||
    match fn.directCallee?.bind generatedHelperOf? with
    | some h =>
      match libatomicType sizeT h with
      | some t => funTypeSameUnqual ft t
      | none => false
    | none => false

/-- `generatedCallOK` for the target's `size_t`. -/
def GeneratedCallOK (fn : Expr) (ft : FunType) (generated : Bool) : Prop :=
  generatedCallOK Γ.target.sizeT fn ft generated = true

/-- A function call (6.5.2.2): the callee is a pointer-to-function rvalue
whose function type is the recorded one; the return type is `void` or a
complete non-array object type, and its non-atomic version is the
(unqualified) result type; every argument is an rvalue of a complete
non-array object type (6.5.2.2p4: it passes a value, so not `void`); for a
prototyped callee, there are as many arguments as parameters (at least as
many when variadic) and each corresponding argument has the parameter's
(non-atomic) type (6.5.2.2p2, p7), and may be converted into it as a
transparent union (`TransparentArgOK`); every other argument
(variadic, or to an unprototyped callee) has a type the default argument
promotions leave unchanged, is not a bit-field read they would change
(6.5.2.2p6, p7), and is not converted into a transparent union. A last
argument `__builtin_va_arg_pack()` is not one of these arguments
(`Expr.passedArgs`; `VaArgPackOK`), and is the only such node. -/
def CallOK (fn : Expr) (args : Array Expr) (ft : FunType) (T : QualType) (cat : ValueCat) : Prop :=
  (∀ a ∈ (Expr.passedArgs args).toList, a.isVaArgPack = false) ∧
  ((Expr.passedArgs args).size = args.size ∨ VaArgPackOK Γ ft (Expr.passedArgs args).size args.back!) ∧
  cat = .rvalue ∧ fn.cat = .rvalue ∧
    fn.ty.ty.erase = (CType.pointer (.mk (.function ft) {} none)).erase ∧
    (ft.ret.ty = .void ∨ (isCompleteObj Γ.target Γ.prog ft.ret.ty ∧ isArrayTy ft.ret.ty = false)) ∧
    T.quals = {} ∧ T.ty.erase = ft.ret.ty.nonAtomic.erase ∧
    (∀ a ∈ (Expr.passedArgs args).toList, a.cat = .rvalue ∧ isCompleteObj Γ.target Γ.prog a.ty.ty ∧
      isArrayTy a.ty.ty = false) ∧
    (ft.prototyped →
      (Expr.passedArgs args).size = ft.params.length ∨ (ft.variadic ∧ (Expr.passedArgs args).size > ft.params.length)) ∧
    (∀ ap ∈ (Expr.passedArgs args).toList.zip (if ft.prototyped then ft.params else []),
      ap.1.ty.ty.erase = ap.2.ty.nonAtomic.erase ∧ TransparentArgOK Γ ap.1 ap.2) ∧
    (∀ a ∈ (Expr.passedArgs args).toList.drop (if ft.prototyped then ft.params.length else 0),
      isDefaultPromoted Γ.target Γ.prog a.ty.ty ∧ NoPendingPromotion Γ a ∧
        a.isTransparentArg = false)

/-- An rvalue of type pointer to the `va_list` structure, entry 0 of the
composite table (docs/AST.md): the decayed `__builtin_va_list`, or a
`va_list` parameter. -/
def isVaPtr (ap : Expr) : Bool :=
  ap.cat = .rvalue &&
  match ap.ty.ty with
  | .pointer q => q.ty = .composite 0
  | _ => false

/-- An unsigned, non-`_Bool` integer type of width `w`. -/
def isUnsignedOfWidth (w : Nat) (ty : CType) : Bool :=
  match intKindOf Γ.prog ty with
  | some k => k ≠ .bool && !Γ.target.isSigned k && Γ.target.intWidth k = w
  | none => false

/-- The arguments of an embedder builtin's call that correspond to its
`common` parameters. -/
def builtinCommonArgs (d : BuiltinDecl) (args : Array Expr) : List Expr :=
  (d.params.toList.zip args.toList).filterMap fun pa =>
    match pa.1 with
    | .common => some pa.2
    | _ => none

/-- A type the usual arithmetic conversions can give (6.3.1.8p1): a real
type they leave unchanged, or a complex type; or a pointer type (the
composite pointer type, 6.5.15p6). -/
def isCommonTy (ty : CType) : Bool :=
  isComplexTy ty || isPointerTy ty || (isRealTy Γ.target Γ.prog ty && commonReal Γ.target Γ.prog ty ty == some ty)

/-- A call of the embedder builtin `d` (`Env.builtins`): one argument for
each parameter (and, when `d` is variadic, any number after them, each of
a type the default argument promotions leave unchanged and not a bit-field
read they would change, 6.5.2.2p6), each of a complete non-array object
type; the argument of a
`typed t` parameter has type `t`, that of a `scalar` one a scalar type, and
the arguments of the `common` ones all have one type `C` (`isCommonTy`: the
elaborator converts them to their usual arithmetic conversions, or to their
composite pointer type). The result has type `t` for `typed t`, and `C` for
`common` (which needs a common parameter); it is unqualified. -/
def embedderOK (d : BuiltinDecl) (args : Array Expr) (T : QualType) : Bool :=
  let common := builtinCommonArgs d args
  (if d.variadic then args.size ≥ d.params.size else args.size == d.params.size) && T.quals == {} &&
  args.all (fun a => isCompleteObj Γ.target Γ.prog a.ty.ty && !isArrayTy a.ty.ty) &&
  (args.toList.drop d.params.size).all (fun a =>
    isDefaultPromoted Γ.target Γ.prog a.ty.ty && decide (NoPendingPromotion Γ a)) &&
  (d.params.toList.zip args.toList).all (fun pa =>
    match pa.1 with
    | .typed t => decide (pa.2.ty.ty.erase = t.toQualType.ty.erase)
    | .scalar => isScalarTy Γ.target Γ.prog pa.2.ty.ty
    | .common => true) &&
  (match common with
   | [] => true
   | c :: cs => isCommonTy Γ c.ty.ty && cs.all fun a => decide (a.ty.ty.erase = c.ty.ty.erase)) &&
  match d.result, common with
  | .typed t, _ => decide (T.ty.erase = t.toQualType.ty.erase)
  | .common, c :: _ => decide (T.ty.erase = c.ty.ty.erase)
  | .common, [] => false

/-- The size operand of `memcpy`: when it converts an integer constant, the
constant has an unqualified integer type (not `nullptr_t`). The constant is
a source literal (C17 6.4.4.1p5, 6.4.4.4p10), a C23 enumeration constant
(6.7.2.2) or a folded constant expression, such as a read of a C23
`constexpr` object or of its bit-field member (of GCC's bit-field type,
`IntKind.bits`) or an `__int128` value; the conversion to `size_t` is
`ConvOK`'s. -/
def MemcpyConstSizeOK (n : Expr) : Prop :=
  match n.node with
  | .conv _ x _ _ _ =>
    match x.node with
    | .intConst _ => x.ty.quals = {} ∧ isIntegerTy Γ.prog x.ty.ty = true
    | _ => True
  | _ => True

/-- The builtins (GCC manual, *Other Builtins*, *Integer Overflow Builtins*;
C11 7.16.1 for the `va_` macros), with fixed operand types:
* `va_start(ap)` in a variadic function, `va_end(ap)`, `va_copy(d, s)`:
  `va_list` pointers (`isVaPtr`), result `void`;
* `unreachable()`, `trap()`: no operands, result `void`;
* `bswap{16,32,64}(x)`: `x` and the result are unsigned of that width, of
  the same type (the operand is converted to the parameter type);
* `clz`, `ctz`, `popcount` at width 32 or 64: an unsigned operand of that
  width, an `int` result;
* `sqrt`: `double` to `double`;
* `fabs(x)`, `toIntegral op (x)`: `x` and the result of the same real
  floating type (`float`, `double` or `long double`);
* `copysign(x, y)`: `x`, `y` and the result of the same real floating type;
* `complex(re, im)`: `re` and `im` of the same real floating type `R`,
  `float` or `double` (not converted); the result `R _Complex`;
* `elementwise op (a, b)`: `a` and `b` of the same real floating type `R`,
  `float` or `double` (not converted); the result `R`;
* `memcpy(d, s, n)`: pointers to `void` and a `size_t`; the result is
  `void *`, unqualified (7.24.2.1p1), and `d` is converted to it. An integer
  constant that `n` converts has an unqualified type that is a standard
  integer type or an enumerated type (6.4.4.1p5, 6.4.4.3p2, C23 6.7.2.2),
  as the elaborator gives it;
* `{add,sub,mul}_overflow(a, b, r)`: integer operands and a pointer to a
  non-`const`, non-`_Bool`, non-enumerated integer type; a `_Bool` result;
* `{add,sub,mul}_overflow_p sg w (a, b, c)`: integer operands, the third
  of a non-`_Bool`, non-enumerated integer type of signedness `sg` and
  width `w`, or the value of a bit-field (of a non-`_Bool` type) of that
  signedness and width; a `_Bool` result;
* `objectSize type dyn (p)`: `type` below 4, `p` a pointer to `void` (not
  evaluated); a `size_t` result;
* `alloca align max (n)`: a `size_t` operand; an unqualified `void *`
  result; `align`, when given, a power of two from 8 to 2^31
  (`Builtin.allocaAlignOK`), and `max` given only with `align`, a value
  of `size_t` (below `2 ^ width`, so that `--emit=c` prints a constant
  of that type);
* `va_arg_pack_len()` in a variadic inline definition only: an `int`
  result (`va_arg_pack()` is never a node of its own: it is only the last
  argument of a call, `CallOK`);
* an embedder builtin: the first of the program's `builtins` with the
  spelling `name`, called as `embedderOK` says.
All operands are rvalues, and so is the result. The spelling `name` is
otherwise free (`__builtin_clzl` and `__builtin_clzll` are both `clz 64` on
LP64). -/
def BuiltinOK (b : Builtin) (args : Array Expr) (name : String) (T : QualType) (cat : ValueCat) :
    Prop :=
  cat = .rvalue ∧ (∀ a ∈ args.toList, a.cat = .rvalue) ∧
  match b, args.toList with
  | .vaStart, [ap] => Γ.variadic = true ∧ isVaPtr ap ∧ T.ty = .void
  | .vaEnd, [ap] => isVaPtr ap ∧ T.ty = .void
  | .vaCopy, [d, s] => isVaPtr d ∧ isVaPtr s ∧ T.ty = .void
  | .unreachable, [] | .trap, [] => T.ty = .void
  | .bswap w, [x] =>
    (w = 16 ∨ w = 32 ∨ w = 64) ∧ isUnsignedOfWidth Γ w x.ty.ty ∧ isUnsignedOfWidth Γ w T.ty ∧
      x.ty.ty = T.ty
  | .clz w, [x] | .ctz w, [x] | .popcount w, [x] =>
    (w = 32 ∨ w = 64) ∧ isUnsignedOfWidth Γ w x.ty.ty ∧ T.ty = .int .int
  | .sqrt, [x] => x.ty.ty = .float .double ∧ T.ty = .float .double
  | .fabs, [x] | .toIntegral _, [x] =>
    match x.ty.ty with
    | .float fk => T.ty = .float fk
    | _ => False
  | .copysign, [x, y] =>
    match x.ty.ty with
    | .float fk => y.ty.ty = .float fk ∧ T.ty = .float fk
    | _ => False
  | .complex, [re, im] =>
    match re.ty.ty with
    | .float fk => (fk = .float ∨ fk = .double) ∧ im.ty.ty = .float fk ∧ T.ty = .complex fk
    | _ => False
  | .elementwise _, [a, b] =>
    match a.ty.ty with
    | .float fk => (fk = .float ∨ fk = .double) ∧ b.ty.ty = .float fk ∧ T.ty = .float fk
    | _ => False
  | .memcpy, [d, s, n] =>
    (match d.ty.ty, s.ty.ty with
     | .pointer a, .pointer b => a.ty = .void ∧ b.ty = .void
     | _, _ => False) ∧
    n.ty.ty = .int Γ.target.sizeT ∧ T.ty.erase = d.ty.ty.erase ∧
    T.quals = {} ∧ T.ty = .pointer (.mk .void {} none) ∧ MemcpyConstSizeOK Γ n
  | .overflow op, [a, b, r] =>
    isIntegerTy Γ.prog a.ty.ty ∧ isIntegerTy Γ.prog b.ty.ty ∧
    (match r.ty.ty with
     | .pointer q => q.quals.const = false ∧ (match q.ty with
       | .int k => k ≠ .bool
       | _ => False)
     | _ => False) ∧
    -- A typed spelling (`__builtin_saddl_overflow`) has its operation and
    -- GCC's fixed operand types, so that the name prints the node.
    (match typedOverflowBuiltin? name with
     | some (op', k) =>
       op' = op ∧ a.ty.ty = .int k ∧ b.ty.ty = .int k ∧
       (match r.ty.ty with
        | .pointer q => q.ty = .int k
        | _ => False)
     | none => True) ∧
    T.ty = .int .bool
  | .overflowP _ sg w, [a, b, c] =>
    isIntegerTy Γ.prog a.ty.ty ∧ isIntegerTy Γ.prog b.ty.ty ∧ isIntegerTy Γ.prog c.ty.ty ∧
    (match bitFieldRead? Γ c with
     | some m =>
       -- GCC's type of the field's values: a `_Bool` or enumerated declared
       -- type when as wide, which is not allowed.
       (match bitFieldOwnTy Γ.target Γ.prog m with
        | some (.int k) => k ≠ .bool
        | _ => False) ∧
       (match m.bitField with
        | some bf => bf.signed = sg ∧ bf.width = w
        | none => False)
     | none =>
       match c.ty.ty with
       | .int k => k ≠ .bool ∧ Γ.target.isSigned k = sg ∧ Γ.target.intWidth k = w
       | _ => False) ∧
    T.ty = .int .bool
  | .objectSize ty _, [q] =>
    ty < 4 ∧
    -- GCC's parameter type, `const void *`.
    q.ty.ty = .pointer (.mk .void { const := true } none) ∧
    T.ty = .int Γ.target.sizeT
  | .vaArgPackLen, [] => Γ.variadic = true ∧ Γ.inlineOnly = true ∧ T.ty = .int .int
  | .alloca a m, [n] =>
    n.ty.ty = .int Γ.target.sizeT ∧ T.quals = {} ∧ T.ty = .pointer (.mk .void {} none) ∧
    (match a with
     | some a => Builtin.allocaAlignOK a = true
     | none => m = none) ∧
    (match m with
     | some m => m < 2 ^ Γ.target.intWidth Γ.target.sizeT
     | none => True)
  | .embedder, _ =>
    match Γ.prog.builtins.find? (·.name == name) with
    | some d => embedderOK Γ d args T = true
    | none => False
  | _, _ => False

/-- A constant `sizeof` (6.5.3.4p2, p5): a `size_t` rvalue whose value,
representable in `size_t`, is the size of the operand type `A`
(`sizeofValue`: not incomplete, not a variable length array), whose
composites and enums exist and which reads no hidden bound (a variably
modified operand has `[*]` bounds). -/
def SizeofOK (A : QualType) (v : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ T.ty = .int Γ.target.sizeT ∧ qtyOK Γ.target Γ.prog A = true ∧ typeBounds A.ty = [] ∧
    sizeofValue Γ.target Γ.prog A.ty = some v ∧ Representable Γ.target Γ.target.sizeT v

/-- `_Alignof` (6.5.3.4p3, p5): a `size_t` rvalue whose value is the
alignment of the operand type `A` (`alignofValue`), whose composites and
enums exist and which reads no hidden bound. -/
def AlignofOK (A : QualType) (v : Nat) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ T.ty = .int Γ.target.sizeT ∧ qtyOK Γ.target Γ.prog A = true ∧ typeBounds A.ty = [] ∧
    alignofValue Γ.target Γ.prog A = some v ∧ Representable Γ.target Γ.target.sizeT v

/-- `sizeof` of a variable length array type `A` (6.5.3.4p2): a `size_t`
rvalue computed by the canonical expression of `A`'s size (`vlaSizeB`);
the hidden bounds `A` reads are objects in scope. -/
def VlaSizeofOK (A : QualType) (sz : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ T.ty = .int Γ.target.sizeT ∧ qtyOK Γ.target Γ.prog A = true ∧
    (∀ b ∈ typeBounds A.ty, b ∈ Γ.scope) ∧
    isVLATy A.ty = true ∧ vlaSizeB Γ.target Γ.prog A.ty sz = true

/-- `va_arg(ap, T)` (7.16.1.1): `ap` is a `va_list` pointer and `T` a
complete non-array object type. -/
def VaArgOK (ap : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ isVaPtr ap ∧ isCompleteObj Γ.target Γ.prog T.ty ∧ isArrayTy T.ty = false

/-! ### Atomic operations (C11 7.17; GCC manual, *__atomic Builtins*) -/

mutual
/-- Whether the lvalue `x` may be less aligned than its type: it is reached
through a member whose alignment in its composite is less than its type's
(a member of a packed structure, GCC manual, *Common Type Attributes*), by
member selection, subscripting, `*&` or a part of a complex lvalue. With no
fuel left, it may be. -/
def underAligned (t : Target) (p : Program) : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, .mk (.member x c i) _ _ _ =>
    (match memberOf p c i with
     | some (_, m) =>
       match alignOfTy t p m.type.ty with
       | some a => decide (m.align < a)
       | none => true
     | none => true) || underAligned t p n x
  | n + 1, .mk (.deref q _) _ _ _ => ptrUnderAligned t p n q
  | n + 1, .mk (.complexPart _ x) _ _ _ => underAligned t p n x
  | _ + 1, _ => false
/-- `underAligned` for the object a pointer points to: through `&`, array
decay, pointer conversion and pointer arithmetic. -/
def ptrUnderAligned (t : Target) (p : Program) : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, .mk (.addrOf x) _ _ _ | n + 1, .mk (.conv .arrayDecay x _ _ _) _ _ _ => underAligned t p n x
  | n + 1, .mk (.conv .pointerToPointer q _ _ _) _ _ _ | n + 1, .mk (.ptrAdd q _ _ _) _ _ _ =>
    ptrUnderAligned t p n q
  | _ + 1, _ => false
end

/-- Whether a local is an explicit register variable (`LocalVar.asmRegister`). -/
def isRegVar (n : String) : Bool := (Γ.vars.find? (·.name == n)).any (·.asmRegister.isSome)

/-- Whether an expression is an explicit register variable. -/
def isRegVarExpr : Expr → Bool
  | .mk (.var (.local n)) _ _ _ => isRegVar Γ n
  | _ => false

/-- The object operand of an atomic operation: an lvalue, not a bit-field,
of a complete non-array object type, atomic or not, whose size and
alignment make it lock-free on the target (`Target.isLockFreeObj`; other
objects are accessed through the generic `libatomic` functions, by calls),
and which is not reached through an under-aligned member
(`underAligned`), so that it has its type's alignment; not an explicit
register variable, whose address the builtins take. -/
def AtomicObjOK (x : Expr) : Prop :=
  x.cat = .lvalue ∧ x.isBitFieldB = false ∧ isRegVarExpr Γ x = false ∧ isArrayTy x.ty.ty = false ∧
  underAligned Γ.target Γ.prog 64 x = false ∧
  match sizeOfTy Γ.target Γ.prog x.ty.ty, alignOfTy Γ.target Γ.prog x.ty.ty with
  | some s, some a => Γ.target.isLockFreeObj s a = true
  | _, _ => False

/-- An atomic load: of a lock-free object, with a load order; an
unqualified rvalue of the object's non-atomic type. -/
def AtomicLoadOK (x : Expr) (o : MemOrder) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ AtomicObjOK Γ x ∧ o.isLoadOrder = true ∧ T.quals = {} ∧
    T.ty.erase = x.ty.ty.nonAtomic.erase

/-- The value operand of a buffer form (`buffer`) of an atomic store,
exchange or compare-exchange: the lvalue conversion of a buffer (not a
bit-field, nor an explicit register variable, whose address the generic
builtin takes), whose bytes the operation copies. -/
def bufferOperandB (v : Expr) : Bool :=
  match v.node with
  | .conv .lvalue x _ _ _ => !x.isBitFieldB && !isRegVarExpr Γ x
  | _ => false

/-- An atomic store of an rvalue of the object's non-atomic type, with a
store order; the result is `void`, or the stored value. In the buffer form,
the value is the lvalue conversion of a buffer (`bufferOperandB`). -/
def AtomicStoreOK (x v : Expr) (o : MemOrder) (buf : Bool) (T : QualType) (cat : ValueCat) : Prop :=
  (buf = true → bufferOperandB Γ v = true) ∧
  cat = .rvalue ∧ AtomicObjOK Γ x ∧ o.isStoreOrder = true ∧ v.cat = .rvalue ∧
    v.ty.ty.erase = x.ty.ty.nonAtomic.erase ∧ T.quals = {} ∧
    (T.ty = .void ∨ T.ty.erase = x.ty.ty.nonAtomic.erase)

/-- An atomic exchange: any order; the stored value and the result have the
object's non-atomic type. -/
def AtomicExchangeOK (x v : Expr) (buf : Bool) (T : QualType) (cat : ValueCat) : Prop :=
  (buf = true → bufferOperandB Γ v = true) ∧
  cat = .rvalue ∧ AtomicObjOK Γ x ∧ v.cat = .rvalue ∧ v.ty.ty.erase = x.ty.ty.nonAtomic.erase ∧
    T.quals = {} ∧ T.ty.erase = x.ty.ty.nonAtomic.erase

/-- The operation of an atomic read-modify-write on an object of
non-atomic type `A` with operand `v`, as compound assignment on `A`
(6.5.16.2, see `CompoundAssignOK`; a shift is computed in the promoted
type of `A`, 6.5.7p3; complex arithmetic as a complex compound
assignment computes it), as GCC's nand on integers, or as pointer
arithmetic on a pointer, scaled by the pointee's size or by 1, or as
`x += p` on an integer and a pointer (`IntPtrAddAssignOK`). -/
def RMWOpOK (op : AtomicRMWOp) (A : CType) (v : Expr) : Prop :=
  match op with
  | .arith o k ct toC fromC _ =>
    match k.complexOf? with
    | some fk =>
      -- Complex arithmetic, as in `CompoundAssignOK`: the result, complex,
      -- converts back to `A`.
      o.isComplexOp = true ∧ isArithTy Γ.target Γ.prog A = true ∧ isComplexTy ct.ty = isComplexTy A ∧
        isComplexOperand fk ct.ty = true ∧ isComplexOperand fk v.ty.ty = true ∧
        (ct.ty = .complex fk ∨ v.ty.ty = .complex fk) ∧ isRealToComplexUsual v = false ∧
        toC = .usualArith ∧ ConvPairOK Γ toC A ct.ty ∧
        (fromC = .assign ∨ fromC = .toBool) ∧ ConvPairOK Γ fromC (.complex fk) A
    | none =>
    isRealTy Γ.target Γ.prog A ∧ isRealTy Γ.target Γ.prog v.ty.ty ∧ isPromotedArith Γ.target ct.ty ∧
      arithKindOf Γ.target Γ.prog ct.ty = some k ∧
      (if o.isShift then isPromotedArith Γ.target v.ty.ty ∧ isIntegerTy Γ.prog v.ty.ty ∧
         (intKindOf Γ.prog A).map (fun k => CType.int (promoteKind Γ.target k)) = some ct.ty
       else v.ty.ty.erase = ct.ty.erase) ∧
      (o.needsInteger → isIntegerTy Γ.prog A ∧ isIntegerTy Γ.prog v.ty.ty) ∧
      ConvPairOK Γ toC A ct.ty ∧ ConvPairOK Γ fromC ct.ty A
  | .nand k ct toC fromC =>
    isIntegerTy Γ.prog A ∧ isIntegerTy Γ.prog ct.ty ∧ isPromotedArith Γ.target ct.ty ∧
      arithKindOf Γ.target Γ.prog ct.ty = some k ∧ v.ty.ty.erase = ct.ty.erase ∧
      ConvPairOK Γ toC A ct.ty ∧ ConvPairOK Γ fromC ct.ty A
  | .ptrAdd sz _ _ =>
    (ptrElemSize Γ.target Γ.prog A = some sz ∨ (isPointerTy A ∧ sz = 1)) ∧
      isIntegerTy Γ.prog v.ty.ty ∧ isPromotedArith Γ.target v.ty.ty
  | .intPtrAdd sz fromC =>
    isIntegerTy Γ.prog A ∧ ptrElemSize Γ.target Γ.prog v.ty.ty = some sz ∧ IntPtrFromOK fromC A

/-- An atomic read-modify-write: any order; an rvalue operand; the result
(old or new value) has the object's non-atomic type. -/
def AtomicRMWOK (op : AtomicRMWOp) (x v : Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧ AtomicObjOK Γ x ∧ v.cat = .rvalue ∧ RMWOpOK Γ op x.ty.ty.nonAtomic v ∧
    T.quals = {} ∧ T.ty.erase = x.ty.ty.nonAtomic.erase

/-- An atomic compare-exchange (7.17.7.4): `expected` is an lvalue (not a
bit-field) of the object's non-atomic type, which the failure case writes;
`desired` an rvalue of that type; the failure order is not `release` or
`acq_rel` and no stronger than the success order (7.17.7.4p2); a `_Bool`
result. The form that also writes `expected` on success (`writeBack`,
`__sync_val_compare_and_swap`) is not a buffer form, its object has
integer or pointer type and its orders are `seq_cst`, as that builtin's
are (`--emit=c` prints it with that builtin). -/
def AtomicCmpxchgOK (x e d : Expr) (s f : MemOrder) (buf wb : Bool) (T : QualType) (cat : ValueCat) : Prop :=
  (buf = true → bufferOperandB Γ d = true) ∧
  (wb = true → buf = false ∧ (isIntegerTy Γ.prog x.ty.ty.nonAtomic ∨ isPointerTy x.ty.ty.nonAtomic) ∧
    s = .seqCst ∧ f = .seqCst) ∧
  cat = .rvalue ∧ AtomicObjOK Γ x ∧ e.cat = .lvalue ∧ e.isBitFieldB = false ∧ isRegVarExpr Γ e = false ∧
    e.ty.ty.erase = x.ty.ty.nonAtomic.erase ∧ d.cat = .rvalue ∧
    d.ty.ty.erase = x.ty.ty.nonAtomic.erase ∧ f ≠ .release ∧ f ≠ .acqRel ∧ f.rank ≤ s.rank ∧
    T.ty = .int .bool

/-- A fence (7.17.4): any order; a `void` rvalue. -/
def FenceOK (T : QualType) (cat : ValueCat) : Prop := cat = .rvalue ∧ T.ty = .void

/-- The value of a GNU statement expression: the last expression statement's
value, an rvalue, or `void` when there is none. -/
def StmtExprValueOK (value : Option Expr) (T : QualType) (cat : ValueCat) : Prop :=
  cat = .rvalue ∧
  match value with
  | some v => v.cat = .rvalue ∧ T.ty.erase = v.ty.ty.erase
  | none => T.ty = .void

/-- The labels of a statement expression are distinct from each other and
from the labels already visible (6.8.1p3: label names are unique in a
function). -/
def LabelsFreshOK (body : Array Stmt) : Prop :=
  ((labelsOf Γ.vmLive body.toList).map Prod.fst ++ Γ.labels.map Prod.fst).Nodup

/-- The type of the subobject at the end of a path (6.7.9p17–20): array
elements by index, below a fixed length; members of complete structures and
unions by index, also of atomic ones (their initialisation is not an atomic
operation, 7.17.2.1p2), other than zero-width bit-fields. -/
def pathType (p : Program) : CType → List SubobjectStep → Option CType
  | ty, [] => some ty
  | ty, .element i :: rest =>
    match ty with
    | .array e (.fixed n) => if i < n then pathType p e.ty rest else none
    | _ => none
  | ty, .member c i :: rest =>
    match ty.nonAtomic with
    | .composite c' =>
      if c' = c then
        match memberOf p c i with
        | some (C, m) => if C.complete && m.designates then pathType p m.type.ty rest else none
        | none => none
      else none
    | _ => none

/-- `store path v` into an object of type `O`: the path resolves, and `v` is
an rvalue of the subobject's (non-atomic) type, which is a complete
non-array object type. Initialising an atomic object is not an atomic
operation (7.17.2.1p2). -/
def StoreOK (O : CType) (path : Array SubobjectStep) (v : Expr) : Prop :=
  match pathType Γ.prog O path.toList with
  | some S => v.cat = .rvalue ∧ v.ty.ty.erase = S.nonAtomic.erase ∧ isArrayTy S = false ∧
      isCompleteObj Γ.target Γ.prog S
  | none => False

/-- `string path units count` (6.7.9p14): the path resolves to an array of
fixed length `n` of a string element kind (`isStringElemKind`), whose width
every code unit fits, and `count` is at most `n` and at most the number of
code units. -/
def StringStepOK (O : CType) (path : Array SubobjectStep) (units : Array Nat) (count : Nat) : Prop :=
  match pathType Γ.prog O path.toList with
  | some (.array e (.fixed n)) =>
    match intKindOf Γ.prog e.ty with
    | some k => isStringElemKind Γ.target k = true ∧ unitsFit Γ.target k units = true ∧
        count ≤ n ∧ count ≤ units.size
    | none => False
  | _ => False

/-- The condition of `if`, `while`, `do`, `for` (6.8.4.1p1, 6.8.5p2): a
scalar rvalue. -/
def CondExprOK (c : Expr) : Prop := c.cat = .rvalue ∧ isScalarTy Γ.target Γ.prog c.ty.ty

/-- The controlling expression of a `switch` (6.8.4.2p1, p5) has a promoted
integer type; this is its kind. -/
def switchKindOf (t : Target) : CType → Option IntKind
  | .int k => if promoteKind t k = k then some k else none
  | _ => none

/-! ### Inline assembly

GNU `asm` statements (GCC manual, *Extended Asm*, *Constraints*), for the
documented subset of constraints (`LeanCFrontend.Asm`, PLAN.md, *Statements*). -/

/-- A place the target has: a register class of the target, or memory, an
immediate or a matching constraint. -/
def asmPlaceOn (pl : AsmPlace) : Bool :=
  match pl with
  | .reg cls => Γ.target.asm.hasClass cls
  | _ => true

/-- The type of an operand in a register: a scalar of at most the target's
register size. -/
def AsmRegTyOK (ty : CType) : Prop :=
  isScalarTy Γ.target Γ.prog ty = true ∧ (sizeOfTy Γ.target Γ.prog ty).any (· ≤ Γ.target.asm.regOperandSize) = true

instance : Decidable (AsmRegTyOK Γ ty) := by unfold AsmRegTyOK; infer_instance

/-- The explicit register variable (`LocalVar.asmRegister`), with its
register, that an `asm` operand is: an output that is the variable, or an
input that is its value (`AsmPinOperand.var`). -/
def asmPinOf (x : Expr) : Option (String × String) :=
  let n? := match x.node with
    | .var (.local n) => some n
    | .conv .lvalue y _ _ _ =>
      match y.node with
      | .var (.local n) => some n
      | _ => none
    | _ => none
  n?.bind fun n => (Γ.vars.find? (·.name == n)).bind fun v => v.asmRegister.map (n, ·)

/-- Whether an `asm` operand names an explicit register variable without
being it (`AsmPinOperand.mentions`). -/
def asmMentionsOf (x : Expr) : Bool :=
  (asmPinOf Γ x).isNone && x.namesLocal (isRegVar Γ)

/-- The operands of an `asm` statement as `AsmTarget.pinProblem` takes them. -/
def asmPinOutputs (a : AsmInfo) (outs : Array Expr) : List (AsmOutputMode × AsmPinOperand) :=
  (a.outputs.toList.zip outs.toList).map fun ox =>
    (ox.1.mode, { constraint := ox.1.constraint, var := asmPinOf Γ ox.2, mentions := asmMentionsOf Γ ox.2 })

def asmPinInputs (a : AsmInfo) (ins : Array Expr) : List AsmPinOperand :=
  (a.inputs.toList.zip ins.toList).map fun ix =>
    { constraint := ix.1.constraint, var := asmPinOf Γ ix.2, mentions := asmMentionsOf Γ ix.2 }

/-- An operand in memory: an lvalue designating an object (of any object
type, an array or incomplete one included: GNU `m` names the storage), not
a bit-field (it has no address) and not atomic. -/
def asmMemOperand (x : Expr) : Bool :=
  x.cat == .lvalue && !isFunctionTy x.ty.ty && !x.isBitFieldB && !x.ty.ty.isAtomic

/-- An aggregate (structure, union or array) type of a known size other
than 1, 2, 4, 8 and 16 bytes: an operand of this type whose constraint
allows memory is in memory, even where it allows a register (GCC has no
register for it). -/
def asmMemAggregate (ty : CType) : Bool :=
  (match ty with
   | .composite _ | .array .. => true
   | _ => false) &&
  (sizeOfTy Γ.target Γ.prog ty).any fun n => !([1, 2, 4, 8, 16].contains n)

/-- An output operand: an lvalue that is not atomic (the absence of `const`
is a separate premise); a constraint of registers of the target and memory;
an operand that may be in a register is a modifiable lvalue of a register
type, unless it is write-only, the constraint allows memory and it is an
aggregate in memory (`asmMemAggregate`); one that may be in memory is not a
bit-field. -/
def AsmOutputOK (o : AsmOutput) (x : Expr) : Prop :=
  x.cat = .lvalue ∧ isFunctionTy x.ty.ty = false ∧ x.ty.ty.isAtomic = false ∧ o.constraint.places ≠ [] ∧
    (∀ pl ∈ o.constraint.places, asmPlaceOn Γ pl = true ∧ (pl.isReg = true ∨ pl = .mem)) ∧
    (o.constraint.hasReg = true →
      (LvalueShapeOK Γ x ∧ AsmRegTyOK Γ x.ty.ty) ∨
        (o.mode = .write ∧ o.constraint.hasMem = true ∧ asmMemAggregate Γ x.ty.ty = true)) ∧
    (o.constraint.hasMem = true → x.isBitFieldB = false)

instance : Decidable (AsmOutputOK Γ o x) := by unfold AsmOutputOK LvalueShapeOK; infer_instance

/-- The output a matching constraint names: one of `0`–`9`, a write-only
(`=`) output (GCC rejects a read-write one) that may be in a register. -/
def asmMatchedOK (outs : Array AsmOutput) (n : Nat) : Bool :=
  n < 10 &&
  match outs[n]? with
  | some o => o.mode == .write && o.constraint.hasReg
  | none => false

def _root_.LeanCFrontend.Ast.Expr.isIntConstB (x : Expr) : Bool :=
  match x.node with
  | .intConst _ => true
  | _ => false

/-- A symbolic immediate, where the target has them
(`AsmTarget.symbolicImm`): a pointer constant (`ptrVal`) that is not the
address of a thread-local object, or one converted to an integer of
pointer size; a constant whose value reads no object (not even a `const`
one, whose value a `volatile` one need not keep). -/
def asmSymbolicImm (x : Expr) : Bool :=
  let ok (y : Expr) : Bool :=
    match ptrVal Γ.target Γ.prog false addrFuel y with
    | some (.addr s _) => (Γ.prog.globals.find? (·.symbol == s)).all (!·.threadLocal)
    | some (.int _) => true
    | some (.label ..) | none => false
  Γ.target.asm.symbolicImm &&
  match x.ty.ty, x.node with
  | .pointer _, _ => ok x
  | _, .conv .pointerToInt y _ _ _ =>
    isIntegerTy Γ.prog x.ty.ty && sizeOfTy Γ.target Γ.prog x.ty.ty == some Γ.target.pointer.size && ok y
  | _, _ => false

/-- An input operand, which is never early-clobbered:
* a matching constraint names an output as `asmMatchedOK` says, and the
  operand is an rvalue of a register type;
* otherwise the places are the target's, and a memory-only constraint takes
  a memory operand (`asmMemOperand`); a constraint allowing memory and a
  register may take a memory operand that is not an array (GCC passes an
  array's address); any other operand is an rvalue of a register type, and
  an integer constant or a symbolic immediate (`asmSymbolicImm`) if the
  constraint allows no register (a symbolic one only for `i`, not `n`). -/
def AsmInputOK (outs : Array AsmOutput) (i : AsmInput) (x : Expr) : Prop :=
  i.constraint.earlyClobber = false ∧ i.constraint.places ≠ [] ∧
  match i.constraint.matching? with
  | some n => asmMatchedOK outs n = true ∧ x.cat = .rvalue ∧ AsmRegTyOK Γ x.ty.ty
  | none =>
    (∀ pl ∈ i.constraint.places, asmPlaceOn Γ pl = true ∧ pl.isMatching = false) ∧
    if i.constraint.hasMem && !i.constraint.hasReg then
      asmMemOperand x = true
    else if i.constraint.hasMem && x.cat == .lvalue then
      asmMemOperand x = true ∧ isArrayTy x.ty.ty = false
    else
      x.cat = .rvalue ∧ AsmRegTyOK Γ x.ty.ty ∧
        (i.constraint.hasReg = false →
          (isIntegerTy Γ.prog x.ty.ty = true ∧ x.isIntConstB = true) ∨
            (i.constraint.places.contains .imm = true ∧ asmSymbolicImm Γ x = true))

instance : Decidable (AsmInputOK Γ outs i x) := by
  unfold AsmInputOK; split <;> infer_instance

/-- A clobber: `memory`, `cc`, or a register name of the target. -/
def asmClobberOK (c : String) : Bool :=
  c == "memory" || c == "cc" || (Γ.target.asm.clobberRegs.lookup c).isSome

/-- `AsmInfo.percentClobbers`: increasing indices of clobbers. -/
def percentClobbersOK (a : AsmInfo) : Bool :=
  let rec go (prev : Nat) : List Nat → Bool
    | [] => true
    | i :: is => decide (prev ≤ i) && decide (i < a.clobbers.size) && go (i + 1) is
  go 0 a.percentClobbers.toList

/-- The bytes of a template that is not UTF-8, as `AsmInfo.bytes` says:
not UTF-8, and decoded to the template. -/
def asmBytesOK (template : String) : Option (Array UInt8) → Bool
  | some bs => (String.fromUTF8? ⟨bs⟩).isNone && String.fromUTF8Lossy ⟨bs⟩ == template
  | none => true

/-- An `asm` statement: one expression per operand; a basic `asm` has no
operands or clobbers; a basic `asm`, or one without outputs, is volatile;
at most 30 operands (a read-write output counting twice), with distinct
names; the references of an extended template name operands, or are the
target's punctuation operands; the operands as above, with no two inputs
matching the same output, and an output an input matches of a register
type; the clobbers as above, leaving every output that may be in a register
some register, and every input too, unless it may be an immediate and is
an integer constant, or may be an `i` immediate and is a symbolic one, a
pointer without pointer arithmetic (`Expr.plainAddress`); and the explicit
register variables among the operands as `AsmTarget.pinProblem` says. -/
def AsmOK (a : AsmInfo) (outs ins : Array Expr) : Prop :=
  asmBytesOK a.template a.bytes = true ∧ percentClobbersOK a = true ∧
  outs.size = a.outputs.size ∧ ins.size = a.inputs.size ∧
    (a.basic = true → a.outputs.size = 0 ∧ a.inputs.size = 0 ∧ a.clobbers.size = 0) ∧
    ((a.basic = true ∨ a.outputs.size = 0) → a.volatile = true) ∧
    a.weight ≤ 30 ∧ a.operandNames.Nodup ∧
    (a.basic = false → ∀ r ∈ asmTemplateRefs a.template,
      a.refOK r = true ∨ ∃ c ∈ Γ.target.asm.punctuation, r = .punct c) ∧
    (∀ ox ∈ a.outputs.toList.zip outs.toList, AsmOutputOK Γ ox.1 ox.2) ∧
    (∀ ix ∈ a.inputs.toList.zip ins.toList, AsmInputOK Γ a.outputs ix.1 ix.2) ∧
    a.matchedOutputs.Nodup ∧
    (∀ m ∈ a.matchedOutputs, ∀ x ∈ outs[m]?, AsmRegTyOK Γ x.ty.ty) ∧
    (∀ c ∈ a.clobbers.toList, asmClobberOK Γ c = true) ∧
    Γ.target.asm.pinProblem (asmPinOutputs Γ a outs) (asmPinInputs Γ a ins) a.clobbers.toList = none ∧
    (∀ o ∈ a.outputs.toList, Γ.target.asm.regsClobbered a.clobbers.toList o.constraint = false) ∧
    ∀ ix ∈ a.inputs.toList.zip ins.toList, Γ.target.asm.regsClobbered a.clobbers.toList ix.1.constraint = true →
      (ix.1.constraint.hasImm = true ∧ isIntegerTy Γ.prog ix.2.ty.ty = true ∧ ix.2.isIntConstB = true) ∨
        (ix.1.constraint.places.contains .imm = true ∧ isPointerTy ix.2.ty.ty = true ∧
          asmSymbolicImm Γ ix.2 = true ∧ ix.2.plainAddress = true)

instance : Decidable (AsmOK Γ a outs ins) := by unfold AsmOK; infer_instance

end

/-! ## The judgements -/

/-- The jumps (6.8.6.1–6.8.6.4). -/
def _root_.LeanCFrontend.Ast.Stmt.isJump : Stmt → Bool
  | .goto _ | .break | .continue | .ret _ => true
  | _ => false

mutual

/-- Well-typed expressions. -/
inductive ExprWT : Env → Expr → Prop
  /-- An automatic object in scope, by its unique name (6.5.1p2), of its
  type, or, for an array of unknown size in the initialiser that completes
  it, of that incomplete type (`QualType.incompleteView`). -/
  | varLocal : Common Γ T cat → cat = .lvalue → (n ∈ Γ.scope ∨ (n, true) ∈ Γ.vmLive) →
      v ∈ Γ.vars → v.name = n →
      (T.erase = v.type.erase ∨ v.type.incompleteView.map QualType.erase = some T.erase) →
      ExprWT Γ (.mk (.var (.local n)) T cat loc)
  /-- An object with static or thread storage duration, by symbol, through
  the entry's own name (`name` none). Its type is the one declared where it is referred to, which is compatible
  with the object's final (composite) type (6.2.7p2, p4). -/
  | varGlobal : Common Γ T cat → cat = .lvalue → g ∈ Γ.prog.globals.toList → g.symbol = s →
      T.quals = g.type.quals → Compatible Γ.target Γ.prog T.ty g.type.ty →
      ExprWT Γ (.mk (.var (.global s)) T cat loc)
  /-- A function designator, by symbol (6.5.1p2), through the entry's own
  name, of a function type compatible with the function's final (composite) type (6.2.7p2, p4). -/
  | varFunction : Common Γ T cat → cat = .lvalue → f ∈ Γ.prog.functions.toList →
      f.symbol = s → T.quals = {} → Compatible Γ.target Γ.prog T.ty (.function f.type) →
      ExprWT Γ (.mk (.var (.global s)) T cat loc)
  /-- An object through another C name `n` of its symbol
  (`Program.sharedGlobals`, decision 39): the symbol is an object's, and
  the type is compatible with that name's own type. -/
  | varSharedGlobal : Common Γ T cat → cat = .lvalue → g ∈ Γ.prog.sharedGlobals.toList → g.name = n →
      g.symbol = s → (∃ o ∈ Γ.prog.globals.toList, o.symbol = s) →
      T.quals = g.type.quals → Compatible Γ.target Γ.prog T.ty g.type.ty →
      ExprWT Γ (.mk (.var (.global s (some n))) T cat loc)
  /-- A function designator through another C name `n` of its symbol
  (`Program.sharedFunctions`), of a type compatible with that name's. -/
  | varSharedFunction : Common Γ T cat → cat = .lvalue → f ∈ Γ.prog.sharedFunctions.toList →
      f.name = n → f.symbol = s → (∃ o ∈ Γ.prog.functions.toList, o.symbol = s) → T.quals = {} →
      Compatible Γ.target Γ.prog T.ty (.function f.type) →
      ExprWT Γ (.mk (.var (.global s (some n))) T cat loc)
  | intConst : Common Γ T cat → IntConstOK Γ v T cat → ExprWT Γ (.mk (.intConst v) T cat loc)
  /-- A constant `sizeof` (6.5.3.4p2), with or without the marker of an
  erased size expression (`erasedVM`), which records only what the operand
  as written had. -/
  | sizeofType : Common Γ T cat → SizeofOK Γ A v T cat → ExprWT Γ (.mk (.sizeofType A v m) T cat loc)
  /-- `_Alignof` (6.5.3.4p3), with or without the marker (as `sizeofType`). -/
  | alignofType : Common Γ T cat → AlignofOK Γ A v T cat →
      ExprWT Γ (.mk (.alignofType A v m) T cat loc)
  /-- `sizeof` of a variable length array type (6.5.3.4p2). -/
  | vlaSizeof : Common Γ T cat → VlaSizeofOK Γ A sz T cat → ExprWT Γ sz →
      ExprWT Γ (.mk (.vlaSizeof A sz) T cat loc)
  | floatConst : Common Γ T cat → FloatConstOK Γ bits T cat →
      ExprWT Γ (.mk (.floatConst bits) T cat loc)
  | complexConst : Common Γ T cat → ComplexConstOK re im T cat →
      ExprWT Γ (.mk (.complexConst re im) T cat loc)
  /-- A string literal: an lvalue of its array object's type (6.4.5p6), or
  of that type with `const` elements (`__func__`, see `StringTypeOK`). -/
  | stringLit : Common Γ T cat → cat = .lvalue → sd ∈ Γ.prog.strings.toList → sd.symbol = s →
      StringTypeOK sd T → ExprWT Γ (.mk (.stringLit s) T cat loc)
  | conv : Common Γ T cat → cat = .rvalue → ConvOK Γ k x T → CastFlagOK Γ k fc x T → ReplacedOK Γ k rp →
      ExprWT Γ x → ExprWT Γ (.mk (.conv k x fc fe rp) T cat loc)
  | unary : Common Γ T cat → UnaryOK Γ op k x T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.unary op k x) T cat loc)
  | logNot : Common Γ T cat → LogNotOK Γ x T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.logNot x) T cat loc)
  | arith : Common Γ T cat → ArithOK Γ op k l r T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.arith op k l r fe) T cat loc)
  | cmp : Common Γ T cat → CmpOK Γ op k l r T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.cmp op k l r fe) T cat loc)
  | ptrAdd : Common Γ T cat → PtrAddOK Γ ptr idx sz T cat → ExprWT Γ ptr → ExprWT Γ idx →
      ExprWT Γ (.mk (.ptrAdd ptr idx sz sub) T cat loc)
  | ptrDiff : Common Γ T cat → PtrDiffOK Γ l r sz T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.ptrDiff l r sz) T cat loc)
  | vmPtrAdd : Common Γ T cat → VMPtrAddOK Γ ptr idx sz T cat → ExprWT Γ ptr → ExprWT Γ idx →
      ExprWT Γ sz → ExprWT Γ (.mk (.vmPtrAdd ptr idx sz sub) T cat loc)
  | vmPtrDiff : Common Γ T cat → VMPtrDiffOK Γ l r sz T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ sz → ExprWT Γ (.mk (.vmPtrDiff l r sz) T cat loc)
  | logAnd : Common Γ T cat → LogicOK Γ l r T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.logAnd l r) T cat loc)
  | logOr : Common Γ T cat → LogicOK Γ l r T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.logOr l r) T cat loc)
  | cond : Common Γ T cat → CondOK Γ c a b T cat → ExprWT Γ c → ExprWT Γ a → ExprWT Γ b →
      ExprWT Γ (.mk (.cond c a b) T cat loc)
  | comma : Common Γ T cat → CommaOK l r T cat → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.comma l r) T cat loc)
  | deref : Common Γ T cat → DerefOK x sub T cat → ExprWT Γ x → ExprWT Γ (.mk (.deref x sub) T cat loc)
  /-- The operand is not an explicit register variable (6.5.3.2p1: not
  declared `register`; the AST records only these). -/
  | addrOf : Common Γ T cat → AddrOfOK x T cat → isRegVarExpr Γ x = false →
      ExprWT Γ x → ExprWT Γ (.mk (.addrOf x) T cat loc)
  /-- GNU `&&label` (GCC manual, *Labels as Values*). -/
  | labelAddr : Common Γ T cat → LabelAddrOK Γ f l T cat → ExprWT Γ (.mk (.labelAddr f l) T cat loc)
  | member : Common Γ T cat → MemberOK Γ false x c i T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.member x c i) T cat loc)
  | bitField : Common Γ T cat → MemberOK Γ true x c i T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.bitField x c i) T cat loc)
  /-- GNU `__real__`/`__imag__` of a complex operand. -/
  | complexPart : Common Γ T cat → ComplexPartOK x T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.complexPart im x) T cat loc)
  /-- Simple assignment to a modifiable lvalue (6.5.16p2). -/
  | assign : Common Γ T cat → AssignOK Γ l r T cat → ¬ ConstWithin Γ.prog l.ty →
      ExprWT Γ l → ExprWT Γ r → ExprWT Γ (.mk (.assign l r) T cat loc)
  | compoundAssign : Common Γ T cat → CompoundAssignOK Γ op k l r ct toC fromC T cat →
      ¬ ConstWithin Γ.prog l.ty → ExprWT Γ l → ExprWT Γ r →
      ExprWT Γ (.mk (.compoundAssign op k l r ct toC fromC fe) T cat loc)
  | ptrCompoundAssign : Common Γ T cat → PtrCompoundAssignOK Γ l idx sz T cat →
      ¬ ConstWithin Γ.prog l.ty → ExprWT Γ l → ExprWT Γ idx →
      ExprWT Γ (.mk (.ptrCompoundAssign l idx sz sub) T cat loc)
  | intPtrAddAssign : Common Γ T cat → IntPtrAddAssignOK Γ l q sz fromC T cat →
      ¬ ConstWithin Γ.prog l.ty → ExprWT Γ l → ExprWT Γ q →
      ExprWT Γ (.mk (.intPtrAddAssign l q sz fromC) T cat loc)
  | incDec : Common Γ T cat → IncDecOK Γ l k ct T cat → ¬ ConstWithin Γ.prog l.ty →
      ExprWT Γ l → ExprWT Γ (.mk (.incDec pre inc l k ct fe) T cat loc)
  | ptrIncDec : Common Γ T cat → PtrIncDecOK Γ l sz T cat → ¬ ConstWithin Γ.prog l.ty →
      ExprWT Γ l → ExprWT Γ (.mk (.ptrIncDec pre inc l sz) T cat loc)
  /-- `+=` and `-=` on a pointer to a variable length array type: one
  read-modify-write (6.5.16.2p3). -/
  | vmPtrCompoundAssign : Common Γ T cat → VMPtrCompoundAssignOK Γ l idx sz T cat →
      ¬ ConstWithin Γ.prog l.ty → ExprWT Γ l → ExprWT Γ idx → ExprWT Γ sz →
      ExprWT Γ (.mk (.vmPtrCompoundAssign l idx sz sub) T cat loc)
  /-- `++` and `--` on a pointer to a variable length array type: one
  read-modify-write (6.5.2.4p2). -/
  | vmPtrIncDec : Common Γ T cat → VMPtrIncDecOK Γ l sz T cat → ¬ ConstWithin Γ.prog l.ty →
      ExprWT Γ l → ExprWT Γ sz → ExprWT Γ (.mk (.vmPtrIncDec pre inc l sz) T cat loc)
  /-- Setting the bound of a type name in an expression (6.7.6.2p5): a
  `size_t` automatic object in scope, from a promoted integer size, then the
  expression that uses the type. -/
  | vlaBoundExpr : Common Γ T cat → b ∈ Γ.scope → v ∈ Γ.vars → VlaBoundExprOK Γ v b e rest T cat →
      ExprWT Γ e → ExprWT Γ rest → ExprWT Γ (.mk (.vlaBoundExpr b e rest) T cat loc)
  /-- The arguments are well typed, but for one converted into a
  transparent union, whose conversion `CallOK` checks, its operand. A
  generated call is one of a `libatomic` helper (`GeneratedCallOK`). -/
  | call : Common Γ T cat → CallOK Γ fn args ft T cat → GeneratedCallOK Γ fn ft g → ExprWT Γ fn →
      (∀ a ∈ args.toList, a.isVaArgPack = false → ExprWT Γ a.argOperand) →
      ExprWT Γ (.mk (.call fn args ft g) T cat loc)
  | builtin : Common Γ T cat → BuiltinOK Γ b args name T cat → (∀ a ∈ args.toList, ExprWT Γ a) →
      ExprWT Γ (.mk (.builtin b args name fe) T cat loc)
  | vaArg : Common Γ T cat → VaArgOK Γ ap T cat → ExprWT Γ ap → ExprWT Γ (.mk (.vaArg ap) T cat loc)
  /-- A block-scope compound literal (6.5.2.5p5): the automatic object `n`,
  in scope, an lvalue of its type, initialised by `init`. -/
  | compoundLit : Common Γ T cat → cat = .lvalue → n ∈ Γ.scope → v ∈ Γ.vars → v.name = n →
      T.erase = v.type.erase → (∀ s ∈ init.toList, InitStepWT Γ v.type.ty s) →
      ExprWT Γ (.mk (.compoundLit n init) T cat loc)
  /-- A GNU statement expression. -/
  | stmtExpr : Common Γ T cat → StmtExprValueOK value T cat → BlockLocalsOK Γ locals →
      LabelsFreshOK Γ body →
      StmtsWT (Γ.enterStmtExpr locals body) body.toList →
      (∀ v, value = some v → ExprWT (Γ.enterStmtExpr locals body) v) →
      ExprWT Γ (.mk (.stmtExpr locals body value) T cat loc)
  /-- An atomic load (7.17.7.2), including the lvalue conversion of an
  `_Atomic` object (6.3.2.1p2). -/
  | atomicLoad : Common Γ T cat → AtomicLoadOK Γ x o T cat → ExprWT Γ x →
      ExprWT Γ (.mk (.atomicLoad x o buf) T cat loc)
  /-- An atomic store (7.17.7.1, 6.5.16.1) to a modifiable object. -/
  | atomicStore : Common Γ T cat → AtomicStoreOK Γ x v o buf T cat → ¬ ConstWithin Γ.prog x.ty →
      ExprWT Γ x → ExprWT Γ v → ExprWT Γ (.mk (.atomicStore x v o buf) T cat loc)
  | atomicExchange : Common Γ T cat → AtomicExchangeOK Γ x v buf T cat → ¬ ConstWithin Γ.prog x.ty →
      ExprWT Γ x → ExprWT Γ v → ExprWT Γ (.mk (.atomicExchange x v o buf) T cat loc)
  /-- An atomic read-modify-write (7.17.7.5, 6.5.16.2p3, 6.5.2.4p2). -/
  | atomicRMW : Common Γ T cat → AtomicRMWOK Γ op x v T cat → ¬ ConstWithin Γ.prog x.ty →
      ExprWT Γ x → ExprWT Γ v → ExprWT Γ (.mk (.atomicRMW op x v old o) T cat loc)
  /-- An atomic compare-exchange (7.17.7.4); both the object and the
  expected object are modifiable. -/
  | atomicCompareExchange : Common Γ T cat → AtomicCmpxchgOK Γ x e d s f buf wb T cat →
      ¬ ConstWithin Γ.prog x.ty → ¬ ConstWithin Γ.prog e.ty →
      ExprWT Γ x → ExprWT Γ e → ExprWT Γ d →
      ExprWT Γ (.mk (.atomicCompareExchange x e d weak s f buf wb) T cat loc)
  | atomicFence : Common Γ T cat → FenceOK T cat → ExprWT Γ (.mk (.atomicFence o) T cat loc)
  | atomicSignalFence : Common Γ T cat → FenceOK T cat →
      ExprWT Γ (.mk (.atomicSignalFence o) T cat loc)

/-- Well-formed initialisation steps of an automatic object of type `O`
(6.7.9). -/
inductive InitStepWT : Env → CType → InitStep → Prop
  | store : StoreOK Γ O path v → ExprWT Γ v → InitStepWT Γ O (.store path v)
  | zero : (pathType Γ.prog O path.toList).isSome → InitStepWT Γ O (.zero path)
  | string : StringStepOK Γ O path units count → InitStepWT Γ O (.string path units count)

/-- Well-formed statements. -/
inductive StmtWT : Env → Stmt → Prop
  /-- An expression statement (6.8.3), evaluated as a void expression: an
  rvalue (an lvalue has its lvalue conversion, 6.3.2.1p2). -/
  | expr : e.cat = .rvalue → ExprWT Γ e → StmtWT Γ (.expr e)
  /-- The declaration point of an automatic object in scope (6.7.9, 6.8p3):
  one of the innermost block's (or statement expression's) `locals`, so
  never a parameter. -/
  | init : n ∈ Γ.scope → n ∈ Γ.blockLocals → v ∈ Γ.vars → v.name = n →
      (∀ s ∈ steps.toList, InitStepWT Γ v.type.ty s) → StmtWT Γ (.init n steps)
  | block : BlockLocalsOK Γ locals → StmtsWT (Γ.enterBlock locals) body.toList →
      StmtWT Γ (.block locals body)
  | ite : CondExprOK Γ c → ExprWT Γ c → StmtWT Γ a → StmtWT Γ b → StmtWT Γ (.ite c a b)
  | while : CondExprOK Γ c → ExprWT Γ c → StmtWT Γ.enterLoop s → StmtWT Γ (.while c s)
  | doWhile : CondExprOK Γ c → ExprWT Γ c → StmtWT Γ.enterLoop s → StmtWT Γ (.doWhile s c)
  | «for» : (∀ c, cnd = some c → CondExprOK Γ c) → (∀ c, cnd = some c → ExprWT Γ c) →
      (∀ e, step = some e → ExprWT Γ e) → StmtWT Γ.enterLoop s → StmtWT Γ (.for cnd step s init)
  /-- `switch` (6.8.4.2): a promoted integer controlling rvalue; the labels
  of the body satisfy `CasesOK`. -/
  | switch : e.cat = .rvalue → switchKindOf Γ.target e.ty.ty = some k → ExprWT Γ e →
      CasesOK Γ (casesAcc Γ.vmLive [] s) → StmtWT (Γ.enterSwitch k) s → StmtWT Γ (.switch e s)
  /-- `case lo ... hi:` inside a `switch`, with values of the promoted
  controlling type (6.8.4.2p3, p5) and `lo ≤ hi` (GCC). -/
  | case : Γ.switchKind = some k → Representable Γ.target k lo → Representable Γ.target k hi →
      lo ≤ hi → StmtWT Γ s → StmtWT Γ (.case lo hi s)
  | default : Γ.switchKind.isSome → StmtWT Γ s → StmtWT Γ (.default s)
  | label : StmtWT Γ s → StmtWT Γ (.label n s)
  /-- `goto` a visible label (6.8.6.1p1), without entering the scope of a
  variably modified declaration; a jump frees the variable length arrays it
  leaves, inside its `vlaExit` (`Env.frees`). -/
  | goto : (n, T) ∈ Γ.labels → LeavesOK Γ T Γ.frees → StmtWT Γ (.goto n)
  /-- GNU `goto *e` (GCC manual, *Labels as Values*), outside the scope of
  every variably modified declaration, as is every label it may go to. -/
  | computedGoto : ComputedGotoOK Γ e → ExprWT Γ e → StmtWT Γ (.computedGoto e)
  | «break» : Γ.canBreak = true → LeavesOK Γ Γ.breakLive Γ.frees → StmtWT Γ .break
  | «continue» : Γ.canContinue = true → LeavesOK Γ Γ.continueLive Γ.frees → StmtWT Γ .continue
  /-- `return;` only in a function returning `void` (6.8.6.4p1). -/
  | retNone : Γ.ret.ty = .void → LeavesOK Γ [] Γ.frees → StmtWT Γ (.ret none)
  /-- `return e;`: `e` is an rvalue converted to the (non-atomic) return
  type (6.8.6.4p3), which is not `void` (6.8.6.4p1). -/
  | retSome : e.cat = .rvalue → e.ty.ty.erase = Γ.ret.ty.nonAtomic.erase → Γ.ret.ty ≠ .void →
      LeavesOK Γ [] Γ.frees →
      ExprWT Γ e → StmtWT Γ (.ret (some e))
  | null : StmtWT Γ .null
  /-- A jump that leaves variable length arrays `fs`, which it frees. -/
  | vlaExit : fs.toList ≠ [] → Γ.frees = [] → j.isJump = true → StmtWT { Γ with frees := fs.toList } j →
      StmtWT Γ (.vlaExit fs j)

  /-- An `asm` statement (GCC manual, *Extended Asm*): `AsmOK`, and well-typed
  operand expressions; no part of an output is `const` (6.3.2.1p1). -/
  | asm : AsmOK Γ a outs ins → (∀ x ∈ outs.toList, ExprWT Γ x) →
      (∀ x ∈ outs.toList, ¬ ConstWithin Γ.prog x.ty) → (∀ x ∈ ins.toList, ExprWT Γ x) →
      StmtWT Γ (.asm a outs ins)
  /-- A pragma, which does nothing. -/
  | pragma : StmtWT Γ (.pragma pr)

/-- The statements of a block or statement expression body, each in the
scope the ones before it leave (`Env.after`). The statements that begin
the scope of a variably modified declaration are statements of a body
only (not under a label or inside another statement), so that the scope
is the rest of the body. At its end the body frees the variable length
arrays it allocated, with a last `vlaFree` (6.2.4p7). -/
inductive StmtsWT : Env → List Stmt → Prop
  | nil : LeavesOK Γ Γ.blockLive [] → StmtsWT Γ []
  | free : fs.toList ≠ [] → LeavesOK Γ Γ.blockLive fs.toList → StmtsWT Γ [.vlaFree fs]
  | cons : StmtWT Γ s → StmtsWT (Γ.after s) ss → StmtsWT Γ (s :: ss)
  /-- Setting a hidden bound (6.7.6.2p5): a `size_t` automatic object in
  scope, from a promoted integer size. -/
  | bound : b ∈ Γ.scope → v ∈ Γ.vars → v.name = b → v.type.ty = .int Γ.target.sizeT →
      v.type.quals = {} → BoundSizeOK Γ e → ExprWT Γ e →
      StmtsWT (Γ.after (.vlaBound b e)) ss → StmtsWT Γ (.vlaBound b e :: ss)
  /-- Allocating a variable length array object `x` (6.2.4p7), not bound by
  a block, of the size its type gives, whose bounds are set in scope, and of
  an alignment that its type's divides. -/
  | alloc : v ∈ Γ.vars → v.name = x → x ∉ Γ.scope → isVLATy v.type.ty = true →
      vlaSizeB Γ.target Γ.prog v.type.ty size = true → v.align = align →
      (∀ b ∈ typeBounds v.type.ty, (b, false) ∈ Γ.vmLive) →
      (∃ a, alignOfTy Γ.target Γ.prog v.type.ty = some a ∧ align % a = 0) → ExprWT Γ size →
      StmtsWT (Γ.after (.vlaAlloc x size align)) ss → StmtsWT Γ (.vlaAlloc x size align :: ss)
  /-- The declaration of an automatic object `x` in scope of a variably
  modified type other than a variable length array (6.7.6p3). -/
  | vmDecl : x ∈ Γ.scope → v ∈ Γ.vars → v.name = x → isVMTy v.type.ty = true →
      isVLATy v.type.ty = false → StmtsWT (Γ.after (.vmDecl x)) ss → StmtsWT Γ (.vmDecl x :: ss)
  /-- The declaration of a block-scope `static` object, the global `g` of
  no linkage, of a variably modified type `T` other than a variable length
  array (6.7.6.2p2), whose bounds are set in scope, and with which the
  global's type is compatible (6.2.7). -/
  | vmStatic : g ∈ Γ.prog.globals.toList → g.symbol = x → g.linkage = .none → isVMTy T.ty = true →
      isVLATy T.ty = false → (∀ b ∈ typeBounds T.ty, (b, false) ∈ Γ.vmLive) →
      Compatible Γ.target Γ.prog T.ty g.type.ty → StmtsWT (Γ.after (.vmStatic x T)) ss →
      StmtsWT Γ (.vmStatic x T :: ss)

end

/-! ## Static initialisers -/

/-- One byte of an object's initial contents: a value, byte `index` of the
8-byte address `symbol + offset` (a relocation), or byte `index` of the
8-byte address of label `label` of the function whose symbol is `fn`. -/
inductive Cell where
  | byte (v : Nat)
  | reloc (symbol : String) (offset : Int) (index : Nat)
  | label (fn label : String) (index : Nat)
  deriving DecidableEq, Repr

/-- A write of a cell at a byte position. `mask` gives the bits written (all
of them except for bit-fields). -/
structure Write where
  pos : Nat
  cell : Cell
  mask : Nat := 255
  deriving DecidableEq, Repr

/-- The `n` little-endian bytes of `v` (modulo 2^(8n)). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Byte writes of `bs` from `pos` on, onto `acc`. -/
def bytesAt (pos : Nat) (bs : List Nat) (acc : List Write) : List Write :=
  match bs with
  | [] => acc
  | b :: rest => bytesAt (pos + 1) rest (⟨pos, .byte b, 255⟩ :: acc)

/-- The 8 bytes of the address `sym + off` at `pos`. -/
def relocAt (pos : Nat) (sym : String) (off : Int) : List Write :=
  (List.range 8).map fun k => ⟨pos + k, .reloc sym off k, 255⟩

/-- The 8 bytes of the address of label `l` of function `f` at `pos`. -/
def labelAt (pos : Nat) (f l : String) : List Write :=
  (List.range 8).map fun k => ⟨pos + k, .label f l k, 255⟩

/-- Masked byte writes (bit-fields), skipping bytes with no bit written. -/
def maskedAt (pos : Nat) : List Nat → List Nat → List Write
  | v :: vs, m :: ms =>
    let rest := maskedAt (pos + 1) vs ms
    if m = 0 then rest else ⟨pos, .byte v, m⟩ :: rest
  | _, _ => []

/-- The bytes of a bit-field holding `v` (6.7.2.1p11): the low `width` bits
of `v` at `bitPos` in the storage unit, the unit read as a little-endian
integer (docs/AST.md). -/
def bitFieldWrites (base : Nat) (bf : BitFieldLayout) (v : Int) : List Write :=
  let field := toBits bf.width v
  maskedAt (base + bf.unitOffset) (leBytes bf.unitSize (field * 2 ^ bf.bitPos))
    (leBytes bf.unitSize ((2 ^ bf.width - 1) * 2 ^ bf.bitPos))

/-- Combine two writes of the same byte: only bit-field writes of disjoint
bits combine. -/
def combine (a b : Write) : Option Write :=
  match a.cell, b.cell with
  | .byte x, .byte y => if a.mask &&& b.mask = 0 then some ⟨a.pos, .byte (x ||| y), a.mask ||| b.mask⟩ else none
  | _, _ => none

/-- Insert `a` before the first element it is `le`-below, in a list
sorted by `le`. -/
def insBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: r => if le a b then a :: b :: r else b :: insBy le a r

/-- Insertion sort, stable. It is structural, so the kernel reduces it
(`List.mergeSort`, defined by well-founded recursion, it does not; issue
#253), and it equals `List.mergeSort` for a total preorder
(`insSort_eq_mergeSort`). -/
def insSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => insBy le a (insSort le l)

theorem insBy_append {α : Type} (le : α → α → Bool) (a : α) :
    ∀ (l₁ l₂ : List α), (∀ b ∈ l₁, (!le a b) = true) → (∀ b ∈ l₂, le a b = true) →
    insBy le a (l₁ ++ l₂) = l₁ ++ a :: l₂
  | [], [], _, _ => rfl
  | [], b :: r, _, h₂ => by simp [insBy, h₂ b (by simp)]
  | b :: r, l₂, h₁, h₂ => by
    have hb : le a b = false := by simpa using h₁ b (by simp)
    simp only [List.cons_append, insBy, hb, Bool.false_eq_true, ↓reduceIte]
    rw [insBy_append le a r l₂ (fun c hc => h₁ c (by simp [hc])) h₂]

theorem insSort_eq_mergeSort {α : Type} (le : α → α → Bool)
    (trans : ∀ (a b c : α), le a b = true → le b c = true → le a c = true)
    (total : ∀ (a b : α), (le a b || le b a) = true) :
    ∀ (l : List α), insSort le l = l.mergeSort le
  | [] => by simp [insSort]
  | a :: l => by
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    rw [h1, List.pairwise_append] at hs
    have h4 : ∀ b ∈ l₂, le a b = true := fun b hb => (List.pairwise_cons.1 hs.2.1).1 b hb
    rw [insSort, insSort_eq_mergeSort le trans total l, h2, h1, insBy_append le a l₁ l₂ h3 h4]

/-- Merge the writes of each byte, in a list sorted by position; `acc` holds
the result so far, last first. -/
def mergeWrites : List Write → List Write → Option (List Write)
  | acc, [] => some acc.reverse
  | w :: acc, b :: rest =>
    if w.pos = b.pos then
      match combine w b with
      | some c => mergeWrites (c :: acc) rest
      | none => none
    else mergeWrites (b :: w :: acc) rest
  | [], b :: rest => mergeWrites [b] rest

/-- The contents a list of writes denotes: its nonzero cells by position,
in increasing position order; `none` if two writes overlap (other than
bit-fields writing disjoint bits of a byte). Unwritten bytes are zero. -/
def contents (ws : List Write) : Option (List (Nat × Cell)) :=
  (mergeWrites [] (insSort (fun a b => decide (a.pos ≤ b.pos)) ws)).map fun l =>
    (l.filter fun w => w.cell ≠ .byte 0).map fun w => (w.pos, w.cell)

/-- `contents`, sorting with `List.mergeSort` (`contents_def`): the
compiled `contents` (`@[csimp]`). -/
def contentsFast (ws : List Write) : Option (List (Nat × Cell)) :=
  (mergeWrites [] (ws.mergeSort fun a b => decide (a.pos ≤ b.pos))).map fun l =>
    (l.filter fun w => w.cell ≠ .byte 0).map fun w => (w.pos, w.cell)

theorem contents_def (ws : List Write) : contents ws = contentsFast ws := by
  rw [contents, contentsFast, insSort_eq_mergeSort]
  · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

@[csimp] theorem contents_eq_contentsFast : @contents = @contentsFast := by
  funext ws; exact contents_def ws

def itemSize : DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ => 16
  | .float128 _ => 16
  | .addr _ _ | .labelAddr _ _ => 8

/-- The writes an item denotes at `pos`, onto `acc`. -/
def itemWrites (pos : Nat) (acc : List Write) : DataItem → List Write
  | .zeros _ => acc
  | .int w v => bytesAt pos (leBytes w v) acc
  | .float32 b => bytesAt pos (leBytes 4 b.toNat) acc
  | .float64 b => bytesAt pos (leBytes 8 b.toNat) acc
  -- The 10 bytes of the x87 pattern, then 6 zero bytes of padding.
  | .float80 b => bytesAt pos (leBytes 16 b.toNat) acc
  | .float128 b => bytesAt pos (leBytes 16 b.toNat) acc
  | .addr s o => relocAt pos s o ++ acc
  | .labelAddr f l => labelAt pos f l ++ acc

/-- An item is well formed on target `t`: nonempty zero runs, integers of
width 1, 2, 4 or 8 with a value below 2^(8 width), and `float80` and
`float128` items only where they are the format of `long double` values
(`Target.longDoubleValues`), so that the tag is the target's even though
both are 16 bytes. -/
def itemWF (t : Target) : DataItem → Bool
  | .zeros n => decide (n > 0)
  | .int w v => decide ((w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ v < 2 ^ (8 * w))
  | .float32 _ | .float64 _ => true
  | .float80 _ => t.longDoubleValues && t.floatFormat .longDouble == .x87Extended
  | .float128 _ => t.longDoubleValues && t.floatFormat .longDouble == .binary128
  | .addr _ _ | .labelAddr _ _ => true

def itemIsZeros : DataItem → Bool
  | .zeros _ => true
  | _ => false

/-- The writes of a flattened initialiser: items laid out consecutively from
`pos`. -/
def flatWrites (pos : Nat) (acc : List Write) : List DataItem → List Write
  | [] => acc
  | it :: rest => flatWrites (pos + itemSize it) (itemWrites pos acc it) rest

def flatSize (items : List DataItem) : Nat := items.foldl (fun n it => n + itemSize it) 0

/-- No two consecutive zero runs: runs of zeros are always merged. -/
def zerosMerged : List DataItem → Bool
  | a :: b :: rest => !(itemIsZeros a && itemIsZeros b) && zerosMerged (b :: rest)
  | _ => true


/-- The value of a pointer constant (`ptrVal`) converted to `_Bool`
(6.3.1.2): 0 for an integer value of zero (a null pointer), 1 for another
integer value or an address. That the address is an address constant that
is not null is `GlobalWT.scalarAddrs`'s (`scalarAddrsOK`). -/
def ptrTruth (a : Expr) : Option Nat :=
  match ptrVal t p true addrFuel a with
  | some (.int v) => some (if v = 0 then 0 else 1)
  | some (.addr _ _) | some (.label ..) => some 1
  | none => none

/-- The writes of a scalar static initialiser `e` of an object of type `T`
at `pos` (6.7.9p10–11, 6.6p7–9): integer constants; `float`/`double`
constants; complex constants, the real part then the imaginary part (6.2.5p13); pointer constants (`ptrVal`): an integer value as its bytes (a
null pointer as zero bytes), an address as a relocation (8 bytes); for
`nullptr_t`, a pointer constant whose value is 0 (C23 6.3.2.4); in
an integer object of pointer size, a pointer constant converted to an
integer; and in a `_Bool` object, a pointer constant converted to `_Bool`
(`ptrTruth`). `e` must have type `T`, or its non-atomic version for an atomic
`T` (whose representation is the same). -/
def scalarWrites (T : CType) (pos : Nat) (e : Expr) : Option (List Write) :=
  if e.ty.ty.erase ≠ T.nonAtomic.erase then none else
  let ptr (a : Expr) : Option (List Write) :=
    match ptrVal t p true addrFuel a with
    | some (.int v) => some (bytesAt pos (leBytes t.pointer.size (toBits (8 * t.pointer.size) v)) [])
    | some (.addr s o) => if t.pointer.size = 8 then some (relocAt pos s o) else none
    | some (.label f l) => if t.pointer.size = 8 then some (labelAt pos f l) else none
    | none => none
  match T.nonAtomic with
  | .float .float =>
    match e.node with
    | .floatConst (.binary32 b) => some (bytesAt pos (leBytes 4 b.toNat) [])
    | _ => none
  | .float .double =>
    match e.node with
    | .floatConst (.binary64 b) => some (bytesAt pos (leBytes 8 b.toNat) [])
    | _ => none
  | .float .longDouble =>
    -- The pattern in the target's format, filling the object: 8 bytes of
    -- binary64, 16 of binary128, or the x87 pattern's 10 and 6 zero bytes
    -- of padding.
    match e.node with
    | .floatConst v =>
      if t.longDoubleValues && v.format = t.floatFormat .longDouble then
        some (bytesAt pos (leBytes (t.floatLayout .longDouble).size v.toNat) [])
      else none
    | _ => none
  | .complex .float =>
    match e.node with
    | .complexConst (.binary32 re) (.binary32 im) =>
      some (bytesAt (pos + 4) (leBytes 4 im.toNat) (bytesAt pos (leBytes 4 re.toNat) []))
    | _ => none
  | .complex .double =>
    match e.node with
    | .complexConst (.binary64 re) (.binary64 im) =>
      some (bytesAt (pos + 8) (leBytes 8 im.toNat) (bytesAt pos (leBytes 8 re.toNat) []))
    | _ => none
  | .pointer _ => ptr e
  | .nullptr =>
    match ptrVal t p true addrFuel e with
    | some (.int 0) => some []
    | _ => none
  | ty =>
    match intKindOf p ty, e.node with
    | some k, .intConst v =>
      let n := (t.intLayout k).size
      some (bytesAt pos (leBytes n (toBits (8 * n) v)) [])
    | some k, .conv .pointerToInt a _ _ _ =>
      if (t.intLayout k).size = t.pointer.size then ptr a else none
    | some .bool, .conv .toBool a _ _ _ => (ptrTruth t p a).map fun v => bytesAt pos [v] []
    | _, _ => none

/-- The writes of a bit-field member's initialiser: zero, an integer
constant of the member's type, or for a `_Bool` member a pointer constant
converted to `_Bool` (`ptrTruth`), or, for a member of an integer type of
pointer size whose bit-field is as wide as a pointer and starts at a byte,
an address constant (or a label's address) converted to an integer, as a
relocation (8 bytes) at that byte. -/
def bitFieldInit (base : Nat) (m : Member) (bf : BitFieldLayout) : StaticInit → Option (List Write)
  | .zero => some []
  | .scalar e =>
    if e.ty.ty.erase = m.type.ty.erase then
      match e.node with
      | .intConst v => some (bitFieldWrites base bf v)
      | .conv .toBool a _ _ _ =>
        if m.type.ty = .int .bool then (ptrTruth t p a).map fun v => bitFieldWrites base bf v else none
      | .conv .pointerToInt a _ _ _ =>
        match intKindOf p m.type.ty with
        | some k =>
          if (t.intLayout k).size = t.pointer.size ∧ t.pointer.size = 8 ∧
              bf.width = 8 * t.pointer.size ∧ bf.bitPos % 8 = 0 then
            match ptrVal t p true addrFuel a with
            | some (.addr s o) => some (relocAt (base + bf.unitOffset + bf.bitPos / 8) s o)
            | some (.label f l) => some (labelAt (base + bf.unitOffset + bf.bitPos / 8) f l)
            | _ => none
          else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- The writes of `n` code units of `sz` bytes each, from `pos`. -/
def unitsAt (sz pos : Nat) (acc : List Write) : List Nat → List Write
  | [] => acc
  | u :: us => unitsAt sz (pos + sz) (bytesAt pos (leBytes sz u) acc) us

mutual
/-- The writes of a typed static initialiser of an object of type `T` at
`pos`, following the type (6.7.9): `none` if the initialiser does not follow
the type (an array initialiser has one entry per element of a fixed-length
array; a structure initialiser one per member of a complete structure; a
union initialiser names a member of a complete union; a string initialises
an array of a string element kind with at most as many units as elements,
each fitting the element). An atomic object is initialised as its
non-atomic version. -/
def typedWrites : CType → Nat → StaticInit → Option (List Write)
  | _, _, .zero => some []
  | T, pos, .scalar e => scalarWrites t p T pos e
  | T, pos, .string units =>
    match T.nonAtomic with
    | .array el (.fixed n) =>
      match intKindOf p el.ty with
      | some k =>
        if isStringElemKind t k && unitsFit t k units && units.size ≤ n then
          some (unitsAt (t.intLayout k).size pos [] units.toList)
        else none
      | none => none
    | _ => none
  | T, pos, .array ⟨elems⟩ =>
    match T.nonAtomic with
    | .array el (.fixed n) =>
      if elems.length = n then
        match sizeOfTy t p el.ty with
        | some sz => arrayWrites el.ty sz pos [] elems
        | none => none
      else none
    | _ => none
  | T, pos, .struct ⟨inits⟩ =>
    match T.nonAtomic with
    | .composite c =>
      match p.composites[c]? with
      | some C =>
        if !C.isUnion && C.complete && inits.length = C.members.size then
          structWrites pos [] C.members.toList inits
        else none
      | none => none
    | _ => none
  | T, pos, .union i init =>
    match T.nonAtomic with
    | .composite c =>
      match p.composites[c]? with
      | some C =>
        if C.isUnion && C.complete then
          match C.members[i]? with
          | some m =>
            match m.bitField with
            | some bf => bitFieldInit t p pos m bf init
            | none => typedWrites m.type.ty (pos + m.offset) init
          | none => none
        else none
      | none => none
    | _ => none
/-- The elements of an array initialiser, `sz` bytes apart. -/
def arrayWrites (el : CType) (sz pos : Nat) (acc : List Write) : List StaticInit → Option (List Write)
  | [] => some acc
  | x :: xs =>
    match typedWrites el pos x with
    | some ws => arrayWrites el sz (pos + sz) (ws ++ acc) xs
    | none => none
/-- The members of a structure initialiser, at their offsets from `base`. -/
def structWrites (base : Nat) (acc : List Write) : List Member → List StaticInit → Option (List Write)
  | m :: ms, x :: xs =>
    let w := match m.bitField with
      | some bf => bitFieldInit t p base m bf x
      | none => typedWrites m.type.ty (base + m.offset) x
    match w with
    | some ws => structWrites base (ws ++ acc) ms xs
    | none => none
  | [], [] => some acc
  | _, _ => none
end

/-- The contents a typed initialiser denotes for an object of type `T`:
every write lies inside the object. -/
def typedContents (T : CType) (init : StaticInit) : Option (List (Nat × Cell)) :=
  match typedWrites t p T 0 init, sizeOfTy t p T with
  | some ws, some n => if ws.all (·.pos < n) then contents ws else none
  | _, _ => none

end

/-- The contents a flattened initialiser denotes. -/
def flatContents (items : List DataItem) : Option (List (Nat × Cell)) :=
  contents (flatWrites 0 [] items)

/-- The two forms of a static initialiser of an object of type `T` agree
(PLAN.md, *Initialisers*): the flattened items are well formed, with zero
runs merged; they cover the object exactly (their total size is `sizeof T`);
the typed form follows `T`; and both denote the same contents. -/
def InitAgrees (t : Target) (p : Program) (T : QualType) (gi : GlobalInit) : Prop :=
  gi.flat.toList.all (itemWF t) = true ∧ zerosMerged gi.flat.toList = true ∧
    some (flatSize gi.flat.toList) = sizeOfTy t p T.ty ∧
    (typedContents t p T.ty gi.typed).isSome ∧
    typedContents t p T.ty gi.typed = flatContents gi.flat.toList

instance : Decidable (InitAgrees t p T gi) := by unfold InitAgrees; infer_instance

/-- The flexible array member of a structure type `T` (C11 6.7.2.1p18):
its offset and its element type, when `T` (not atomic) is a complete
structure whose last member is an incomplete array (not a bit-field). -/
def flexMember? (p : Program) : CType → Option (Nat × QualType)
  | .composite c =>
    match p.composites[c]? with
    | some C =>
      if !C.isUnion && C.complete && C.hasFlexibleArray then
        match C.members.back? with
        | some m =>
          match m.bitField, m.type.ty with
          | none, .array e .incomplete => some (m.offset, e)
          | _, _ => none
        | none => none
      else none
    | none => none
  | _ => none

/-- The two forms of a GNU static initialiser of a flexible array member
agree (#214; `GlobalInit.flexCount`, `n > 0` elements; GCC manual, *Arrays
of Length Zero*): `T` is a structure with a flexible array member of
element type `E` at offset `off` (`flexMember?`); the typed form is a
structure initialiser whose last entry, the member's, is an array of
exactly `n` elements or a string of exactly `n` code units, each following
`E` as the elements of an `E[n]` at `off` do; the other members follow
their types as in any structure initialiser (the member's entry taken as
zero); the flattened items are well formed, with zero runs merged, and
cover the extent `sizeof T + n * sizeof E` exactly (GCC's size of the
object), which is at most the largest `ptrdiff_t` (an object size, as the
elaborator bounds it, `decl.array-too-large`); every write of the typed form lies inside it; and both forms
denote the same contents. -/
def FlexInitAgrees (t : Target) (p : Program) (T : QualType) (gi : GlobalInit) : Prop :=
  match flexMember? p T.ty, gi.typed with
  | some (off, e), .struct ⟨inits⟩ =>
    match inits.reverse with
    | last :: rest =>
      (match last with
       | .array xs => xs.size = gi.flexCount
       | .string us => us.size = gi.flexCount
       | _ => False) ∧
      match sizeOfTy t p T.ty, sizeOfTy t p e.ty,
          typedWrites t p T.ty 0 (.struct ⟨rest.reverse ++ [.zero]⟩),
          typedWrites t p (.array e (.fixed gi.flexCount)) off last with
      | some n, some es, some ws, some fs =>
        gi.flat.toList.all (itemWF t) = true ∧ zerosMerged gi.flat.toList = true ∧
          flatSize gi.flat.toList = n + gi.flexCount * es ∧
          n + gi.flexCount * es ≤ t.intMax t.ptrdiffT ∧
          (fs ++ ws).all (·.pos < n + gi.flexCount * es) = true ∧
          (contents (fs ++ ws)).isSome ∧ contents (fs ++ ws) = flatContents gi.flat.toList
      | _, _, _, _ => False
    | [] => False
  | _, _ => False

instance : Decidable (FlexInitAgrees t p T gi) := by
  unfold FlexInitAgrees; repeat' (first | infer_instance | split)

/-- The initialiser of an object with static or thread storage agrees with
the object (`InitAgrees`), or, when it initialises a flexible array member
(`GlobalInit.flexCount` nonzero), as `FlexInitAgrees` says. -/
def GlobalInitAgrees (t : Target) (p : Program) (T : QualType) (gi : GlobalInit) : Prop :=
  if gi.flexCount = 0 then InitAgrees t p T gi else FlexInitAgrees t p T gi

instance : Decidable (GlobalInitAgrees t p T gi) := by unfold GlobalInitAgrees; infer_instance

mutual
/-- The scalar expressions of a typed initialiser, onto `acc`. -/
def scalarExprs (acc : List Expr) : StaticInit → List Expr
  | .scalar e => e :: acc
  | .array ⟨xs⟩ | .struct ⟨xs⟩ => scalarExprsList acc xs
  | .union _ x => scalarExprs acc x
  | _ => acc
def scalarExprsList (acc : List Expr) : List StaticInit → List Expr
  | [] => acc
  | x :: xs => scalarExprsList (scalarExprs acc x) xs
end

/-! ## Declarations and programs -/

/-- A member of a complete composite (6.7.2.1) agrees with the composite:
* an ordinary member has a complete object type and lies within the
  composite, or is a flexible array member (an incomplete array, at an
  offset within the composite, in a structure with `hasFlexibleArray`);
* a bit-field has an integer type, a width no larger than the type's (1 for
  `_Bool`, 6.7.2.1p4), the type's signedness, a storage unit inside the
  composite holding its bits, and (when of nonzero width) the offset of the
  byte holding its first bit;
* in a union every member is at offset 0 (6.7.2.1p16). -/
def MemberWF (t : Target) (p : Program) (C : Composite) (m : Member) : Prop :=
  tyOK t p m.type.ty = true ∧ (C.isUnion = true → m.offset = 0) ∧
  match m.bitField with
  | none =>
    (match sizeOfTy t p m.type.ty with
     | some s => m.offset + s ≤ C.size
     | none => C.hasFlexibleArray = true ∧ m.offset ≤ C.size ∧
         match m.type.ty with
         | .array e .incomplete => isCompleteObj t p e.ty
         | _ => False)
  | some bf =>
    match intKindOf p m.type.ty with
    | some k =>
      bf.width ≤ (if k = .bool then 1 else t.intWidth k) ∧ bf.signed = t.isSigned k ∧
        bf.bitPos + bf.width ≤ 8 * bf.unitSize ∧ bf.unitOffset + bf.unitSize ≤ C.size ∧
        (bf.width > 0 → m.offset = bf.unitOffset + bf.bitPos / 8)
    | none => False

instance : Decidable (MemberWF t p C m) := by
  unfold MemberWF; split <;> (try split) <;> (try split) <;> infer_instance

/-- The composite a member of type `ty` contains by value: a composite
type, or an array (of arrays) of one. -/
def valueComposite? : CType → Option CompositeId
  | .composite d => some d
  | .array (.mk e _ _) _ => valueComposite? e
  | _ => none

/-- The composites contain one another by value acyclically (6.7.2.1p3: a
member has a complete type, so no composite contains itself, directly or
through arrays and other composites; it may through pointers): a rank on
composite indices that every by-value member composite is below. -/
def CompositesAcyclic (p : Program) : Prop :=
  ∃ rank : Nat → Nat, ∀ c C, p.composites[c]? = some C → ∀ m ∈ C.members.toList,
    ∀ d, valueComposite? m.type.ty = some d → rank d < rank c

/-- Whether a type is of scalar class for a member of a transparent union:
not a structure, union or array, nor an atomic structure or union. -/
def transparentMemberClassOK (ty : CType) : Bool :=
  !(ty.nonAtomic matches .composite _ | .array ..)

/-- A transparent union (GCC's `transparent_union`, as the frontend accepts
it; docs/AST.md, *Transparent unions*): a complete union whose first member
is an ordinary member of integer or pointer type, of the union's size, and
none of whose members is of structure, union or array type. -/
def TransparentWF (t : Target) (p : Program) (C : Composite) : Prop :=
  C.transparentUnion = true → C.isUnion = true ∧ C.complete = true ∧
    (∀ m ∈ C.members.toList, transparentMemberClassOK m.type.ty = true) ∧
    match C.members[0]? with
    | some m => m.bitField = none ∧ (isIntegerTy p m.type.ty = true ∨ isPointerTy m.type.ty = true) ∧
        sizeOfTy t p m.type.ty = some C.size
    | none => False

instance : Decidable (TransparentWF t p C) := by
  unfold TransparentWF; split <;> infer_instance

/-- An entry of the composite table: its member types resolve, when
complete every member agrees with it, and a transparent union is one
(`TransparentWF`). -/
def CompositeWF (t : Target) (p : Program) (C : Composite) : Prop :=
  (∀ m ∈ C.members.toList, tyOK t p m.type.ty = true ∧ (C.complete = true → MemberWF t p C m)) ∧
    TransparentWF t p C

/-- An entry of the enum table: every enumerator value is representable in
the compatible type (6.7.2.2p2, p4). -/
def EnumWF (t : Target) (e : EnumInfo) : Prop :=
  ∀ ev ∈ e.enumerators.toList, Representable t e.compatible ev.2

/-- A string literal's array: each code unit fits its element type. -/
def StringWF (t : Target) (s : StringData) : Prop :=
  ∀ u ∈ s.units.toList, u < 2 ^ t.intWidth s.elem

/-- The symbols of the objects with thread storage duration (6.2.4p4). -/
def threadLocalSymbols (p : Program) : List String :=
  (p.globals.toList.filter (·.threadLocal)).map (·.symbol)

/-- The symbols of the weak objects and functions the program does not
define (`weakUndefined`), whose addresses may be null. -/
def weakUndefinedSymbols (p : Program) : List String :=
  (p.globals.toList.filter fun g => g.attrs.weak && g.status == .declaration && g.attrs.aliasOf.isNone).map
    (·.symbol) ++
  (p.functions.toList.filter fun f => f.attrs.weak && f.attrs.aliasOf.isNone &&
    (f.definition == .none || f.definition == .inlineOnly)).map (·.symbol)

/-- A scalar of a static initialiser, given which symbols are of
thread-local objects (`tls`) and undefined weak symbols (`weak`): it
names no thread-local object anywhere (the address of one is not an
address constant, 6.6p9, also where it is only a condition), and a pointer
it converts to `_Bool` is not the address of an undefined weak symbol
(which may be null, so its truth is not constant). -/
def scalarAddrsOK (t : Target) (p : Program) (tls weak : String → Bool) (e : Expr) : Bool :=
  !(e.namesGlobal tls) &&
  match e.node with
  | .conv .toBool a _ _ _ =>
    match ptrVal t p true addrFuel a with
    | some (.addr s _) => !(weak s)
    | _ => true
  | _ => true

/-- The label addresses in a scalar `e` of the static initialiser of `g`
(GNU `&&L`, `ExprNode.labelAddr`): `g` is a lifted block-scope `static`
(no linkage) of the definition its `labelOwner` names, and that
definition, of the label's function symbol, has the label
(`docs/AST.md`, *Labels as values*). -/
def staticLabelsOK (p : Program) (g : GlobalVar) (e : Expr) : Bool :=
  !(e.takesLabel fun f l =>
    !(g.linkage == .none && match g.labelOwner with
      | some n => funHasLabel p f l (some n)
      | none => false))

/-- A flattened item that is not the address of an object with thread
storage duration, which is not an address constant (6.6p9). -/
def addrNotThreadLocal (p : Program) : DataItem → Prop
  | .addr s _ => s ∉ threadLocalSymbols p
  | _ => True

instance : Decidable (addrNotThreadLocal p it) := by
  unfold addrNotThreadLocal; split <;> infer_instance

/-- An object with static or thread storage duration: its type resolves; it
has an initialiser only as a definition; a definition (or tentative
definition) has a complete type (6.7p7, 6.9.2p3); its initialiser's two
forms agree (`GlobalInitAgrees`), and its scalar expressions are well typed with no automatic
objects in scope; no address in its initialiser is that of a thread-local
object (6.6p9); only a thread-local object has a TLS model; and only an
external tentative definition that is not thread-local, weak or in a named
section is a common symbol. -/
structure GlobalWT (t : Target) (p : Program) (g : GlobalVar) : Prop where
  type : tyOK t p g.type.ty = true
  initIsDef : g.init.isSome → g.status = .definition
  complete : g.status ≠ .declaration → isCompleteObj t p g.type.ty = true
  init : ∀ gi, g.init = some gi →
    GlobalInitAgrees t p g.type gi ∧ ∀ e ∈ scalarExprs [] gi.typed, ExprWT (Env.global t p) e
  noThreadLocalAddr : ∀ gi, g.init = some gi → ∀ it ∈ gi.flat.toList, addrNotThreadLocal p it
  /-- Its scalars name no thread-local object, convert no address of an
  undefined weak symbol to `_Bool` (`scalarAddrsOK`), and take the
  addresses only of labels of the definition that declares the object
  (`staticLabelsOK`). -/
  scalarAddrs : ∀ gi, g.init = some gi → ∀ e ∈ scalarExprs [] gi.typed,
    (scalarAddrsOK t p (threadLocalSymbols p).contains (weakUndefinedSymbols p).contains e &&
      staticLabelsOK p g e) = true
  tlsModel : g.tlsModel.isSome → g.threadLocal = true
  /-- A common symbol is an external tentative definition, neither
  thread-local nor weak, and not in a named section. -/
  common : g.common = true → g.status = .tentative ∧ g.linkage = .external ∧
    g.threadLocal = false ∧ g.attrs.weak = false ∧ g.attrs.sectionName = none
  /-- `nocommon` is recorded only on an external tentative definition that
  is not a common symbol, neither thread-local nor weak, and not in a named
  section. -/
  nocommon : g.nocommon = true → g.common = false ∧ g.status = .tentative ∧ g.linkage = .external ∧
    g.threadLocal = false ∧ g.attrs.weak = false ∧ g.attrs.sectionName = none
  /-- No object with static storage duration or linkage has a variably
  modified type (6.7.6.2p2), except a lifted block-scope `static` object
  (of no linkage), whose type may have variable length arrays of
  unspecified size (`[*]`; `Stmt.vmStatic` gives its type as declared),
  but no bounds and no variable length array type. -/
  notVM : isVMTy g.type.ty = false ∨
    (g.linkage = .none ∧ isVLATy g.type.ty = false ∧ typeBounds g.type.ty = [])

/-- The environment of a function body: its parameters and locals, the
parameters in scope, its return type, and the labels of its body. -/
def Env.ofFunction (t : Target) (p : Program) (f : FunctionDecl) (b : FunctionBody) : Env :=
  { target := t, prog := p, vars := b.params.toList.map (·.var) ++ b.locals.toList,
    scope := b.params.toList.map (·.var.name), ret := f.type.ret, variadic := f.type.variadic,
    inlineOnly := f.definition == .inlineOnly, labels := labelsOf [] [b.body],
    fnSymbol := some f.symbol, fnLabels := labelsOf [] [b.body] }

/-- A type that can be an array element type (6.7.6.2p1): a complete
object type, or a variable length array type whose own element type can
be one. -/
def arrayElemOK (t : Target) (p : Program) : CType → Bool
  | .array (.mk e _ _) (.variable _) => (sizeOfTy t p e).isSome || arrayElemOK t p e
  | .array (.mk e _ _) (.fixed _) => (sizeOfTy t p e).isSome || (isVLATy e && arrayElemOK t p e)
  | ty => (sizeOfTy t p ty).isSome

mutual
/-- The locals an expression refers to (first component) and the bounds
it sets (second: those of its `vlaBoundExpr`s and of the `vlaBound`s of
its statement expressions), onto `acc`. -/
def entryInfoE (acc : List String × List String) : Expr → List String × List String
  | .mk n _ _ _ => entryInfoN acc n
def entryInfoN (acc : List String × List String) : ExprNode → List String × List String
  | .var (.local x) => (x :: acc.1, acc.2)
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e | .atomicLoad e _ _ =>
    entryInfoE acc e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ =>
    entryInfoE (entryInfoE acc a) b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ =>
    entryInfoE (entryInfoE (entryInfoE acc a) b) c
  | .vmPtrIncDec _ _ a b => entryInfoE (entryInfoE acc a) b
  -- A type name's bound, set by the comma.
  | .vlaBoundExpr x a b => let (r, w) := entryInfoE acc a; entryInfoE (r, x :: w) b
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .call f ⟨args⟩ _ _ => entryInfoEs (entryInfoE acc f) args
  | .builtin _ ⟨args⟩ _ _ => entryInfoEs acc args
  | .compoundLit _ ⟨steps⟩ => entryInfoIs acc steps
  | .stmtExpr _ ⟨body⟩ v => entryInfoO (entryInfoSs acc body) v
def entryInfoO (acc : List String × List String) : Option Expr → List String × List String
  | none => acc
  | some e => entryInfoE acc e
def entryInfoEs (acc : List String × List String) : List Expr → List String × List String
  | [] => acc
  | e :: es => entryInfoEs (entryInfoE acc e) es
def entryInfoIs (acc : List String × List String) : List InitStep → List String × List String
  | [] => acc
  | .store _ v :: ss => entryInfoIs (entryInfoE acc v) ss
  | _ :: ss => entryInfoIs acc ss
def entryInfoS (acc : List String × List String) : Stmt → List String × List String
  | .expr e => entryInfoE acc e
  | .init _ ⟨steps⟩ => entryInfoIs acc steps
  | .block _ ⟨body⟩ => entryInfoSs acc body
  | .ite c a b => entryInfoS (entryInfoS (entryInfoE acc c) a) b
  | .while c s | .switch c s => entryInfoS (entryInfoE acc c) s
  | .doWhile s c => entryInfoE (entryInfoS acc s) c
  | .for c st s _ => entryInfoS (entryInfoO (entryInfoO acc c) st) s
  | .case _ _ s | .default s | .label _ s => entryInfoS acc s
  | .ret e => entryInfoO acc e
  | .computedGoto e => entryInfoE acc e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => acc
  | .vlaBound b e => let (r, w) := entryInfoE acc e; (r, b :: w)
  | .vlaAlloc x e _ => entryInfoE (x :: acc.1, acc.2) e
  | .vlaExit _ j => entryInfoS acc j
  | .asm _ ⟨outs⟩ ⟨ins⟩ => entryInfoEs (entryInfoEs acc outs) ins
def entryInfoSs (acc : List String × List String) : List Stmt → List String × List String
  | [] => acc
  | s :: ss => entryInfoSs (entryInfoS acc s) ss
end

/-- The statements a function's entry has, with the objects they make
available to later ones (`declared`: those declared before): a
`vlaBound`; a `(void)` expression statement (which evaluates a size
expression whose bound the adjustment drops, or a `typeof` operand); a
declaration point without an initialiser (of a bound, or of a parameter
copy, in the `--emit=c` output) or of variably modified type (`vmDecl`),
which makes nothing available yet; and an
assignment to an object so declared (`--emit=c`'s copy of a parameter
whose bounds the body refers to, `a = (T)a_in;`: the conversion of a
parameter `a_in`, one of `params`), which makes it available. `none` for
any other statement. -/
def entryStmtAvail (params declared : List String) : Stmt → Option (List String)
  | .vlaBound .. => some []
  | .expr (.mk (.conv .toVoid ..) _ _ _) => some []
  | .expr (.mk (.assign (.mk (.var (.local x)) _ _ _)
      (.mk (.conv _ (.mk (.conv .lvalue (.mk (.var (.local y)) _ _ _) _ _ _) _ _ _) _ _ _) _ _ _)) _ _ _) =>
    if declared.contains x && params.contains y then some [x] else none
  | .init _ ⟨[]⟩ | .vmDecl _ => some []
  | _ => none

/-- The names an entry declaration point without an initialiser
declares. -/
def entryDeclared : Stmt → List String
  | .init x ⟨[]⟩ | .vmDecl x => [x]
  | _ => []

/-- The bounds a function's entry sets, onto `sets`: those the leading
statements of its body set (`entryStmtAvail`), at the top, in `vlaBoundExpr`s or in statement
expressions, while each refers only to the parameters and the objects
made available before it (`avail`), the bounds set before it, and the
locals it binds itself (its statement expressions', and the bounds those
set): so in parameter scope. `declared` are the objects declared before
it. -/
def entryBounds (params avail declared sets : List String) : List Stmt → List String
  | [] => sets
  | s :: r =>
    match entryStmtAvail params declared s with
    | none => sets
    | some more =>
      let (refs, nested) := entryInfoS ([], []) s
      let own := (bindersS ([], []) s).1
      if refs.all fun x => avail.contains x || more.contains x || sets.contains x || nested.contains x ||
          own.contains x then
        entryBounds params (more ++ avail) (entryDeclared s ++ declared) (nested ++ sets) r
      else sets

/-- The bounds the entry of a body sets (`entryBounds`), for the
parameters `params` and the body `s` (a block). -/
def bodyEntryBounds (params : List String) : Stmt → List String
  | .block _ ss => entryBounds params params [] [] ss.toList
  | _ => []

/-- A parameter with an outermost bound (`Param.outerBound`) has a
pointer type, possibly atomic, adjusted from an array type (6.7.6.3p7),
whose pointee can be an array element (`arrayElemOK`), so neither `void`
nor a function type; and its length is a constant or a bound that the
function's entry sets (one of `entry`, `bodyEntryBounds`), never
incomplete or unspecified. -/
def outerBoundOK (t : Target) (p : Program) (entry : List String) (pa : Param) : Bool :=
  match pa.outerBound with
  | none => true
  | some ob =>
    (match ob.len with
     | .fixed _ => true
     | .variable b => entry.contains b
     | _ => false) &&
    (match pa.var.type.ty with
     | .pointer e | .atomic (.pointer e) _ _ => arrayElemOK t p e.ty
     | _ => false)

/-- The parameters of a definition agree with its type (6.9.1): for a
prototyped type, one per parameter type, each of a type compatible with it
(6.7.6.3p15: the definition's parameter types and the composite
prototype's need not be identical, as with an enumerated type and its
compatible integer type); the
incoming type of a K&R parameter is the default promotion of its declared
type (`knrPromote`), and otherwise the declared type (6.9.1p10, 6.5.2.2p6). A parameter
with an outermost bound has a pointer type, and a variable bound is set
on entry (`outerBoundOK`). -/
def ParamsOK (t : Target) (p : Program) (f : FunctionDecl) (b : FunctionBody) : Prop :=
  (f.type.prototyped = true →
    b.params.size = f.type.params.length ∧
    ∀ pq ∈ b.params.toList.zip f.type.params, Compatible t p pq.1.incoming.ty pq.2.ty) ∧
  ∀ pa ∈ b.params.toList,
    tyOK t p pa.incoming.ty = true ∧
    pa.incoming.ty.erase =
      (if b.knr then knrPromote t p pa.var.type.ty else pa.var.type.ty).erase ∧
    outerBoundOK t p (bodyEntryBounds (b.params.toList.map (·.var.name)) b.body) pa = true

def isBlockStmt : Stmt → Bool
  | .block .. => true
  | _ => false

/-- An explicit register variable (`LocalVar.asmRegister`): of an integer,
pointer, `float` or `double` type of at most the register size, neither
`volatile` nor `const`, of its type's own alignment and without an explicit
one (`LocalVar.explicitAlign`), declared `register` (so not
`LocalVar.notRegisterable`), in a register of the target its type allows
(`AsmTarget.regVarOK`: a general register, or a floating-point one for
`float` and `double`). Every other local qualifies. -/
def regVarOKB (t : Target) (p : Program) (v : LocalVar) : Bool :=
  match v.asmRegister with
  | none => true
  | some r =>
    let float : Option Bool := match v.type.ty with
      | .float .float | .float .double => some true
      | .int _ | .enum _ | .pointer _ => some false
      | _ => none
    match float with
    | some fl => !v.type.quals.volatile && !v.type.quals.const && v.type.quals.align == 0 &&
        v.explicitAlign.isNone && !v.notRegisterable && alignOfTy t p v.type.ty == some v.align &&
        (sizeOfTy t p v.type.ty).any (· ≤ t.asm.regOperandSize) && t.asm.regVarOK fl r
    | none => false

/-- A function body: unique names for its automatic objects (PLAN.md,
*Names*), each of a complete object type (6.7p7, 6.9.1p7) or a variable
length array type (allocated by `vlaAlloc`); parameters that
agree with the type; label names unique in the function (6.8.1p3), and
each local bound by one block or statement expression; and a well-typed
body, which is a block. -/
structure FunctionBodyWT (t : Target) (p : Program) (f : FunctionDecl) (b : FunctionBody) : Prop where
  namesUnique : ((Env.ofFunction t p f b).vars.map (·.name)).Nodup
  varTypes : ∀ v ∈ (Env.ofFunction t p f b).vars,
    tyOK t p v.type.ty = true ∧ (isCompleteObj t p v.type.ty = true ∨ isVLATy v.type.ty = true)
  /-- No parameter is an explicit register variable, and each local that is
  one is as `regVarOKB` says. -/
  regVars : (∀ pa ∈ b.params.toList, pa.var.asmRegister.isNone = true) ∧
    ∀ v ∈ b.locals.toList, regVarOKB t p v = true
  params : ParamsOK t p f b
  labelsUnique : ((Env.ofFunction t p f b).labels.map Prod.fst).Nodup
  /-- Each local is bound by one block or statement expression of the body,
  and each label defined once, across sibling scopes and statement
  expressions too (PLAN.md, *Names*; 6.8.1p3). -/
  bindersUnique : (bodyBinders b.body).1.Nodup ∧ (bodyBinders b.body).2.Nodup
  isBlock : isBlockStmt b.body = true
  /-- Each `for` with a first clause ends the body of a block, which holds
  the clause (`forInitsS`). -/
  forInits : forInitsS b.body = true
  /-- The buffer forms of the atomic nodes have the results their
  semantics gives (`bufferFormsS`). -/
  bufferForms : bufferFormsS b.body = true
  body : StmtWT (Env.ofFunction t p f b) b.body

/-- A function: its type resolves; it has a body only if the translation
unit defines it; the body is well typed. -/
structure FunctionWT (t : Target) (p : Program) (f : FunctionDecl) : Prop where
  type : tyOK t p (.function f.type) = true
  bodyIsDef : f.body.isSome → f.definition ≠ .none
  body : ∀ b, f.body = some b → FunctionBodyWT t p f b

/-- Every symbol the program defines or refers to: objects, functions and
string literal arrays. -/
def allSymbols (p : Program) : List String :=
  p.globals.toList.map (·.symbol) ++ p.functions.toList.map (·.symbol) ++
    p.strings.toList.map (·.symbol)

/-- No entry of the program with linkage has the C name `n`: an entry of
`Program.sharedGlobals` or `Program.sharedFunctions` is another C name of
its symbol (decision 39), not a second declaration of an entry's name. -/
def nameUnused (p : Program) (n : String) : Bool :=
  !p.globals.any (fun o => o.linkage != .none && o.name == n) && !p.functions.any (·.name == n)

/-- An entry of `Program.sharedGlobals` is another name of an object's
symbol: an object of the program has the symbol (the entry the symbol's
storage and definition are), the entry is a declaration only (an object's
symbol has at most one definition, the entry's), and its name is not an
entry's. -/
def sharedGlobalOK (p : Program) (g : GlobalVar) : Bool :=
  p.globals.any (·.symbol == g.symbol) && g.status == .declaration && g.init.isNone &&
    nameUnused p g.name

/-- An entry of `Program.sharedFunctions` is another name of a function's
symbol: a function of the program has the symbol, the entry defines no
symbol (a declaration, or an inline definition, C11 6.7.4p7, which emits
none), and its name is not an entry's. -/
def sharedFunctionOK (p : Program) (f : FunctionDecl) : Bool :=
  p.functions.any (·.symbol == f.symbol) && (f.definition == .none || f.definition == .inlineOnly) &&
    nameUnused p f.name

/-- The `WellTyped` judgement for a program elaborated for target `t`. -/
structure WellTyped (t : Target) (p : Program) : Prop where
  target : p.target = t.name
  /-- Symbols are unique, so `VarRef.global` resolves to one entity. -/
  symbolsUnique : (allSymbols p).Nodup
  composites : ∀ C ∈ p.composites.toList, CompositeWF t p C
  acyclic : CompositesAcyclic p
  enums : ∀ e ∈ p.enums.toList, EnumWF t e
  strings : ∀ s ∈ p.strings.toList, StringWF t s
  globals : ∀ g ∈ p.globals.toList, GlobalWT t p g
  functions : ∀ f ∈ p.functions.toList, FunctionWT t p f
  /-- The other C names of the symbols (decision 39): their names are
  distinct, so a reference through one resolves to one entity, and each is
  well typed as an entry is (the body of an inline definition among them
  included). -/
  sharedNames : (p.sharedGlobals.toList.map (·.name) ++ p.sharedFunctions.toList.map (·.name)).Nodup
  sharedGlobals : ∀ g ∈ p.sharedGlobals.toList, GlobalWT t p g
  sharedFunctions : ∀ f ∈ p.sharedFunctions.toList, FunctionWT t p f
  /-- Each other name is of a symbol of an entry of its kind, defines
  nothing itself, and is not an entry's name (`sharedGlobalOK`,
  `sharedFunctionOK`). -/
  sharedGlobalsOK : ∀ g ∈ p.sharedGlobals.toList, sharedGlobalOK p g = true
  sharedFunctionsOK : ∀ f ∈ p.sharedFunctions.toList, sharedFunctionOK p f = true
  /-- The types of the file-scope typedef names (which tools, and the layout
  output, name types by) refer to existing composites and enums. -/
  typedefs : ∀ td ∈ p.typedefs.toList, tyOK t p td.2.ty = true
  /-- Each object of variably modified type (a lifted block-scope `static`,
  `GlobalWT.notVM`) is declared by exactly one `vmStatic` statement, which
  begins its scope in its block (and gives its declared type). -/
  vmStatics : ∀ g ∈ p.globals.toList, isVMTy g.type.ty = true → (programVMStatics p).count g.symbol = 1
  /-- The bytes of a file-scope `asm` that is not UTF-8 (`asmBytesOK`, as
  for an `asm` statement). -/
  fileAsms : ∀ a ∈ p.fileAsms.toList, asmBytesOK a.template a.bytes = true

end LeanCFrontend.Check
