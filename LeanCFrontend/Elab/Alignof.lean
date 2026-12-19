/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Declare

/-!
# GNU `__alignof__` of an expression

GCC 14 folds `__alignof__ e` (x86-64 and AArch64) to the alignment of the
declaration `e` designates, as written there, rather than to that of `e`'s
type (#350, #356). The rule, found by black-box tests of GCC (docs/AST.md,
*Operators*, `alignofType`):

- a declared object (`x`): the alignment its declarations give it there
  (`declaredGlobalAlign`, `LocalVar.align`);
- a member (`x.m`, `p->m`, whatever `x` and `p` are): the alignment the
  member was placed at (`Member.align`);
- an indirection `*P` (also `P[i]`, which is `*(P + i)`): GCC strips from
  `P` the conversions that do not change the value (between pointer types,
  and through integer types as wide as a pointer or wider), the pointer
  additions of 0 and the runs of pointer additions whose offsets add up to
  0, and the address-of operators of indirections (`&*Q` is `Q`). When
  what remains is the address of an lvalue `X` (`&X`, or the array or
  function `X` decayed) whose type is the type `*P` has, `*P` is `X`, and
  the rule applies to `X`. Otherwise the value is the larger of the
  alignment of `*P`'s type and of the type the pointer that remains points
  to (`*(char *)p`, for `long *p`, is 8);
- any other expression (an rvalue, a compound or string literal): the
  alignment of its type, with the alignment of an aligned type
  (`Quals.align`) that GCC keeps on a value: a read has the type of the
  object, as written (`(0, t)` is 16 for `L16 t`, with `typedef long L16
  __attribute__((aligned(16)))`, but 8 for `long t
  __attribute__((aligned(16)))`); `+`, `-` and `~` have that of their
  operand, promoted; the comma operator, that of its right operand; an
  assignment, increment or decrement, that of the object assigned; a
  call, the result type its function was declared with. A cast, a
  comparison or a logical operator has a type without one.

The frontend cannot always tell what GCC does with an indirection or a
value; there the elaborator rejects the query (`unsupported.alignof-expr`, or
`profile.alignof-expr` when the profile rejects the class
`ProfileFeature.alignofExpr`), unless every reading gives the same value:

- GCC folds `*(T *)&X` to `X` only when `T` is the same type node as `X`'s
  declared type, which depends on the typedef names each was written with
  (`*(long *)&x` is `x` for `long x`, not for `L x` with `typedef long L`),
  and the AST does not record them;
- an offset that is not an integer constant expression may be one GCC
  folds to 0 (`i & 0`, `p + i - i`) or not (`0 * i`, `i - i`); one that is
  the value of an object (`(&x)[i]`) it never folds;
- GCC 14 also merges constant offsets across a conversion
  (`(char *)(p + 1) - sizeof *p` is `p`), where GCC 15 does not.
- the value of an arithmetic or conditional operator has an operand's
  aligned type when GCC finds the operands' types to be the same type
  node, after the promotions, which again depends on the typedef names
  (`t + u` is 16 for `L16 t, u`, `t + 1L` is 8) and on the operands'
  order (`i + j` is 16 for `int i` and `I16 j`, an aligned `int`, and `j
  + i` is 4): every reading of such an expression with an operand of an
  aligned type is rejected when they disagree;
- the function type does not keep the alignment of its result type, so a
  call of a function of a type compatible with one declared with an
  aligned result type (`State.alignedResults`) is rejected.
-/

namespace LeanCFrontend.Elab

open LeanCFrontend.Ast (QualType CType ConvKind ExprNode VarRef)

/-- The alignment of the type `q` as the value of an `alignofType` node
gives it (`Check.alignofValue`): `none` for an incomplete type. -/
def typeAlignOf? (s : State) (q : QualType) : Option Nat :=
  match q.ty with
  | .void => some 1
  | .function _ => some s.target.functionAlign
  | _ => qualAlign? s q

/-- The alignment GCC gives the type `q` as the target of a pointer:
1 for `void` and an incomplete structure or union, `Target.functionAlign` for
a function type, the element's for an array (incomplete ones included),
with the alignments of aligned types. -/
partial def pointeeAlign (s : State) (q : QualType) : Nat :=
  match q.ty with
  | .void => max 1 q.quals.align
  | .function _ => max (s.target.functionAlign) q.quals.align
  | .array e _ => max (pointeeAlign s e) q.quals.align
  | _ => (qualAlign? s q).getD (max 1 q.quals.align)

/-- The alignment the object or member `x` designates was declared with,
when `x` is a declared object or a member (the cases of the rule above that
do not depend on `x`'s type). -/
def declaredAlign? (st : State) (x : AExpr) : Option Nat :=
  match x.node with
  | .var (.global sym _) =>
    let byKey := (List.range st.globals.size).find? (linkKey false · == sym)
    let i? := byKey <|> (List.range st.globals.size).find? (fun i => st.globals[i]!.symbol == sym)
    i?.bind fun i => st.globals[i]?.map (declaredGlobalAlign st i)
  | .var (.local n) => (st.fn.bind fun c => c.locals.find? (·.name == n)).map (·.align)
  | .member _ cid i => (st.composites[cid]?.bind (·.members[i]?)).map (·.align)
  | _ => none

/-- One step down the pointer operand of an indirection, from the top. -/
inductive PtrStep where
  /-- A conversion GCC strips: one that does not change the value. -/
  | conv
  /-- A pointer addition: its offset in bytes, modulo 2^64, when it is an
  integer constant expression. -/
  | add (bytes : Option Int)
  deriving Inhabited, BEq

/-- The width of the integer type `t` on the target, if it is one. -/
def intTypeWidth? (s : State) (t : CType) : Option Nat :=
  match t with
  | .int k => some (s.target.intWidth k)
  | _ => none

/-- Whether the conversion `kind` from `x` to the type `to` is one GCC
strips from a pointer: between pointer types, or between a pointer and an
integer type, or two integer types, at least as wide as a pointer (an
integer as wide or wider holds the pointer's value, `(T *)(long)p`; a
narrower one, or `_Bool`, does not). -/
def nopPtrConv (s : State) (kind : ConvKind) (x : AExpr) (to : QualType) : Bool :=
  let w := 8 * s.target.pointer.size
  let wide (t : CType) : Bool := t.isPointer || (intTypeWidth? s t).any (· ≥ w)
  match kind with
  | .pointerToPointer | .pointerToInt | .intToPointer | .cast =>
    wide x.ty.ty && wide to.ty && (x.ty.ty.isPointer || to.ty.isPointer ||
      (x.ty.ty.isInteger && to.ty.isInteger))
  | _ => false

/-- The pointer operand `p` of an indirection, as GCC folds it: the steps
from the top (each with the expression it is), and what remains below them. -/
partial def ptrWalk (s : State) (p : AExpr) (acc : Array (PtrStep × AExpr) := #[]) :
    Array (PtrStep × AExpr) × AExpr :=
  let p := p.unparen
  match p.rawNode with
  | .conv kind x _ _ =>
    if nopPtrConv s kind x p.ty then ptrWalk s x (acc.push (.conv, p))
    -- `X` decayed, with `X` an indirection `*Q`, is `Q` converted.
    else if kind == .arrayDecay then
      match x.unparen.rawNode with
      | .deref q _ => ptrWalk s q (acc.push (.conv, p))
      | _ => (acc, p)
    else (acc, p)
  | .ptrAdd q i sz sub =>
    let bytes := match (evalIntConstExpr s i.toAstConst).run false with
      | .ok (v, _) => some ((if sub then -v else v) * sz % 2 ^ 64)
      | .error _ => none
    ptrWalk s q (acc.push (.add bytes, p))
  | .vmPtrAdd q _ _ _ => ptrWalk s q (acc.push (.add none, p))
  -- `&*Q` is `Q`.
  | .addrOf x =>
    match x.unparen.rawNode with
    | .deref q _ => ptrWalk s q acc
    | _ => (acc, p)
  -- What remains: also a cast to a variably modified type (`vmTypeName`,
  -- which evaluates its bounds), which GCC does not strip:
  -- `*(char *)(long (*)[n])p` is 8 for any `p`.
  | _ => (acc, p)

/-- The offset of an addition, as `ptrStop` reads it (`zero`: one that is
not a constant counts as 0); 0 for any other step. -/
def stepOffset (zero : Bool) : PtrStep → Option Int
  | .add b => if zero then some (b.getD 0) else b
  | _ => some 0

/-- Whether a known sum of offsets is 0, modulo 2^64. -/
def offsetZero (o : Option Int) : Bool := o.map (· % 2 ^ 64 == 0) == some true

/-- The number of additions at the head of `l` (a run), and their sum. -/
def addRun (zero : Bool) : List PtrStep → Nat × Option Int
  | s@(.add _) :: r =>
    let (n, t) := addRun zero r
    (n + 1, t.bind fun a => (stepOffset zero s).map (a + ·))
  | _ => (0, some 0)

/-- GCC 14's merging of the constant additions on either side of
conversions (`(char *)(p + 1) - 8` is `p` converted, `(char *)(p + 1) + 8`
is `p + 2` converted): from the steps `l` after a run of additions of known
sum `t` that starts at the index `start`, with `l` at the index `i`. Either
everything merged adds up to 0, and the folding goes on at the index it
returns (`.inl`), or it stops at the start of the last run merged (`.inr`),
whose pointer type the merged addition has. -/
partial def mergeRuns (zero : Bool) (l : List PtrStep) (i : Nat) (t : Int) (start : Nat) : Nat ⊕ Nat :=
  let convs := (l.takeWhile (· == .conv)).length
  let rest := l.drop convs
  match rest with
  | .add _ :: _ =>
    let (n, u) := addRun zero rest
    match u with
    | some u =>
      let t' := t + u
      if offsetZero (some t') then .inl (i + convs + n)
      else mergeRuns zero (rest.drop n) (i + convs + n) t' (i + convs)
    | none => .inr start
  | _ => .inr start

/-- Where GCC's folding of the steps `l` stops, counted from `i`, the index
of the head of `l` (the total number of steps for the expression below them
all): it passes conversions, and runs of additions (consecutive, with no
conversion between) whose offsets add up to 0. With `zero`, an offset that
is not a constant counts as 0; with `span`, constant additions on either
side of conversions merge (`mergeRuns`, GCC 14). -/
partial def ptrStopFrom (zero span : Bool) : List PtrStep → Nat → Nat
  | [], i => i
  | .conv :: r, i => ptrStopFrom zero span r (i + 1)
  | l@(.add _ :: _), i =>
    let (n, t) := addRun zero l
    if offsetZero t then ptrStopFrom zero span (l.drop n) (i + n)
    else if span then
      match t with
      | some t =>
        match mergeRuns zero (l.drop n) (i + n) t i with
        | .inl j => ptrStopFrom zero span (l.drop (j - i)) j
        | .inr k => k
      | none => i
    else i

/-- `ptrStopFrom` of all the steps `st`. -/
def ptrStop (st : Array PtrStep) (zero span : Bool) : Nat :=
  ptrStopFrom zero span st.toList 0

/-- Whether the integer expression `e` is the value of an object, with
integer conversions and unary arithmetic applied: GCC does not fold it to
a constant. -/
partial def offsetReadsObject (e : AExpr) : Bool :=
  match e.unparen.rawNode with
  | .conv .lvalue _ _ _ => true
  | .conv .intPromotion x _ _ | .conv .usualArith x _ _ | .conv .cast x _ _
  | .conv .assign x _ _ | .unary _ _ x => x.ty.ty.isInteger && offsetReadsObject x
  | _ => false

mutual

/-- The values GCC may give `__alignof__ x` (the rule of the module
docstring), for the lvalue `x`, without the bit-field rules: one value
when the frontend can tell, otherwise each value a reading gives. -/
partial def alignofCandidates (x : AExpr) (pos : SrcPos) : ElabM (Array Nat) := do
  let x := x.unparen
  let st ← get
  if let some a := declaredAlign? st x then return #[a]
  match x.rawNode with
  | .deref p _ => derefCandidates p x.ty pos
  | _ => if x.cat == .lvalue then return #[← typeAlignment x.ty pos] else valueCandidates x pos

/-- The values GCC may give `__alignof__ *p`, of type `ety`. -/
partial def derefCandidates (p : AExpr) (ety : QualType) (pos : SrcPos) : ElabM (Array Nat) := do
  let st ← get
  let outer ← typeAlignment ety pos
  let (steps, base) := ptrWalk st p
  let kinds := steps.map (·.1)
  let nodeAt (j : Nat) : AExpr := if h : j < steps.size then steps[j].2 else base
  let noFold (q : AExpr) : Nat := match q.ty.ty with
    | .pointer t => max outer (pointeeAlign st t)
    | _ => outer
  -- GCC folds an offset that is not a constant to 0 in some cases (`i & 0`,
  -- and `+ i - i` across two additions), never one that reads an object
  -- (`(&x)[i]`, with conversions or `-` applied).
  let nonconst := steps.filter (·.1 matches .add none)
  let hasNonconst := nonconst.size ≥ 2 || nonconst.any fun (_, n) =>
    match n.unparen.rawNode with
    | .ptrAdd _ i _ _ | .vmPtrAdd _ i _ _ => !offsetReadsObject i
    | _ => true
  let mut out : Array Nat := #[]
  for zero in (if hasNonconst then [false, true] else [false]) do
    for span in [false, true] do
      let j := ptrStop kinds zero span
      let q := nodeAt j
      let mut vs : Array Nat := #[noFold q]
      if j == steps.size then
        let target? : Option AExpr := match base.unparen.rawNode with
          | .addrOf y => some y
          | .conv .arrayDecay y _ _ | .conv .functionDecay y _ _ => some y
          | _ => none
        if let some y := target? then
          if QualType.same ety y.ty then
            -- `*P` is `y`; through a cast, only if the cast names the type
            -- with the typedef names of `y`'s declaration, which GCC
            -- requires and the AST does not record.
            vs := (if kinds.any (· == .conv) then vs else #[]) ++ (← alignofCandidates y pos)
      for v in vs do
        if !out.contains v then out := out.push v
  return out

/-- The alignment of the type `t` (`alignOfType`). -/
partial def typeAlignment (t : QualType) (pos : SrcPos) : ElabM Nat := alignOfType t pos

/-- The values GCC may give `__alignof__ e`, for the rvalue `e` (the
module docstring, *any other expression*): the alignment of the type GCC
gives the value, which keeps an aligned type (`Quals.align`, a typedef's
`aligned`) where the value's type is an operand's, as written. One value
when the frontend can tell, otherwise each value a reading gives. -/
partial def valueCandidates (e : AExpr) (pos : SrcPos) : ElabM (Array Nat) := do
  let e := e.unparen
  let natural ← typeAlignment e.ty pos
  -- The value of an arithmetic or conditional operator has the type of an
  -- operand when GCC finds both operands' types the same type node (or one
  -- converted to the other's), which depends on the typedef names each was
  -- written with (`t + u` keeps the alignment of `L16 t, u`, `t + m` does
  -- not for `M16 m` with `M16` another such typedef), and on the order of
  -- the operands after the promotions (`i + j` keeps that of `I16 j`, for
  -- `int i`, where `j + i` does not).
  let mixed (xs : List AExpr) : ElabM (Array Nat) := do
    let mut out : Array Nat := #[natural]
    for x in xs do
      for v in ← valueCandidates x pos do
        if !out.contains v then out := out.push v
    return out
  match e.rawNode with
  -- A read has the object's type, as written (`(0, t)` keeps the
  -- alignment of `L16 t`, not that of an object declared with `aligned`).
  | .conv .lvalue y _ _ => return #[← typeAlignment y.ty pos]
  -- `+`, `-`, `~` have the type of the operand (promoted, when it is).
  | .unary _ _ x => valueCandidates x pos
  | .comma _ r => valueCandidates r pos
  -- An assignment, compound assignment, increment or decrement has the type
  -- of the object it assigns.
  | .assign l _ | .compoundAssign _ _ l .. | .incDec _ _ l .. | .ptrIncDec _ _ l _
  | .ptrCompoundAssign l .. | .intPtrAddAssign l .. | .vmPtrCompoundAssign l ..
  | .vmPtrIncDec _ _ l _ => return #[← typeAlignment l.ty pos]
  -- A call has the result type, as declared, whose alignment the function
  -- type does not keep (`State.alignedResults`); where the function's
  -- declarations disagree, GCC keeps the first's (`L f (void); long f
  -- (void);` keeps it, `long f (void); L f (void);` does not), and the
  -- result of `c ? p : q` that of `p`'s type.
  | .call _ _ ft _ =>
    let st ← get
    let mut out : Array Nat := #[natural]
    for (g, a) in st.alignedResults do
      if compatibleFun st ft g && !out.contains a then out := out.push a
    return out
  | .arith _ _ l r _ | .ptrAdd l r _ _ | .vmPtrAdd l r _ _ | .cond _ l r => mixed [l, r]
  | .stmtExpr _ _ (some v) => mixed [v]
  -- A conversion, a cast (to the type without its alignment), a comparison
  -- and the rest: the alignment of the value's type.
  | _ => return #[natural]

end

end LeanCFrontend.Elab
