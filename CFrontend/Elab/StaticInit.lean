/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Declare

/-!
# Resolved initialisers, constant folding and static data

An initialiser list is first resolved (designators and brace elision, in
`Elab/Body.lean`) into an `ITree` that follows the object's type. This file
turns an `ITree` into the AST's forms:

- for automatic objects, a designator-free sequence of `InitStep`s in
  layout order, with zero-filling explicit;
- for static and thread storage, a typed `StaticInit` whose scalars are
  folded constants or address constants, and the flattened `DataItem`
  list.

Arithmetic constant expressions are folded exactly: integers with the
target's wrap-around, floating values on rationals and rounded once.
-/

namespace CFrontend.Elab

open CFrontend.Ast (QualType CType Composite Member ExprNode ConvKind ArithKind ArithOp
  VarRef InitStep SubobjectStep StaticInit DataItem)

/-- An initialiser with designators and brace elision resolved. -/
inductive ITree where
  /-- Not explicitly initialised: zero for static storage, and zero for
  the remaining members of an initialised automatic aggregate. -/
  | none
  /-- A scalar, or a whole structure or union, already converted to the
  subobject's unqualified type; `source` is the value before that implicit
  conversion (for the `constexpr` checks, which treat an explicit cast in
  the source as part of the expression). -/
  | expr (e : AExpr) (source : AExpr)
  /-- A character array initialised from a string literal's code units
  (including the terminating null, which may not fit). -/
  | string (units : Array Nat)
  /-- An array: the initialised elements, as disjoint inclusive ranges
  `(lo, hi, init)` in increasing order. Every element of a range has the
  same initialiser (a GNU range designator gives one); elements outside
  the ranges are not explicitly initialised. The tree is thus proportional
  to the initialiser, not to the array. -/
  | arr (entries : Array (Nat × Nat × ITree))
  /-- A structure, one entry per member. -/
  | struct (members : Array ITree)
  /-- A union with member `idx` initialised. -/
  | uni (idx : Nat) (t : ITree)
  deriving Inhabited

namespace ITree

def isNone : ITree → Bool
  | .none => true
  | _ => false

end ITree

/-! ## Side effects -/

/-- Whether evaluating an expression may have a side effect: an
assignment, increment, call, volatile access or statement expression. -/
partial def hasSideEffects (e : AExpr) : Bool :=
  e.ty.quals.volatile ||
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ => false
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x => hasSideEffects x
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => hasSideEffects a || hasSideEffects b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b =>
    hasSideEffects c || hasSideEffects a || hasSideEffects b
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .incDec .. | .ptrIncDec ..
  | .call .. | .builtin .. | .stmtExpr .. => true
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => true
  | .compoundLit _ steps => steps.any fun
    | .store _ v => hasSideEffects v
    | _ => false

/-! ## Arithmetic constants -/

/-- A folded arithmetic value. -/
inductive CVal where
  | int (v : Int)
  /-- A floating value: the bit pattern in the given format. -/
  | flt (fmt : Float.Format) (bits : Nat)
  /-- A complex value: the bit patterns of its parts in the given format. -/
  | cpx (fmt : Float.Format) (re im : Nat)
  deriving Inhabited

/-- The exact value of a finite floating bit pattern. -/
def exactOf (fmt : Float.Format) (bits : Nat) : Option Float.Exact :=
  (Float.decode fmt bits).map (·.toExact)

/-! IEEE special values: GCC folds arithmetic on infinities and NaNs as
the target computes it, the default NaN being quiet with an empty payload. -/

def isNaN (fmt : Float.Format) (bits : Nat) : Bool := bits % 2 ^ (fmt.width - 1) > fmt.infBits

/-- The quiet bit of a NaN. -/
def quietBit (fmt : Float.Format) : Nat := 2 ^ (fmt.precision - 2)

/-- The NaN an invalid operation produces. -/
def defaultNaN (fmt : Float.Format) (negative : Bool) : Nat :=
  (if negative then 2 ^ (fmt.width - 1) else 0) + fmt.infBits + quietBit fmt

/-- A NaN operand, quietened, as the result. -/
def quieten (fmt : Float.Format) (bits : Nat) : Nat := bits ||| quietBit fmt

/-- A NaN converted between formats: the sign kept, the payload's leading
bits kept, quiet. -/
def convertNaN (src dst : Float.Format) (bits : Nat) : Nat :=
  let payload := bits % 2 ^ (src.precision - 1)
  let p := if dst.precision ≥ src.precision then payload * 2 ^ (dst.precision - src.precision)
    else payload / 2 ^ (src.precision - dst.precision)
  (if Float.isNegative src bits then 2 ^ (dst.width - 1) else 0) + dst.infBits + (p ||| quietBit dst)

def isZeroBits (fmt : Float.Format) (bits : Nat) : Bool := bits % 2 ^ (fmt.width - 1) == 0

/-- An infinity of the given sign. -/
def infOf (fmt : Float.Format) (negative : Bool) : Nat :=
  if negative then Float.negate fmt fmt.infBits else fmt.infBits

/-- A zero of the given sign. -/
def zeroOf (fmt : Float.Format) (negative : Bool) : Nat :=
  if negative then 2 ^ (fmt.width - 1) else 0

/-- Floating `+`, `-`, `*` or `/` on two values of format `f`, with IEEE
results for infinities, NaNs and division by zero; `none` for another
operator. -/
def fltArith (f : Float.Format) (op : ArithOp) (a b : Nat) : Option Nat := do
  let negA := Float.isNegative f a
  let negB := Float.isNegative f b
  if isNaN f a then return quieten f a
  if isNaN f b then return quieten f b
  let infA := Float.isInf f a
  let infB := Float.isInf f b
  match op with
  | .add | .sub =>
    let (b, negB) := if op == .sub then (Float.negate f b, !negB) else (b, negB)
    if infA && infB then return (if negA == negB then a else defaultNaN f false)
    if infA then return a
    if infB then return b
    let x ← exactOf f a
    let y ← exactOf f b
    return (Float.ofExact f (x.add y) (negA && negB)).bits
  | .mul =>
    if (infA && isZeroBits f b) || (isZeroBits f a && infB) then return defaultNaN f (negA != negB)
    if infA || infB then return infOf f (negA != negB)
    let x ← exactOf f a
    let y ← exactOf f b
    return (Float.ofExact f (x.mul y) (negA != negB)).bits
  | .div =>
    if (infA && infB) || (isZeroBits f a && isZeroBits f b) then return defaultNaN f (negA != negB)
    if infA then return infOf f (negA != negB)
    if infB then return zeroOf f (negA != negB)
    if isZeroBits f b then return infOf f (negA != negB)
    let x ← exactOf f a
    let y ← exactOf f b
    return (Float.ofExact f (x.div y) (negA != negB)).bits
  | _ => none

/-- The order of two floating values of format `f`; `none` when either
is a NaN (unordered). -/
def fltCompare (f : Float.Format) (a b : Nat) : Option Ordering := do
  if isNaN f a || isNaN f b then none
  -- Infinities as ±1 beyond every finite value; zeros of either sign equal.
  let key (x : Nat) : Int × Float.Exact :=
    if Float.isInf f x then (if Float.isNegative f x then -1 else 1, ⟨0, 1⟩)
    else (0, (exactOf f x).getD ⟨0, 1⟩)
  let (ka, xa) := key a
  let (kb, xb) := key b
  if ka != kb then return compare ka kb
  if xa.lt xb then return .lt
  if xb.lt xa then return .gt
  return .eq

/-- Whether a value is zero, for `!`, `&&`, `||`, `?:` and `_Bool`. -/
def CVal.isZero : CVal → Bool
  | .int v => v == 0
  | .flt fmt bits => bits % 2 ^ (fmt.width - 1) == 0
  | .cpx fmt re im => isZeroBits fmt re && isZeroBits fmt im

/-- A floating value converted between formats (C11 6.3.1.5): exact or
rounded to nearest, infinities and NaNs kept. -/
def fltConvert (src dst : Float.Format) (bits : Nat) : Nat :=
  if Float.isInf src bits then infOf dst (Float.isNegative src bits)
  else if isNaN src bits then convertNaN src dst bits
  else match exactOf src bits with
    | some x => (Float.ofExact dst x (Float.isNegative src bits)).bits
    | none => convertNaN src dst bits

/-- Whether a floating value is finite. -/
def isFiniteBits (f : Float.Format) (bits : Nat) : Bool := !Float.isInf f bits && !isNaN f bits

/-- `x` rounded to `prec` significant bits, to nearest (ties to even),
with an unbounded exponent range. -/
def roundToPrecision (prec : Nat) (x : Float.Exact) : Float.Exact :=
  if x.num == 0 then x else
  let n := x.num.natAbs
  let e := Float.floorLog2 n x.den
  -- |x| = m · 2^(e + 1 - prec) with `m` of `prec` bits, rounded.
  let sh : Int := (prec : Int) - 1 - e
  let m := if sh ≥ 0 then Float.divRoundEven (n * 2 ^ sh.toNat) x.den
    else Float.divRoundEven n (x.den * 2 ^ (-sh).toNat)
  let v : Float.Exact := if sh ≥ 0 then ⟨m, 2 ^ sh.toNat⟩ else ⟨m * 2 ^ (-sh).toNat, 1⟩
  if x.num < 0 then { v with num := -v.num } else v

/-- A part of a folded complex product or quotient: GCC rounds the exact
value to the format's precision with an unbounded exponent range, and
then to the format, so a subnormal part is rounded twice (black-box
tests). -/
def roundPart (f : Float.Format) (x : Float.Exact) (negZero : Bool) (twice : Bool := true) : Nat :=
  (Float.ofExact f (if twice then roundToPrecision f.precision x else x) negZero).bits

/-- An exact sum `p + q` of two exact values that are the products
`p` (sign `sp` when zero) and `q` (sign `sq`), rounded once to `f`; the
sign of an exact zero is IEEE's for round to nearest: negative only when
both are negative zeros. -/
def roundSum (f : Float.Format) (p q : Float.Exact) (sp sq : Bool) (twice : Bool := true) : Nat :=
  let negZero := p.isZero && q.isZero && sp && sq
  roundPart f (p.add q) negZero twice

/-- An exact value with the sign of a zero: its own sign, or `neg` when
zero. -/
def signOf (x : Float.Exact) (neg : Bool) : Bool := if x.isZero then neg else x.num < 0

/-- The product or quotient of two complex constants with finite parts,
folded exactly as GCC folds them (`docs/AST.md`, *Static and thread
storage*): each part rounded once, overflowing to an infinity, the sign of a
zero part as IEEE arithmetic on the exact products gives it. `none` for a
division by zero. -/
def cpxMulDiv (f : Float.Format) (div : Bool) (a b c d : Nat) (twice : Bool := true) :
    Option (Nat × Nat) := do
  let ea ← exactOf f a
  let eb ← exactOf f b
  let ec ← exactOf f c
  let ed ← exactOf f d
  let sa := Float.isNegative f a
  let sb := Float.isNegative f b
  let sc := Float.isNegative f c
  let sd := Float.isNegative f d
  let ac := ea.mul ec
  let bd := eb.mul ed
  let ad := ea.mul ed
  let bc := eb.mul ec
  let neg (x : Float.Exact) : Float.Exact := { x with num := -x.num }
  if !div then
    -- `(ac - bd) + (ad + bc)i`
    let re := roundSum f ac (neg bd) (sa != sc) (!(sb != sd)) twice
    let im := roundSum f ad bc (sa != sd) (sb != sc) twice
    return (re, im)
  else
    -- `((ac + bd) + (bc - ad)i) / (c² + d²)`
    let den := (ec.mul ec).add (ed.mul ed)
    if den.isZero then none
    let nre := ac.add bd
    let nim := bc.add (neg ad)
    let zre := ac.isZero && bd.isZero && (sa != sc) && (sb != sd)
    let zim := bc.isZero && ad.isZero && (sb != sc) && !(sa != sd)
    let re := roundPart f (nre.div den) (signOf nre zre) twice
    let im := roundPart f (nim.div den) (signOf nim zim) twice
    return (re, im)

/-- Whether every part of the exact product or quotient of two complex
constants with finite parts, rounded to the format's precision with an
unbounded exponent range, is representable in the format: then rounding it
again to the format changes nothing. GCC folds such an operation in a
function body, and leaves any other to run time, including a part that
underflows to zero (black-box tests, `docs/AST.md`). -/
def cpxMulDivExact (f : Float.Format) (div : Bool) (a b c d : Nat) : Bool := Id.run do
  let some ea := exactOf f a | return false
  let some eb := exactOf f b | return false
  let some ec := exactOf f c | return false
  let some ed := exactOf f d | return false
  let neg (x : Float.Exact) : Float.Exact := { x with num := -x.num }
  let parts : List Float.Exact :=
    if !div then [(ea.mul ec).add (neg (eb.mul ed)), (ea.mul ed).add (eb.mul ec)]
    else
      let den := (ec.mul ec).add (ed.mul ed)
      if den.isZero then [] else
      [((ea.mul ec).add (eb.mul ed)).div den, ((eb.mul ec).add (neg (ea.mul ed))).div den]
  return parts.all fun x =>
    let r := roundToPrecision f.precision x
    r.isZero || match exactOf f (Float.ofExact f r).bits with
      | some y => y.num * r.den == r.num * y.den
      | none => false

/-- An extended real: a NaN, a signed infinity, or an exact finite value with
the sign of a zero. -/
inductive XReal where
  | nan
  | inf (neg : Bool)
  | fin (x : Float.Exact) (neg : Bool)

namespace XReal

def ofBits (f : Float.Format) (b : Nat) : XReal :=
  if isNaN f b then .nan
  else if Float.isInf f b then .inf (Float.isNegative f b)
  else match exactOf f b with
    | some x => .fin x (Float.isNegative f b)
    | none => .nan

def isNaN : XReal → Bool | .nan => true | _ => false
def isInf : XReal → Bool | .inf _ => true | _ => false
def isFin : XReal → Bool | .fin .. => true | _ => false
def isZero : XReal → Bool | .fin x _ => x.isZero | _ => false

/-- The sign: of a nonzero value its own, of a zero or an infinity the
recorded one (`false` for a NaN). -/
def neg : XReal → Bool
  | .fin x n => if x.isZero then n else x.num < 0
  | .inf n => n
  | .nan => false

def negate : XReal → XReal
  | .fin x n => .fin { x with num := -x.num } (!n)
  | .inf n => .inf (!n)
  | .nan => .nan

def mul : XReal → XReal → XReal
  | .nan, _ | _, .nan => .nan
  | .fin x m, .fin y n => .fin (x.mul y) ((XReal.fin x m).neg != (XReal.fin y n).neg)
  | a, b => if a.isZero || b.isZero then .nan else .inf (a.neg != b.neg)

def add : XReal → XReal → XReal
  | .nan, _ | _, .nan => .nan
  | .inf m, .inf n => if m == n then .inf m else .nan
  | .inf m, _ | _, .inf m => .inf m
  | .fin x m, .fin y n =>
    let z := x.add y
    -- An exact zero sum is `-0` only when both are `-0` (rounding to nearest).
    .fin z (if x.isZero && y.isZero then m && n else z.num < 0)

def div : XReal → XReal → XReal
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | a@(.inf _), b => .inf (a.neg != b.neg)
  | a, b@(.inf _) => .fin ⟨0, 1⟩ (a.neg != b.neg)
  | a@(.fin x _), b@(.fin y _) =>
    if y.isZero then (if x.isZero then .nan else .inf (a.neg != b.neg))
    else .fin (x.div y) (a.neg != b.neg)

/-- Whether `a + b` adds infinities of opposite signs. -/
def opposedInf (a b : XReal) : Bool :=
  match a, b with
  | .inf m, .inf n => m != n
  | _, _ => false

/-- C11 G.5.1's "box": `copysign(isinf(v) ? 1 : 0, v)` (a NaN is positive). -/
def box (v : XReal) : XReal :=
  let one : Int := if v.isInf then 1 else 0
  .fin ⟨if v.neg then -one else one, 1⟩ v.neg

/-- A NaN replaced by a zero (of its sign: positive). -/
def zeroNaN (v : XReal) : XReal := if v.isNaN then .fin ⟨0, 1⟩ false else v

/-- Rounded to `f` as a folded complex part (`roundPart`); a NaN is GCC's
positive quiet NaN. -/
def round (f : Float.Format) : XReal → Nat
  | .nan => f.infBits + quietBit f
  | .inf n => infOf f n
  | .fin x n => roundPart f x n

end XReal

/-- The product or quotient of two complex constants of which a part is
infinite or a NaN, or a quotient by zero, folded as GCC folds it in static
initialisers (black-box tests on 1500 random operations, GCC 13 and 15
agreeing; `docs/AST.md`): the textbook formula (`(ac - bd) + (ad + bc)i`,
`((ac + bd) + (bc - ad)i)/(c² + d²)`) on extended reals, exactly (`∞ - ∞`
and `0 × ∞` are NaNs), then, when both parts are NaNs, C11 G.5.1's
recovery of infinities in exact arithmetic. `none` when a part adds
infinities of opposite signs and the other part is not a NaN: GCC's folding
of those is not established. -/
def cpxMulDivSpecial (f : Float.Format) (div : Bool) (a0 b0 c0 d0 : Nat) : Option (Nat × Nat) := do
  let (a, b, c, d) := (XReal.ofBits f a0, XReal.ofBits f b0, XReal.ofBits f c0, XReal.ofBits f d0)
  let pInf := XReal.inf false
  let fin (v : XReal) := v.isFin
  if !div then
    let (p, q) := (a.mul c, (b.mul d).negate)
    let (r, t) := (a.mul d, b.mul c)
    let x := p.add q
    let y := r.add t
    if !(x.isNaN && y.isNaN) then
      if XReal.opposedInf p q || XReal.opposedInf r t then failure
      return (x.round f, y.round f)
    let r1 := a.isInf || b.isInf
    let r2 := c.isInf || d.isInf
    if !r1 && !r2 then return (x.round f, y.round f)
    let (a, b, c, d) := if r1 then (a.box, b.box, c.zeroNaN, d.zeroNaN) else (a, b, c, d)
    let (a, b, c, d) := if r2 then (a.zeroNaN, b.zeroNaN, c.box, d.box) else (a, b, c, d)
    return ((pInf.mul ((a.mul c).add (b.mul d).negate)).round f,
      (pInf.mul ((a.mul d).add (b.mul c))).round f)
  else
    let den := (c.mul c).add (d.mul d)
    let (p, q) := (a.mul c, b.mul d)
    let (r, t) := (b.mul c, (a.mul d).negate)
    let x := (p.add q).div den
    let y := (r.add t).div den
    if !(x.isNaN && y.isNaN) then
      if XReal.opposedInf p q || XReal.opposedInf r t then failure
      return (x.round f, y.round f)
    if c.isZero && d.isZero && (!a.isNaN || !b.isNaN) then
      let i := XReal.inf c.neg
      return ((i.mul a).round f, (i.mul b).round f)
    if (a.isInf || b.isInf) && fin c && fin d then
      let (a, b) := (a.box, b.box)
      return ((pInf.mul ((a.mul c).add (b.mul d))).round f,
        (pInf.mul ((b.mul c).add (a.mul d).negate)).round f)
    if (c.isInf || d.isInf) && fin a && fin b then
      let (c, d) := (c.box, d.box)
      let z := XReal.fin ⟨0, 1⟩ false
      return ((z.mul ((a.mul c).add (b.mul d))).round f,
        (z.mul ((b.mul c).add (a.mul d).negate)).round f)
    return (x.round f, y.round f)

/-- The complex value of a constant, real or complex, in format `f`. -/
def CVal.toCpx (f : Float.Format) : CVal → Nat × Nat
  | .int i => (Float.ofInt f i, 0)
  | .flt g b => (fltConvert g f b, 0)
  | .cpx g re im => (fltConvert g f re, fltConvert g f im)

/-! ## Address constants -/

/-- The value of a pointer constant (C11 6.6p9). -/
inductive PtrConst where
  /-- An integer value (0 for a null pointer). -/
  | int (v : Int)
  /-- The address of `symbol` plus `offset` bytes. -/
  | addr (symbol : String) (offset : Int)
  deriving Inhabited, BEq

def memberOffset (s : State) (c : Nat) (i : Nat) : Nat :=
  ((s.composites[c]?.bind (·.members[i]?)).map (·.offset)).getD 0

/-- Whether the address of the entity a reference's symbol (or key,
`linkKey`) names may be null: a weak symbol not defined (nor aliased) so
far, as GCC assumes (`Check.weakUndefined`). -/
def weakUndefined (s : State) (sym : String) : Bool :=
  let gi := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
    else match s.symbols[sym]? with
      | some (.global idx) => some idx
      | _ => none
  let fi := if sym.startsWith "\x00f" then (sym.drop 2).toNat?
    else match s.symbols[sym]? with
      | some (.function idx) => some idx
      | _ => none
  ((gi.bind (s.globals[·]?)).any fun g => g.attrs.weak && g.status == .declaration && g.attrs.aliasOf.isNone) ||
  ((fi.bind (s.functions[·]?)).any fun f => f.attrs.weak && f.attrs.aliasOf.isNone &&
    (f.definition == .none || f.definition == .inlineOnly))

mutual
/-- Fold an arithmetic constant expression (C11 6.6p8): integer, floating
and character constants, `sizeof` and `_Alignof` results, and casts between
arithmetic types, combined by operators other than assignment, increment,
call and comma. -/
partial def evalArith (s : State) (e : AExpr) : CEval CVal := do
  let t := s.target
  let notC {α} (why : String) : CEval α := throw (.notConstant e.loc why)
  let fmtOf (ty : CType) : CEval (Option Float.Format) :=
    match ty with
    | .float fk => match floatFormatOf t fk with
      | some f => pure (some f)
      | none => notC "a long double value"
    | _ => pure none
  let cfmtOf (ty : CType) : CEval (Option Float.Format) :=
    match ty with
    | .complex fk => fmtOf (.float fk)
    | _ => pure none
  let unsupportedC {α} (why : String) : CEval α :=
    throw (.unsupported e.loc "unsupported.complex-constant"
      s!"complex constant expression not supported: {why}")
  if let some f ← cfmtOf e.ty.ty then
    match e.node with
    | .complexConst re im => return .cpx f re im
    | .builtin .complex #[x, y] =>
      let (re, _) := (← evalArith s x).toCpx f
      let (im, _) := (← evalArith s y).toCpx f
      return .cpx f re im
    | .conv .lvalue x =>
      match namedConstant s x with
      | some (.scalar v) => return ← evalArith s v
      | some .zero => return .cpx f 0 0
      | _ => notC "an object's value"
    | .conv kind x =>
      if !(kind matches .usualArith | .cast | .assign) then
        notC "a conversion that is not allowed in an arithmetic constant expression"
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      let (re, im) := (← evalArith s x).toCpx f
      return .cpx f re im
    | .unary .neg _ x =>
      let (re, im) := (← evalArith s x).toCpx f
      return .cpx f (Float.negate f re) (Float.negate f im)
    | .arith op _ l r =>
      let vl ← evalArith s l
      let vr ← evalArith s r
      let ar (x y : Nat) : CEval Nat := match fltArith f op x y with
        | some z => pure z
        | none => notC "an integer operator on complex values"
      match vl, vr, op with
      | .cpx _ a b, .cpx _ c d, .add | .cpx _ a b, .cpx _ c d, .sub =>
        return .cpx f (← ar a c) (← ar b d)
      | .cpx _ a b, .flt _ x, .add | .cpx _ a b, .flt _ x, .sub => return .cpx f (← ar a x) b
      | .flt _ x, .cpx _ c d, .add => return .cpx f (← ar x c) d
      | .flt _ x, .cpx _ c d, .sub => return .cpx f (← ar x c) (Float.negate f d)
      | .cpx _ a b, .flt _ x, .mul | .cpx _ a b, .flt _ x, .div =>
        return .cpx f (← ar a x) (← ar b x)
      | .flt _ x, .cpx _ c d, .mul => return .cpx f (← ar x c) (← ar x d)
      | _, _, .mul | _, _, .div =>
        let (a, b) := vl.toCpx f
        let (c, d) := vr.toCpx f
        let special := ![a, b, c, d].all (isFiniteBits f) ||
          (op == .div && isZeroBits f c && isZeroBits f d)
        match (if special then cpxMulDivSpecial f (op == .div) a b c d
          else cpxMulDiv f (op == .div) a b c d) with
        | some (re, im) => return .cpx f re im
        | none => unsupportedC "infinities of opposite signs added in a product or quotient"
      | _, _, _ => notC "an operator that does not apply to complex values"
    | .cond c a b => return ← (if (← evalArith s c).isZero then evalArith s b else evalArith s a)
    | _ => notC "an expression that is not an arithmetic constant"
  match e.node with
  | .intConst v => return .int v
  | .complexPart imag x =>
    match ← evalArith s x with
    | .cpx f re im => return .flt f (if imag then im else re)
    | _ => notC "a part of a non-complex value"
  | .floatConst bits =>
    match ← fmtOf e.ty.ty with
    | some f => return .flt f bits
    | none => notC "a floating constant of non-floating type"
  | .conv .lvalue (.mk (.complexPart imag y) _ _ _) =>
    -- A part of a `constexpr` complex object.
    match namedConstant s y, ← fmtOf e.ty.ty with
    | some (.scalar v), _ =>
      match ← evalArith s v with
      | .cpx f re im => return .flt f (if imag then im else re)
      | _ => notC "a part of a non-complex value"
    | some .zero, some f => return .flt f 0
    | _, _ => notC "an object's value"
  | .conv .lvalue x =>
    match namedConstant s x, ← fmtOf e.ty.ty with
    | some (.scalar v), _ => evalArith s v
    | some .zero, some f => return .flt f 0
    | some .zero, none => if e.ty.ty.isInteger then return .int 0 else notC "an object's value"
    | _, _ => notC "an object's value"
  | .conv .toBool x =>
    -- A pointer constant converts too: null to 0, an address to 1.
    if x.ty.ty.isPointer || x.ty.ty matches .nullptr then
      match ptrConst s x with
      | some (.int v) => return .int (if v == 0 then 0 else 1)
      | some (.addr sym _) =>
        if weakUndefined s sym then notC "the address of an undefined weak symbol, which may be null"
        return .int 1
      | none => notC "a pointer that is not an address constant"
    else
      let v ← evalArith s x
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      return .int (if v.isZero then 0 else 1)
  | .conv kind x =>
    if !(kind matches .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion) then
      notC "a conversion that is not allowed in an arithmetic constant expression"
    if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
    -- A complex value converts to a real type by its real part (6.3.1.7).
    let v ← match ← evalArith s x with
      | .cpx f re _ => pure (CVal.flt f re)
      | v => pure v
    match intKindOf? s e.ty.ty, ← fmtOf e.ty.ty with
    | some k, _ =>
      if k == .bool then return .int (if v.isZero then 0 else 1)
      match v with
      | .int i => return .int (wrapTo t k i)
      | .cpx .. => notC "a complex value"
      | .flt fmt bits =>
        match Float.decode fmt bits with
        | none => notC "an infinite or NaN value converted to an integer"
        | some d =>
          let i := d.trunc
          if !fitsIn t k i then notC "a floating value that does not fit the integer type"
          return .int i
    | none, some f =>
      match v with
      | .int i => return .flt f (Float.ofInt f i)
      | .flt fmt bits => return .flt f (fltConvert fmt f bits)
      | .cpx .. => notC "a complex value"
    | none, none => notC "a conversion to a non-arithmetic type"
  | .unary op kind x =>
    match ← evalArith s x, op with
    | .int v, .neg => return .int (← normArith kind (-v))
    | .int v, .bitNot => return .int (← normArith kind (-v - 1))
    | .flt f b, .neg => return .flt f (Float.negate f b)
    | .flt _ _, .bitNot => notC "~ on a floating value"
    | .cpx .., _ => notC "a complex operand"
  | .logNot x => return .int (if (← evalArith s x).isZero then 1 else 0)
  | .arith op kind l r =>
    match ← evalArith s l, ← evalArith s r with
    -- The operator applies to the operands' values, already evaluated.
    | .int a, .int b => return .int (← foldIntArith e.loc op kind a b)
    | .flt f a, .flt _ b =>
      match fltArith f op a b with
      | some r => return .flt f r
      | none => notC "an integer operator on floating values"
    | _, _ => notC "mixed integer and floating operands"
  | .cmp op _ l r =>
    let res : Bool ← match ← evalArith s l, ← evalArith s r with
      | .int a, .int b => pure (match op with
        | .lt => a < b | .gt => a > b | .le => a ≤ b | .ge => a ≥ b
        | .eq => a == b | .ne => a != b)
      | .flt f a, .flt _ b =>
        pure (match fltCompare f a b, op with
          | none, .ne => true
          | none, _ => false
          | some o, .lt => o == .lt | some o, .gt => o == .gt
          | some o, .le => o != .gt | some o, .ge => o != .lt
          | some o, .eq => o == .eq | some o, .ne => o != .eq)
      | .cpx f a b, .cpx _ c d =>
        let eq := fltCompare f a c == some .eq && fltCompare f b d == some .eq
        pure (if op == .ne then !eq else eq)
      | _, _ => notC "mixed integer and floating operands"
    return .int (if res then 1 else 0)
  | .logAnd l r =>
    if (← evalArith s l).isZero then return .int 0
    return .int (if (← evalArith s r).isZero then 0 else 1)
  | .logOr l r =>
    if !(← evalArith s l).isZero then return .int 1
    return .int (if (← evalArith s r).isZero then 0 else 1)
  | .cond c a b => if (← evalArith s c).isZero then evalArith s b else evalArith s a
  | _ => notC "an expression that is not an arithmetic constant"

/-- The address designated by a static lvalue. -/
partial def lvalueAddr (s : State) (e : AExpr) : Option (String × Int) :=
  match e.node with
  | .var (.global sym) =>
    -- The address of a thread-local object is not an address constant: it
    -- differs between threads (C11 6.6p9 counts only static storage).
    -- A reference names a declared object by its key (`linkKey`), and a
    -- lifted block-scope object by its symbol.
    let idx := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
      else match s.symbols[sym]? with
        | some (.global idx) => some idx
        | _ => none
    if ((idx.bind (s.globals[·]?)).map (·.threadLocal)).getD false then none else some (sym, 0)
  | .stringLit sym => some (sym, 0)
  | .member x c i => (lvalueAddr s x).map fun (sym, o) => (sym, o + memberOffset s c i)
  | .deref p => match ptrConst s p with
    | some (.addr sym o) => some (sym, o)
    | _ => none
  | _ => none

/-- The value of an address constant or integer-valued pointer constant. -/
partial def ptrConst (s : State) (e : AExpr) : Option PtrConst :=
  match e.node with
  | .conv .arrayDecay x | .conv .functionDecay x | .addrOf x =>
    (lvalueAddr s x).map fun (sym, o) => .addr sym o
  | .conv .pointerToPointer x => ptrConst s x
  | .conv .nullToPointer _ => some (.int 0)
  -- A named constant: a `constexpr` pointer object or member (C23 6.6p7),
  -- which is null.
  | .conv .lvalue x =>
    match namedConstant s x with
    | some (.scalar v) => ptrConst s v
    | some .zero => some (.int 0)
    | _ => none
  -- The selected arm of a conditional with a constant condition.
  | .cond c a b =>
    let cv : Option Bool :=
      if c.ty.ty.isPointer || c.ty.ty matches .nullptr then
        (ptrConst s c).bind fun
          | .int v => some (v != 0)
          | .addr sym _ => if weakUndefined s sym then none else some true
      else match (evalArith s c).run false with
        | .ok (v, _) => some !v.isZero
        | .error _ => none
    cv.bind fun nz => ptrConst s (if nz then a else b)
  -- An integer-valued pointer is its bits: the value modulo 2^(pointer
  -- width), as GCC converts (so `(void *)((unsigned __int128)1 << 64)` is
  -- null).
  | .conv .intToPointer x =>
    match (evalIntConst s x).run false with
    | .ok (v, _) => some (.int (v % (2 ^ (8 * s.target.pointer.size) : Nat)))
    | .error _ => none
  | .ptrAdd p i sz sub =>
    match ptrConst s p, (evalIntConst s i).run false with
    | some (.addr sym o), .ok (k, _) =>
      some (.addr sym (if sub then o - k * sz else o + k * sz))
    | some (.int v), .ok (k, _) =>
      some (.int ((if sub then v - k * sz else v + k * sz) % (2 ^ (8 * s.target.pointer.size) : Nat)))
    | _, _ => none
  | .intConst v => if e.ty.ty matches .nullptr then some (.int v) else none
  | _ => none
end

/-! ## Static initialisers -/

/-- The element and member types an `ITree` follows. -/
def arrayElem (t : QualType) : Option (QualType × Nat) :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (e, n)
  | _ => none

/-- Folding static initialisers: errors, and the positions of the
constant expressions whose signed arithmetic overflowed (folded modulo
2^width, as GCC does; the caller warns). -/
abbrev StaticM := StateT (Array SrcPos) (Except (SrcPos × String × String))

/-- A pointer constant with the arithmetic condition of each conditional on
its path folded to the integer constant 1 or 0 (`ptrConst`), so that the
condition is an integer constant expression whatever its type (`1.0i ? &a :
&b`), its integer operands folded to integer constants, and the named
constants it reads (C23 `constexpr`) replaced by their values: a constant
that reads no object (`Check.asmSymbolicImm`). -/
partial def foldPtrConds (s : State) (e : AExpr) : AExpr :=
  let re (n : ExprNode) : AExpr := .mk n e.ty e.cat e.loc
  let int (x : AExpr) : AExpr := match (evalIntConst s x).run false with
    | .ok (v, _) => .mk (.intConst v) x.ty.unqual .rvalue x.loc
    | .error _ => x
  match e.node with
  -- Through the lvalue whose address it is (`&(c ? a : b)[1]`).
  | .conv .arrayDecay x => re (.conv .arrayDecay (foldLvalue x))
  | .conv .functionDecay x => re (.conv .functionDecay (foldLvalue x))
  | .addrOf x => re (.addrOf (foldLvalue x))
  | .conv .intToPointer x => re (.conv .intToPointer (int x))
  | .conv .lvalue x =>
    match namedConstant s x with
    | some (.scalar v) => foldPtrConds s v
    | some .zero => re (.conv .nullToPointer (.mk (.intConst 0) (.ofType (.int .int)) .rvalue e.loc))
    | _ => e
  | .conv k x => if k matches .pointerToPointer then re (.conv k (foldPtrConds s x)) else e
  | .ptrAdd p i sz sub => re (.ptrAdd (foldPtrConds s p) (int i) sz sub)
  | .cond c a b =>
    let c' : AExpr :=
      if c.ty.ty.isPointer || c.ty.ty matches .nullptr then foldPtrConds s c
      else if c.node matches .intConst _ then c
      else match (evalArith s c).run false with
        | .ok (v, _) => .mk (.intConst (if v.isZero then 0 else 1)) (.ofType (.int .int)) .rvalue c.loc
        | .error _ => c
    re (.cond c' (foldPtrConds s a) (foldPtrConds s b))
  | _ => e
where
  /-- The lvalue `x` (`lvalueAddr`) with the conditions of the pointer
  constants it is reached through folded. -/
  foldLvalue (x : AExpr) : AExpr :=
    let re (n : ExprNode) : AExpr := .mk n x.ty x.cat x.loc
    match x.node with
    | .member y c i => re (.member (foldLvalue y) c i)
    | .deref p => re (.deref (foldPtrConds s p))
    | _ => x

/-- Fold the scalar initialiser `e` (already converted to `t`) of an object
with static storage. -/
def staticScalar (s : State) (t : QualType) (e : AExpr) : StaticM AExpr := do
  let ty := t.unqualNonAtomic
  let mk (n : ExprNode) : AExpr := .mk n ty .rvalue e.loc
  if t.ty.nonAtomic.isArithmetic then
    match (evalArith s e).run false with
    | .ok (.int v, ovf) =>
      if ovf then modify (·.push e.loc)
      return mk (.intConst v)
    | .ok (.flt _ bits, ovf) =>
      if ovf then modify (·.push e.loc)
      return mk (.floatConst bits)
    | .ok (.cpx _ re im, ovf) =>
      if ovf then modify (·.push e.loc)
      return mk (.complexConst re im)
    | .error (.unsupported p id msg) => throw (p, id, msg)
    | .error (.notConstant p why) =>
      -- `(long)&x`: an address constant converted to an integer of
      -- pointer width, as GCC accepts.
      if let .conv .pointerToInt a := e.node then
        if (typeLayout s t.ty.nonAtomic).map (·.size) == some s.target.pointer.size then
          if (ptrConst s a).isSome then return e
      throw (p, "init.not-constant", s!"initializer element is not constant: {why}")
    | .error (.divByZero p) => throw (p, "init.not-constant", "division by zero in a constant expression")
  else if t.ty.nonAtomic.isPointer || t.ty.nonAtomic matches .nullptr then
    match ptrConst s e with
    | some _ => return foldPtrConds s e
    | none => throw (e.loc, "init.not-constant", "initializer element is not constant")
  else
    throw (e.loc, "init.not-constant", "initializer element is not a constant")

/-- Convert a resolved initialiser of an object of type `t` with static
storage to the typed form, folding every scalar. -/
partial def toStatic (s : State) (t : QualType) : ITree → StaticM StaticInit
  | .none => return .zero
  | .expr e _ =>
    match t.ty.nonAtomic with
    | .composite _ | .array .. => throw (e.loc, "init.not-constant", "initializer element is not constant")
    | _ => return .scalar (← staticScalar s t e)
  | .string units =>
    -- The terminating null is stored only if there is room (6.7.9p14).
    match arrayElem t with
    | some (_, n) => return .string (units.extract 0 n)
    | none => return .string units
  | .arr entries =>
    match arrayElem t with
    | some (et, n) => do
      if entries.isEmpty then return .zero
      -- The typed form lists every element (`denseTooLarge` bounds `n`).
      let mut out := Array.replicate n StaticInit.zero
      for (lo, hi, sub) in entries do
        let si ← toStatic s et sub
        for k in [lo:hi + 1] do out := out.set! k si
      return .array out
    | none => return .zero
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      return .struct (← (members.zip ms).mapM fun (m, mem) => toStatic s mem.type m)
    | _ => return .zero
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => return .union idx (← toStatic s mem.type v)
      | none => return .zero
    | _ => return .zero

/-! ## Flattening -/

/-- A piece of static data at a byte offset. -/
inductive Piece where
  | int (width : Nat) (value : Nat)
  | f32 (bits : Nat)
  | f64 (bits : Nat)
  | addr (symbol : String) (offset : Int)
  deriving Inhabited

structure FlatState where
  pieces : Array (Nat × Piece) := #[]
  /-- Bytes of bit-field storage units, by offset. -/
  bitBytes : Std.HashMap Nat Nat := {}

/-- The unsigned representation of `v` in `w` bits. -/
def toBits (w : Nat) (v : Int) : Nat := (v % ((2 ^ w : Nat) : Int)).toNat

partial def flattenInto (s : State) (t : QualType) (off : Nat) (si : StaticInit)
    (st : FlatState) : FlatState :=
  match si with
  | .zero => st
  | .scalar e =>
    let size := ((typeLayout s t.ty.nonAtomic).map (·.size)).getD 0
    let push (p : Piece) := { st with pieces := st.pieces.push (off, p) }
    -- An integer wider than 8 bytes (`__int128`) is stored as 8-byte
    -- items, least significant first, as `DataItem.int` has at most 8.
    let pushInt (bits : Nat) : FlatState := Id.run do
      if size ≤ 8 then return push (.int size bits)
      let mut st := st
      for i in [0:(size + 7) / 8] do
        st := { st with pieces := st.pieces.push (off + 8 * i, .int 8 (bits / 2 ^ (64 * i) % 2 ^ 64)) }
      return st
    match e.node, t.ty.nonAtomic with
    | .intConst v, _ => pushInt (toBits (8 * size) v)
    | .floatConst b, .float fk =>
      match floatFormatOf s.target fk with
      | some f => if f.width == 32 then push (.f32 b) else push (.f64 b)
      | none => st
    | .complexConst re im, .complex fk =>
      match floatFormatOf s.target fk with
      | some f =>
        let half := f.width / 8
        let st := if f.width == 32 then push (.f32 re) else push (.f64 re)
        { st with pieces := st.pieces.push (off + half, if f.width == 32 then .f32 im else .f64 im) }
      | none => st
    | _, _ =>
      let a := match e.node with
        | .conv .pointerToInt a => a
        | _ => e
      match ptrConst s a with
      | some (.int v) => pushInt (toBits (8 * size) v)
      | some (.addr sym o) => push (.addr sym o)
      | none => st
  | .string units =>
    match arrayElem t with
    | some (et, n) =>
      let es := ((typeLayout s et.ty).map (·.size)).getD 1
      Id.run do
        let mut st := st
        for h : i in [0:min n units.size] do
          st := { st with pieces := st.pieces.push (off + i * es, .int es (toBits (8 * es) units[i]!)) }
        return st
    | none => st
  | .array elems =>
    match arrayElem t with
    | some (et, _) =>
      let es := ((typeLayout s et.ty).map (·.size)).getD 0
      Id.run do
        let mut st := st
        for h : i in [0:elems.size] do
          st := flattenInto s et (off + i * es) elems[i] st
        return st
    | none => st
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      Id.run do
        let mut st := st
        for h : i in [0:min ms.size members.size] do
          let m := ms[i]!
          match m.bitField, members[i]! with
          | some bf, .scalar e =>
            if let .intConst v := e.node then
              st := writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width v)
          | some _, _ => pure ()
          | none, mi => st := flattenInto s m.type (off + m.offset) mi st
        return st
    | _ => st
  | .union idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some m =>
        match m.bitField, v with
        | some bf, .scalar e =>
          match e.node with
          | .intConst x => writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width x)
          | _ => st
        | _, _ => flattenInto s m.type (off + m.offset) v st
      | none => st
    | _ => st
where
  /-- Or `value` (of `width` bits) into the bytes from `base`, at bit
  `pos`, little-endian. -/
  writeBits (st : FlatState) (base pos width value : Nat) : FlatState := Id.run do
    let mut st := st
    for i in [0:width] do
      if value / 2 ^ i % 2 == 1 then
        let bit := pos + i
        let b := base + bit / 8
        let old := st.bitBytes.getD b 0
        st := { st with bitBytes := st.bitBytes.insert b (old ||| (2 ^ (bit % 8))) }
    return st

/-- Append a zero run, merging it with a preceding one. -/
def pushZeros (out : Array DataItem) (n : Nat) : Array DataItem :=
  if n == 0 then out
  else match out.back? with
    | some (.zeros m) => out.pop.push (.zeros (m + n))
    | _ => out.push (.zeros n)

/-- The flattened form of a static initialiser of an object of `size`
bytes: items in offset order covering the object exactly, padding as
zeros, adjacent zero runs merged. -/
def flatten (s : State) (t : QualType) (size : Nat) (si : StaticInit) : Array DataItem := Id.run do
  let st := flattenInto s t 0 si {}
  let mut pieces := st.pieces
  for (b, v) in st.bitBytes.toList do
    pieces := pieces.push (b, .int 1 v)
  let sorted := pieces.qsort (fun a b => a.1 < b.1)
  let mut out : Array DataItem := #[]
  let mut pos := 0
  for (o, p) in sorted do
    if o < pos then continue
    out := pushZeros out (o - pos)
    let (item, w) : DataItem × Nat := match p with
      | .int w v => (if v == 0 then .zeros w else .int w v, w)
      | .f32 b => (if b == 0 then .zeros 4 else .float32 b, 4)
      | .f64 b => (if b == 0 then .zeros 8 else .float64 b, 8)
      | .addr sym off => (.addr sym off, s.target.pointer.size)
    out := match item with
      | .zeros n => pushZeros out n
      | it => out.push it
    pos := o + w
  if pos < size then out := pushZeros out (size - pos)
  return out

/-! ## Navigating initialised objects -/

/-- The shape of an aggregate type. -/
inductive AggInfo where
  | array (elem : QualType) (n : Nat)
  | struct (c : Nat) (ms : Array Member)
  | union (c : Nat) (ms : Array Member)

/-- The shape of `t`, if it is a complete array or structure or union. -/
def aggKind (s : State) (t : QualType) : Option AggInfo :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (.array e n)
  | .composite c =>
    match s.composites[c]? with
    | some comp => if comp.isUnion then some (.union c comp.members) else some (.struct c comp.members)
    | none => none
  | _ => none

/-- The type of subobject `i` of `t`. -/
def childType (s : State) (t : QualType) (i : Nat) : Option QualType :=
  match aggKind s t with
  | some (.array e n) => if i < n then some e else none
  | some (.struct _ ms) | some (.union _ ms) => ms[i]?.map (·.type)
  | none => none

/-- Whether member `m` takes part in initialisation: unnamed bit-fields do
not (C11 6.7.9p9). -/
def _root_.CFrontend.Ast.Member.initialisable (m : Member) : Bool := !(m.name.isNone && m.bitField.isSome)

/-- The first subobject of `t` that an initialiser list initialises. -/
def firstChild (s : State) (t : QualType) : Option Nat :=
  match aggKind s t with
  | some (.array _ n) => if n > 0 then some 0 else none
  | some (.struct _ ms) | some (.union _ ms) => ms.findIdx? (·.initialisable)
  | none => none

/-- The subobject of `t` after subobject `i`, in initialisation order; a
union has only one. -/
def nextChild (s : State) (t : QualType) (i : Nat) : Option Nat :=
  match aggKind s t with
  | some (.array _ n) => if i + 1 < n then some (i + 1) else none
  | some (.struct _ ms) => Id.run do
    -- Scan from the next member, stopping at the first that takes part.
    for j in [i + 1:ms.size] do
      if ms[j]!.initialisable then return some j
    return none
  | _ => none

/-- The type of the subobject at `path` (a range step by its first
element). -/
def typeAt (s : State) (t : QualType) : List (Nat × Nat) → Option QualType
  | [] => some t
  | (i, _) :: rest => (childType s t i).bind fun c => typeAt s c rest

/-- An uninitialised tree of the shape of `t`. -/
def emptyTree (s : State) (t : QualType) : ITree :=
  match aggKind s t with
  | some (.array ..) => .arr #[]
  | some (.struct _ ms) => .struct (Array.replicate ms.size .none)
  | _ => .none

/-- Whether any expression in a tree may have side effects. -/
partial def ITree.anySideEffects : ITree → Bool
  | .expr e _ => hasSideEffects e
  | .arr es => es.any (·.2.2.anySideEffects)
  | .struct es => es.any (·.anySideEffects)
  | .uni _ t => t.anySideEffects
  | _ => false

/-- The most elements an initialised array may have: the typed form of a
static initialiser and the steps of an automatic one list every element,
so a larger array gets a resource-limit diagnostic instead. -/
def maxInitElements : Nat := 2 ^ 24

/-- Whether a tree initialises an array of more than `maxInitElements`
elements. -/
partial def denseTooLarge (s : State) (t : QualType) : ITree → Bool
  | .arr es =>
    match arrayElem t with
    | some (et, n) => (n > maxInitElements && !es.isEmpty) || es.any fun (_, _, x) => denseTooLarge s et x
    | none => false
  | .struct ms =>
    match t.ty with
    | .composite c =>
      let mems := (s.composites[c]?.map (·.members)).getD #[]
      (ms.zip mems).any fun (x, m) => denseTooLarge s m.type x
    | _ => false
  | .uni i x =>
    match t.ty with
    | .composite c =>
      match s.composites[c]?.bind (·.members[i]?) with
      | some m => denseTooLarge s m.type x
      | none => false
    | _ => false
  | _ => false

/-- The index of the first entry whose range ends at or after `lo`. -/
def firstEntryFrom (es : Array (Nat × Nat × ITree)) (lo : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := es.size
  while a < b do
    let m := (a + b) / 2
    if es[m]!.2.1 < lo then a := m + 1 else b := m
  return a

/-- Apply `f` to the elements `lo..hi` of a sparse array: to the parts of
existing ranges that overlap, split at the boundaries, and to `none` for
the gaps. Returns the new entries and whether `f` reported overriding an
initialiser with side effects. -/
def updateRange (es : Array (Nat × Nat × ITree)) (lo hi : Nat)
    (f : ITree → Except String (ITree × Bool)) : Except String (Array (Nat × Nat × ITree) × Bool) := do
  let i := firstEntryFrom es lo
  if i == es.size then
    -- Past every range: the common case of initialisers in order.
    let (x, _) ← f .none
    return (es.push (lo, hi, x), false)
  let mut out := es.extract 0 i
  let mut lost := false
  let mut cur := lo
  let mut j := i
  while j < es.size && es[j]!.1 ≤ hi do
    let (a, b, x) := es[j]!
    let a' := max a lo
    if cur < a' then
      let (y, _) ← f .none
      out := out.push (cur, a' - 1, y)
    if a < lo then out := out.push (a, lo - 1, x)
    let b' := min b hi
    let (y, l) ← f x
    lost := lost || l
    out := out.push (a', b', y)
    if b > hi then out := out.push (hi + 1, b, x)
    cur := b' + 1
    j := j + 1
  if cur ≤ hi then
    let (y, _) ← f .none
    out := out.push (cur, hi, y)
  return (out ++ es.extract j es.size, lost)

/-- Set the subobject at `path` to `v`; a step `(lo, hi)` names elements
`lo..hi` of an array (or member `lo` when `lo = hi`). Returns the new tree
and whether the initialiser it overrode had side effects. -/
partial def ITree.setAt (s : State) (t : QualType) (tree : ITree) (path : List (Nat × Nat)) (v : ITree) :
    Except String (ITree × Bool) :=
  match path with
  | [] => return (v, tree.anySideEffects)
  | (i, hi) :: rest => do
    let some ct := childType s t i | throw "designator outside the object"
    let tree := if tree.isNone then emptyTree s t else tree
    -- A later designator into an array initialised from a string literal
    -- keeps the literal's other code units (C11 6.7.9p19).
    let tree := match tree, arrayElem t with
      | .string units, some (et, n) =>
        ITree.arr ((List.range (min n units.size)).toArray.map fun k =>
          let u : AExpr := .mk (.intConst (units[k]! : Nat)) et.unqual .rvalue default
          (k, k, ITree.expr u u))
      | x, _ => x
    match tree, aggKind s t with
    | .arr es, _ =>
      let (es', lost) ← updateRange es i hi fun x => x.setAt s ct rest v
      return (.arr es', lost)
    | .struct es, _ =>
      let (c, lost) ← es[i]!.setAt s ct rest v
      return (.struct (es.set! i c), lost)
    | .uni j cur, _ =>
      if j == i then
        let (c, lost) ← cur.setAt s ct rest v
        return (.uni i c, lost)
      let (c, _) ← ITree.none.setAt s ct rest v
      return (.uni i c, cur.anySideEffects)
    | .none, some (.union ..) =>
      let (c, lost) ← ITree.none.setAt s ct rest v
      return (.uni i c, lost)
    | _, _ =>
      throw "a designator into a subobject that was initialised as a whole is not supported"

/-- The path of the subobject an initialiser list initialises after the
one at `p` (C11 6.7.9p17): the next member or element of the innermost
aggregate that has one, a union being done after one member. After a GNU
range, the list continues from its last element, as in GCC. -/
partial def advance (s : State) (t : QualType) (p : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  if p.isEmpty then none
  else
    let parent := p.dropLast.map fun (_, hi) => (hi, hi)
    let i := p.getLast!.2
    match typeAt s t parent with
    | none => none
    | some pt =>
      match aggKind s pt with
      | some (.union ..) => advance s t parent
      | _ =>
        match nextChild s pt i with
        | some j => some (parent ++ [(j, j)])
        | none => advance s t parent

/-! ## Automatic initialisers -/

/-- The initialisation steps for an automatic object of type `t` from a
resolved initialiser, in layout order. Members not explicitly initialised
are zero-initialised (C11 6.7.9p21); unnamed bit-fields are left alone
(6.7.9p9). -/
partial def toSteps (s : State) (t : QualType) (path : Array SubobjectStep) :
    ITree → Array InitStep
  | .none => #[.zero path]
  | .expr e _ => #[.store path e]
  | .string units =>
    let n := (arrayElem t).map (·.2) |>.getD units.size
    #[.string path units (min n units.size)]
  | .arr entries =>
    if entries.all (·.2.2.isNone) then #[.zero path]
    else match arrayElem t with
      | some (et, n) => Id.run do
        let mut out := #[]
        let mut next := 0
        for (lo, hi, x) in entries do
          for i in [next:lo] do out := out.push (.zero (path.push (.element i)))
          for i in [lo:hi + 1] do out := out ++ toSteps s et (path.push (.element i)) x
          next := hi + 1
        for i in [next:n] do out := out.push (.zero (path.push (.element i)))
        return out
      | none => #[]
  | .struct members =>
    if members.all (·.isNone) then #[.zero path]
    else match t.ty.nonAtomic with
      | .composite c =>
        let ms := (s.composites[c]?.map (·.members)).getD #[]
        Id.run do
          let mut out := #[]
          for h : i in [0:min ms.size members.size] do
            let m := ms[i]!
            if m.name.isNone && m.bitField.isSome then continue
            out := out ++ toSteps s m.type (path.push (.member c i)) members[i]!
          return out
      | _ => #[]
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some m => toSteps s m.type (path.push (.member c idx)) v
      | none => #[]
    | _ => #[]

/-! ## `constexpr` objects (C23 6.7.1) -/

/-- Whether some part of an object of this type is `volatile`, `restrict`
or atomic, which a `constexpr` object may not be (C23 6.7.1p5). -/
def hasForbiddenConstexprQual (s : State) (t : QualType) : Bool :=
  anyQualPart s (fun q => q.volatile || q.restrict) t || containsAtomic s t.ty

/-- The value of an arithmetic constant as an exact rational, when finite. -/
def CVal.exact? : CVal → Option Float.Exact
  | .int v => some ⟨v, 1⟩
  | .flt fmt bits => exactOf fmt bits
  | .cpx fmt re _ => exactOf fmt re

/-- The imaginary part of a value, exactly (zero for a real value). -/
def CVal.imagExact? : CVal → Option Float.Exact
  | .cpx fmt _ im => exactOf fmt im
  | _ => some ⟨0, 1⟩

/-- Whether `v` is representable in a bit-field of this layout. -/
def fitsBitField (bf : Ast.BitFieldLayout) (v : Int) : Bool :=
  if bf.signed then
    bf.width > 0 && -((2 ^ (bf.width - 1) : Nat) : Int) ≤ v && v < ((2 ^ (bf.width - 1) : Nat) : Int)
  else 0 ≤ v && v < ((2 ^ bf.width : Nat) : Int)

/-- The first part of a `constexpr` object's initialiser that breaks C23
6.7.1p4–6: each scalar must be a constant whose value the conversion to
the member's type (for a bit-field, its width) keeps exactly, an integer
member needs an integer constant expression that does not overflow, and a
pointer member must be null. `bf` is the layout when `t` is a bit-field's. -/
partial def constexprProblem (s : State) (t : QualType) (bf : Option Ast.BitFieldLayout := none) :
    ITree → Option (SrcPos × String)
  | .none | .string _ => none
  | .arr entries =>
    match arrayElem t with
    | some (et, _) => entries.findSome? fun (_, _, x) => constexprProblem s et none x
    | none => none
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      (members.zip ms).findSome? fun (m, mem) => constexprProblem s mem.type mem.bitField m
    | _ => none
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => constexprProblem s mem.type mem.bitField v
      | none => none
    | _ => none
  | .expr e src =>
    let notRep := some (e.loc, "'constexpr' initializer not representable in type of object")
    if t.ty.isPointer || t.ty matches .nullptr then
      match ptrConst s e with
      | some (.int 0) => none
      | _ => some (e.loc, "'constexpr' pointer initializer is not null")
    else if !t.ty.isArithmetic then none
    -- `src` is the value before the implicit conversion to the member's
    -- type; an explicit cast in it is part of the expression.
    else if t.ty.isInteger then
      if !src.ty.ty.isInteger then
        some (e.loc, "'constexpr' integer initializer is not an integer constant expression")
      else match (evalIntConst s src).run false with
        | .error _ => some (e.loc, "'constexpr' integer initializer is not an integer constant expression")
        | .ok (_, true) => some (e.loc, "integer overflow in 'constexpr' initializer")
        | .ok (v, false) =>
          let fits : Bool := match bf, intKindOf? s t.ty with
            | some b, _ => fitsBitField b v
            | none, some k => if k == .bool then v == 0 || v == 1 else fitsIn s.target k v
            | none, none => true
          if fits then none else notRep
    else if !(t.ty.nonAtomic matches .complex _) && src.ty.ty matches .complex _ then
      some (e.loc, "'constexpr' initializer for a real type is of complex type")
    else
      match (evalArith s src).run false, (evalArith s e).run false with
      | .ok (a, _), .ok (b, _) =>
        let keeps (x? y? : Option Float.Exact) : Bool :=
          match x?, y? with
          | some x, some y => !(x.lt y || y.lt x)
          -- A finite value that becomes an infinity is not kept exactly.
          | some _, none => false
          -- An infinity or NaN converts exactly only to itself.
          | none, _ => true
        -- A complex value is kept when both parts are (C23 6.7.1p5).
        if keeps a.exact? b.exact? && keeps a.imagExact? b.imagExact? then none else notRep
      | _, _ => none

end CFrontend.Elab
