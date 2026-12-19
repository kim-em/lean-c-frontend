/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Declare
import LeanCFrontend.Float.Exact

/-!
# Resolved initialisers, constant folding and static data

An initialiser list is first resolved (designators and brace elision, in
`Elab/Body.lean`) into an `ITree` that follows the object's type. This file
turns an `ITree` into the AST's forms:

- for automatic objects, a designator-free sequence of `InitStep`s in
  initialiser-list order (C11 6.7.9p19), with zero-filling explicit;
- for static and thread storage, a typed `StaticInit` whose scalars are
  folded constants or address constants, and the flattened `DataItem`
  list.

Arithmetic constant expressions are folded exactly: integers with the
target's wrap-around, floating values on rationals and rounded once.
-/

namespace LeanCFrontend.Elab

open LeanCFrontend.Ast (QualType CType Composite Member ConvKind ArithKind ArithOp
  VarRef SubobjectStep StaticInit DataItem FloatBits)
open LeanCFrontend.TypedSource (ExprNode InitStep)

/-- An initialiser with designators and brace elision resolved. -/
inductive ITree where
  /-- Not explicitly initialised: zero for static storage, and zero for
  the remaining members of an initialised automatic aggregate. -/
  | none
  /-- Explicitly initialised by empty braces (C23 6.7.10p11): zero, as
  `none`, but at its place in the list; `key` as for `expr`. -/
  | empty (key : Nat)
  /-- A scalar, or a whole structure or union, already converted to the
  subobject's unqualified type; `source` is the value before that implicit
  conversion (for the `constexpr` checks, which treat an explicit cast in
  the source as part of the expression). `key` orders the initialisers of
  an object in initialiser-list order (`nextInitKey`). -/
  | expr (e : AExpr) (source : AExpr) (key : Nat)
  /-- A character array initialised from a string literal's code units
  (including the terminating null, which may not fit); `key` as for
  `expr`. -/
  | string (units : Array Nat) (key : Nat)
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

mutual
/-- Whether evaluating an expression may have a side effect: an
assignment, increment, call, `va_arg`, volatile access or statement
expression. -/
partial def hasSideEffects (e : AExpr) : Bool :=
  e.ty.quals.volatile ||
  match e.node with
  | .paren x _ | .sizeofExpr _ x | .offsetof _ _ _ x | .typesCompatible _ _ _ _ x | .generic _ x _ _ _
  | .builtinCall _ _ _ (.expansion x) =>
    hasSideEffects x
  -- (An atomic operation, whose expansion lowering makes: a call, a
  -- compare-exchange loop or an atomic node, each with a side effect.)
  | .builtinCall _ _ _ (.atomic _) | .atomicCompound .. | .atomicOp _ => true
  -- (Not reached: `node` looks through a builtin call.)
  | .builtinCall _ as _ _ => as.any hasSideEffects
  | .vlaSizeofExpr x sz ev => (ev && hasSideEffects x) || hasSideEffects sz
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  -- Taking the address of a volatile object (or its decay) does not
  -- access it.
  | .addrOf x | .conv .arrayDecay x _ _ | .conv .functionDecay x _ _ => designatorEffects x
  | .conv _ x _ _ | .unary _ _ x | .logNot x | .deref x _ | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vlaSizeof _ x => hasSideEffects x
  -- `va_arg` advances its `va_list`.
  | .vaArg _ => true
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => hasSideEffects a || hasSideEffects b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b =>
    hasSideEffects c || hasSideEffects a || hasSideEffects b
  -- The operand of an object size builtin is not evaluated, and the bit
  -- builtins, `complex`, the overflow predicates and `va_arg_pack_len`
  -- have no side effect of their own (`Ast.Expr.effectFree`).
  | .builtin (.objectSize ..) _ _ _ => false
  | .builtin (.bswap _) args _ _ | .builtin (.clz _) args _ _ | .builtin (.ctz _) args _ _
  | .builtin (.popcount _) args _ _ | .builtin .complex args _ _ | .builtin (.overflowP ..) args _ _
  | .builtin .vaArgPackLen args _ _ => args.any hasSideEffects
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .vlaBoundExpr .. | .vmTypeName .. | .call .. | .builtin .. | .stmtExpr .. => true
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => true
  | .compoundLit _ init _ => initSideEffects init

/-- Whether initialising from `i` may have a side effect: a value that
has one, or the assignment of a range temporary. -/
partial def initSideEffects : TypedSource.Init → Bool
  | .expr e _ => hasSideEffects e
  | .rangeValue .. => true
  | .steps ss => ss.any fun | .store _ v => hasSideEffects v | _ => false
  | .array es => es.any (initSideEffects ·.init)
  | .struct ms => ms.any initSideEffects
  | .union _ x => initSideEffects x
  | .none | .empty _ | .string .. => false

/-- The side effects of designating the lvalue `x` without accessing it:
those of its subexpressions, not a volatile access of `x` itself. -/
partial def designatorEffects (x : AExpr) : Bool :=
  match x.node with
  | .var _ | .stringLit _ => false
  | .member y _ _ => designatorEffects y
  | .deref y _ => hasSideEffects y
  | _ => hasSideEffects x
end

/-! ## Arithmetic constants -/

/-- A folded arithmetic value. -/
inductive CVal where
  | int (v : Int)
  | flt (v : FloatBits)
  /-- A complex value: its parts, in the format of the real type. -/
  | cpx (re im : FloatBits)
  deriving Inhabited

open LeanCFrontend.Float (Exact exactOf ofExact precisionOf)

/-- Floating `+`, `-`, `*` or `/` as GCC folds it: IEEE arithmetic
(`lean-hardware-float`'s C view; the folded results of finite operands,
infinities and division by zero are the same on both targets), except for
the NaNs. A NaN operand gives itself, quietened, the first when both are
(as on x86-64); an invalid operation gives the quiet NaN with an empty
payload that GCC's folding produces whatever the target: positive for `+`
and `-`, with the sign of the product or quotient of the operands' signs
for `*` and `/`. `none` for another operator. -/
def fltArith (op : ArithOp) (a b : FloatBits) : Option FloatBits := do
  if a.isNaN then return a.quiet
  if b.isNaN then return b.quiet
  let r ← match op with
    | .add => some (a.add false b)
    | .sub => some (a.sub false b)
    | .mul => some (a.mul false b)
    | .div => some (a.div false b)
    | _ => none
  if r.isNaN then
    return FloatBits.qNaN a.format (if op == .add || op == .sub then false else a.signbit != b.signbit)
  return r

/-- Whether a value is zero, for `!`, `&&`, `||`, `?:` and `_Bool`. -/
def CVal.isZero : CVal → Bool
  | .int v => v == 0
  | .flt v => v.isZero
  | .cpx re im => re.isZero && im.isZero

/-- A floating value converted to the format `fk` (C11 6.3.1.5): exact
or rounded to nearest; infinities kept, a NaN keeping its sign and the
leading bits of its payload, quietened (the same on both targets). -/
def fltConvert (fk : FloatFormat) (v : FloatBits) : FloatBits := v.convert false fk

/-- A part of a folded complex product or quotient: GCC rounds the exact
value to the format's precision with an unbounded exponent range, and
then to the format, so a subnormal part is rounded twice (black-box
tests). -/
def roundPart (fk : FloatFormat) (x : Exact) (negZero : Bool) (twice : Bool := true) : FloatBits :=
  ofExact fk (if twice then Float.roundToPrecision fk x else x) negZero

/-- An exact sum `p + q` of two exact values that are the products
`p` (sign `sp` when zero) and `q` (sign `sq`), rounded once to `fk`; the
sign of an exact zero is IEEE's for round to nearest: negative only when
both are negative zeros. -/
def roundSum (fk : FloatFormat) (p q : Exact) (sp sq : Bool) (twice : Bool := true) : FloatBits :=
  let negZero := p.isZero && q.isZero && sp && sq
  roundPart fk (p.add q) negZero twice

/-- An exact value with the sign of a zero: its own sign, or `neg` when
zero. -/
def signOf (x : Exact) (neg : Bool) : Bool := if x.isZero then neg else x.num < 0

/-- The product or quotient of two complex constants with finite parts,
folded exactly as GCC folds them (`docs/AST.md`, *Static and thread
storage*): each part rounded once, overflowing to an infinity, the sign of a
zero part as IEEE arithmetic on the exact products gives it. `none` for a
division by zero. -/
def cpxMulDiv (fk : FloatFormat) (div : Bool) (a b c d : FloatBits) (twice : Bool := true) :
    Option (FloatBits × FloatBits) := do
  let ea ← exactOf a
  let eb ← exactOf b
  let ec ← exactOf c
  let ed ← exactOf d
  let sa := a.signbit
  let sb := b.signbit
  let sc := c.signbit
  let sd := d.signbit
  let ac := ea.mul ec
  let bd := eb.mul ed
  let ad := ea.mul ed
  let bc := eb.mul ec
  if !div then
    -- `(ac - bd) + (ad + bc)i`
    let re := roundSum fk ac bd.neg (sa != sc) (!(sb != sd)) twice
    let im := roundSum fk ad bc (sa != sd) (sb != sc) twice
    return (re, im)
  else
    -- `((ac + bd) + (bc - ad)i) / (c² + d²)`
    let den := (ec.mul ec).add (ed.mul ed)
    if den.isZero then none
    let nre := ac.add bd
    let nim := bc.add ad.neg
    let zre := ac.isZero && bd.isZero && (sa != sc) && (sb != sd)
    let zim := bc.isZero && ad.isZero && (sb != sc) && !(sa != sd)
    let re := roundPart fk (nre.div den) (signOf nre zre) twice
    let im := roundPart fk (nim.div den) (signOf nim zim) twice
    return (re, im)

/-- Whether every part of the exact product or quotient of two complex
constants with finite parts, rounded to the format's precision with an
unbounded exponent range, is representable in the format: then rounding it
again to the format changes nothing. GCC folds such an operation in a
function body, and leaves any other to run time, including a part that
underflows to zero (black-box tests, `docs/AST.md`). -/
def cpxMulDivExact (fk : FloatFormat) (div : Bool) (a b c d : FloatBits) : Bool := Id.run do
  let some ea := exactOf a | return false
  let some eb := exactOf b | return false
  let some ec := exactOf c | return false
  let some ed := exactOf d | return false
  let parts : List Exact :=
    if !div then [(ea.mul ec).add (eb.mul ed).neg, (ea.mul ed).add (eb.mul ec)]
    else
      let den := (ec.mul ec).add (ed.mul ed)
      if den.isZero then [] else
      [((ea.mul ec).add (eb.mul ed)).div den, ((eb.mul ec).add (ea.mul ed).neg).div den]
  return parts.all fun x =>
    let r := Float.roundToPrecision fk x
    r.isZero || match exactOf (ofExact fk r) with
      | some y => y.num * r.den == r.num * y.den
      | none => false

/-- An extended real: a NaN, a signed infinity, or an exact finite value with
the sign of a zero. -/
inductive XReal where
  | nan
  | inf (neg : Bool)
  | fin (x : Exact) (neg : Bool)

namespace XReal

def ofBits (v : FloatBits) : XReal :=
  if v.isNaN then .nan
  else if v.isInf then .inf v.signbit
  else match exactOf v with
    | some x => .fin x v.signbit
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
  | .fin x n => .fin x.neg (!n)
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

/-- Rounded to the format of `fk` as a folded complex part (`roundPart`);
a NaN is GCC's positive quiet NaN. -/
def round (fk : FloatFormat) : XReal → FloatBits
  | .nan => FloatBits.qNaN fk false
  | .inf n => FloatBits.inf fk n
  | .fin x n => roundPart fk x n

end XReal

/-- The product or quotient of two complex constants of which a part is
infinite or a NaN, or a quotient by zero, folded as GCC folds it in static
initialisers (black-box tests on 1500 random operations, GCC 13 and 15
agreeing; `docs/AST.md`): the textbook formula (`(ac - bd) + (ad + bc)i`,
`((ac + bd) + (bc - ad)i)/(c² + d²)`) on extended reals, exactly (`∞ - ∞`
and `0 × ∞` are NaNs), then, when both parts are NaNs, C11 G.5.1's
recovery of infinities in exact arithmetic. Otherwise a part adding
infinities of opposite signs follows the rules below (black-box tests on
about 4700 such operations, GCC 11, 13 and 15 agreeing). -/
def cpxMulDivSpecial (fk : FloatFormat) (div : Bool) (a0 b0 c0 d0 : FloatBits) :
    FloatBits × FloatBits := Id.run do
  let (a, b, c, d) := (XReal.ofBits a0, XReal.ofBits b0, XReal.ofBits c0, XReal.ofBits d0)
  let pInf := XReal.inf false
  let fin (v : XReal) := v.isFin
  if !div then
    let (p, q) := (a.mul c, (b.mul d).negate)
    let (r, t) := (a.mul d, b.mul c)
    let x := p.add q
    let y := r.add t
    if !(x.isNaN && y.isNaN) then
      -- An imaginary part `ad + bc` adding infinities of opposite signs is
      -- `ad` when `a` and `c` are infinite and `b` finite, otherwise (as a
      -- real part adding them) a NaN.
      let y := if XReal.opposedInf r t && a.isInf && fin b && c.isInf then r else y
      return (x.round fk, y.round fk)
    let r1 := a.isInf || b.isInf
    let r2 := c.isInf || d.isInf
    if !r1 && !r2 then return (x.round fk, y.round fk)
    let (a, b, c, d) := if r1 then (a.box, b.box, c.zeroNaN, d.zeroNaN) else (a, b, c, d)
    let (a, b, c, d) := if r2 then (a.zeroNaN, b.zeroNaN, c.box, d.box) else (a, b, c, d)
    return ((pInf.mul ((a.mul c).add (b.mul d).negate)).round fk,
      (pInf.mul ((a.mul d).add (b.mul c))).round fk)
  else
    let den := (c.mul c).add (d.mul d)
    let (p, q) := (a.mul c, b.mul d)
    let (r, t) := (b.mul c, (a.mul d).negate)
    let x := (p.add q).div den
    let y := (r.add t).div den
    if !(x.isNaN && y.isNaN) then
      -- A part adding infinities of opposite signs is computed from the
      -- boxed numerator (C11 G.5.1): `∞ × (box(a)c + box(b)d)` and
      -- `∞ × (box(b)c - box(a)d)`, a NaN when that is zero.
      let (ab, bb) := (a.box, b.box)
      let x := if XReal.opposedInf p q then pInf.mul ((ab.mul c).add (bb.mul d)) else x
      let y := if XReal.opposedInf r t then pInf.mul ((bb.mul c).add (ab.mul d).negate) else y
      return (x.round fk, y.round fk)
    if c.isZero && d.isZero && (!a.isNaN || !b.isNaN) then
      let i := XReal.inf c.neg
      return ((i.mul a).round fk, (i.mul b).round fk)
    if (a.isInf || b.isInf) && fin c && fin d then
      let (a, b) := (a.box, b.box)
      return ((pInf.mul ((a.mul c).add (b.mul d))).round fk,
        (pInf.mul ((b.mul c).add (a.mul d).negate)).round fk)
    if (c.isInf || d.isInf) && fin a && fin b then
      let (c, d) := (c.box, d.box)
      let z := XReal.fin ⟨0, 1⟩ false
      return ((z.mul ((a.mul c).add (b.mul d))).round fk,
        (z.mul ((b.mul c).add (a.mul d).negate)).round fk)
    return (x.round fk, y.round fk)

/-- The complex value of a constant, real or complex, in the format of
`fk`. -/
def CVal.toCpx (fk : FloatFormat) : CVal → FloatBits × FloatBits
  | .int i => (FloatBits.ofInt fk i, .zero fk)
  | .flt v => (fltConvert fk v, .zero fk)
  | .cpx re im => (fltConvert fk re, fltConvert fk im)

/-! ## Address constants -/

/-- The value of a pointer constant (C11 6.6p9). -/
inductive PtrConst where
  /-- An integer value (0 for a null pointer). -/
  | int (v : Int)
  /-- The address of `symbol` plus `offset` bytes. -/
  | addr (symbol : String) (offset : Int)
  /-- The address of label `label` of the function whose symbol (or key,
  `linkKey`) is `fn` (`ExprNode.labelAddr`). -/
  | label (fn label : String)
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

/-! ## Free floating results in folding -/

/-- Folding (`evalArith`), recording where it first evaluates a floating
operation whose result is free (`FloatBits.isFree`: an operation that is
not exact with an operand part that is a signalling NaN or a NaN result part;
`docs/INTERP.md`, *Free floating results*), as the interpreter does when it
evaluates the same expression. -/
abbrev AEval := StateT (Option SrcPos) CEval

/-- Pointer constants (`ptrConst`), recording free floating operations in
the conditions they evaluate, as `AEval`. -/
abbrev PEval := StateT (Option SrcPos) Option

/-- A floating operation at `loc` on the parts `ops` gave the parts `rs`:
record it if its result is free and none was recorded before. -/
def noteFree (loc : SrcPos) (exact : Bool) (ops rs : List FloatBits) : AEval Unit :=
  modify fun f => if f.isNone && FloatBits.isFree exact ops rs then some loc else f

/-- `CVal.toCpx`, recording the conversions of floating parts (exact when
the format does not change). -/
def toCpxNote (loc : SrcPos) (fk : FloatFormat) (v : CVal) : AEval (FloatBits × FloatBits) := do
  match v with
  | .int i => return (FloatBits.ofInt fk i, .zero fk)
  | .flt x =>
    let r := fltConvert fk x
    noteFree loc (r.format == x.format) [x] [r]
    return (r, .zero fk)
  | .cpx a b =>
    let (ra, rb) := (fltConvert fk a, fltConvert fk b)
    noteFree loc (ra.format == a.format) [a, b] [ra, rb]
    return (ra, rb)

mutual
/-- Fold an arithmetic constant expression (C11 6.6p8): integer, floating
and character constants, `sizeof` and `_Alignof` results, and casts between
arithmetic types, combined by operators other than assignment, increment,
call and comma. The state records the first free floating operation
evaluated (`AEval`): operands first, and of `&&`, `||` and `?:` only the
operands evaluated. -/
partial def evalArith (s : State) (e : AExpr) : AEval CVal := do
  let t := s.target
  let notC {α} (why : String) : CEval α := throw (.notConstant e.loc why)
  let fmtOf (ty : CType) : CEval (Option FloatFormat) :=
    match ty with
    | .float fk => if floatSupported t fk then pure (some (t.floatFormat fk)) else notC "a long double value"
    | _ => pure none
  let cfmtOf (ty : CType) : CEval (Option FloatFormat) :=
    match ty with
    | .complex .longDouble => notC "a long double _Complex value"
    | .complex fk => fmtOf (.float fk)
    | _ => pure none
  -- A floating operation of `e`, recorded.
  let ar (op : ArithOp) (x y : FloatBits) : AEval FloatBits := do
    match fltArith op x y with
    | some z => noteFree e.loc false [x, y] [z]; pure z
    | none => notC "an integer operator on floating values"
  let neg (x : FloatBits) : AEval FloatBits := do
    noteFree e.loc true [x] [x.neg]; pure x.neg
  if let some f ← cfmtOf e.ty.ty then
    match e.node with
    | .complexConst re im => return .cpx re im
    | .builtin .complex #[x, y] _ _ =>
      -- The parts, of the real type: no conversion.
      let (re, _) := (← evalArith s x).toCpx f
      let (im, _) := (← evalArith s y).toCpx f
      return .cpx re im
    | .conv .lvalue x _ _ =>
      match namedConstantT s x with
      | some (.scalar v) => return ← evalArith s (.ofAst v)
      | some .zero => return .cpx (.zero f) (.zero f)
      | _ => notC "an object's value"
    | .conv kind x _ _ =>
      if !(kind matches .usualArith | .cast | .assign) then
        notC "a conversion that is not allowed in an arithmetic constant expression"
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      let (re, im) ← toCpxNote e.loc f (← evalArith s x)
      return .cpx re im
    | .unary .neg _ x =>
      let (re, im) := (← evalArith s x).toCpx f
      return .cpx (← neg re) (← neg im)
    | .arith op _ l r _ =>
      let vl ← evalArith s l
      let vr ← evalArith s r
      -- Only the parts computed are operations: a part copied from a real
      -- operand's complex partner is not (Annex G's mixed operations).
      match vl, vr, op with
      | .cpx a b, .cpx c d, .add | .cpx a b, .cpx c d, .sub =>
        return .cpx (← ar op a c) (← ar op b d)
      | .cpx a b, .flt x, .add | .cpx a b, .flt x, .sub => return .cpx (← ar op a x) b
      | .flt x, .cpx c d, .add => return .cpx (← ar op x c) d
      | .flt x, .cpx c d, .sub => return .cpx (← ar op x c) (← neg d)
      | .cpx a b, .flt x, .mul | .cpx a b, .flt x, .div =>
        return .cpx (← ar op a x) (← ar op b x)
      | .flt x, .cpx c d, .mul => return .cpx (← ar op x c) (← ar op x d)
      | _, _, .mul | _, _, .div =>
        let (a, b) := vl.toCpx f
        let (c, d) := vr.toCpx f
        let special := ![a, b, c, d].all (·.isFinite) || (op == .div && c.isZero && d.isZero)
        -- (`cpxMulDiv` fails only on a quotient by zero, which is special.)
        let (re, im) := if special then cpxMulDivSpecial f (op == .div) a b c d
          else (cpxMulDiv f (op == .div) a b c d).getD (cpxMulDivSpecial f (op == .div) a b c d)
        noteFree e.loc false [a, b, c, d] [re, im]
        return .cpx re im
      | _, _, _ => notC "an operator that does not apply to complex values"
    | .cond c a b => return ← (if (← evalArith s c).isZero then evalArith s b else evalArith s a)
    | _ => notC "an expression that is not an arithmetic constant"
  match e.node with
  | .intConst v => return .int v
  | .sizeofType _ v | .alignofType _ v => return .int v
  | .complexPart imag x =>
    match ← evalArith s x with
    | .cpx re im => return .flt (if imag then im else re)
    | _ => notC "a part of a non-complex value"
  | .floatConst v =>
    match ← fmtOf e.ty.ty with
    | some _ => return .flt v
    | none => notC "a floating constant of non-floating type"
  | .conv .lvalue x _ _ =>
    if let .complexPart imag y := x.node then
      -- A part of a `constexpr` complex object.
      match namedConstantT s y, ← fmtOf e.ty.ty with
      | some (.scalar v), _ =>
        match ← evalArith s (.ofAst v) with
        | .cpx re im => return .flt (if imag then im else re)
        | _ => notC "a part of a non-complex value"
      | some .zero, some f => return .flt (.zero f)
      | _, _ => notC "an object's value"
    else
    match namedConstantT s x, ← fmtOf e.ty.ty with
    | some (.scalar v), _ => evalArith s (.ofAst v)
    | some .zero, some f => return .flt (.zero f)
    | some .zero, none => if e.ty.ty.isInteger then return .int 0 else notC "an object's value"
    | _, _ => notC "an object's value"
  | .conv .toBool x _ _ =>
    -- A pointer constant converts too: null to 0, an address to 1.
    if x.ty.ty.isPointer || x.ty.ty matches .nullptr then
      match (ptrConstP s x).run (← get) with
      | some (.int v, f) => set f; return .int (if v == 0 then 0 else 1)
      | some (.addr sym _, f) =>
        set f
        if weakUndefined s sym then notC "the address of an undefined weak symbol, which may be null"
        return .int 1
      | some (.label .., f) => set f; return .int 1
      | none => notC "a pointer that is not an address constant"
    else
      let v ← evalArith s x
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      return .int (if v.isZero then 0 else 1)
  | .conv kind x _ _ =>
    if !(kind matches .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion) then
      notC "a conversion that is not allowed in an arithmetic constant expression"
    if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
    -- A complex value converts to a real type by its real part (6.3.1.7).
    let v ← match ← evalArith s x with
      | .cpx re _ => pure (CVal.flt re)
      | v => pure v
    match intKindOf? s e.ty.ty, ← fmtOf e.ty.ty with
    | some k, _ =>
      if k == .bool then return .int (if v.isZero then 0 else 1)
      match v with
      | .int i => return .int (wrapTo t k i)
      | .cpx .. => notC "a complex value"
      | .flt v =>
        match v.trunc? with
        | none => notC "an infinite or NaN value converted to an integer"
        | some i =>
          if !fitsIn t k i then notC "a floating value that does not fit the integer type"
          return .int i
    | none, some f =>
      match v with
      | .int i => return .flt (FloatBits.ofInt f i)
      | .flt v =>
        let r := fltConvert f v
        noteFree e.loc (r.format == v.format) [v] [r]
        return .flt r
      | .cpx .. => notC "a complex value"
    | none, none => notC "a conversion to a non-arithmetic type"
  | .unary op kind x =>
    match ← evalArith s x, op with
    | .int v, .neg => return .int (← normArith kind (-v))
    | .int v, .bitNot => return .int (← normArith kind (-v - 1))
    | .flt b, .neg => return .flt (← neg b)
    | .flt _, .bitNot => notC "~ on a floating value"
    | .cpx .., _ => notC "a complex operand"
  | .logNot x => return .int (if (← evalArith s x).isZero then 1 else 0)
  | .arith op kind l r _ =>
    match ← evalArith s l, ← evalArith s r with
    -- The operator applies to the operands' values, already evaluated.
    | .int a, .int b => return .int (← foldIntArith e.loc op kind a b)
    | .flt a, .flt b => return .flt (← ar op a b)
    | _, _ => notC "mixed integer and floating operands"
  | .cmp op _ l r _ =>
    let res : Bool ← match ← evalArith s l, ← evalArith s r with
      | .int a, .int b => pure (match op with
        | .lt => a < b | .gt => a > b | .le => a ≤ b | .ge => a ≥ b
        | .eq => a == b | .ne => a != b)
      | .flt a, .flt b =>
        pure (match a.compare? b, op with
          | none, .ne => true
          | none, _ => false
          | some o, .lt => o == .lt | some o, .gt => o == .gt
          | some o, .le => o != .gt | some o, .ge => o != .lt
          | some o, .eq => o == .eq | some o, .ne => o != .eq)
      | .cpx a b, .cpx c d =>
        let eq := a.compare? c == some .eq && b.compare? d == some .eq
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
  | .builtin b args _ _ =>
    -- A bit builtin of a constant, where it is defined, as `evalIntConst`.
    match b.bitWidth?, args.toList with
    | some w, [x] =>
      match ← evalArith s x with
      | .int v =>
        match b.bitValue (v % (2 ^ w : Int)).toNat with
        | some r => return .int r
        | none => notC s!"{(b.defaultName.drop "__builtin_".length).toString} of zero, which is undefined"
      | _ => notC "a builtin of a non-integer value"
    | _, [x, y, c] =>
      match b with
      | .overflowP op sg w =>
        if !(c.toAst s.lowerCtx).effectFree then notC "an overflow predicate whose third operand has side effects"
        match ← evalArith s x, ← evalArith s y with
        | .int vx, .int vy => return .int (Ast.Builtin.overflowPValue op sg w vx vy)
        | _, _ => notC "an overflow predicate of non-integer values"
      | _ => notC "a builtin call that is not a constant"
    | _, _ => notC "a builtin call that is not a constant"
  | _ => notC "an expression that is not an arithmetic constant"

/-- The address designated by a static lvalue (`PEval`: recording the free
floating operations of the conditions it evaluates). -/
partial def lvalueAddrP (s : State) (e : AExpr) : PEval (String × Int) :=
  match e.node with
  | .var (.global sym _) =>
    -- The address of a thread-local object is not an address constant: it
    -- differs between threads (C11 6.6p9 counts only static storage).
    -- A reference names a declared object by its key (`linkKey`), and a
    -- lifted block-scope object by its symbol.
    let idx := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
      else match s.symbols[sym]? with
        | some (.global idx) => some idx
        | _ => none
    if ((idx.bind (s.globals[·]?)).map (·.threadLocal)).getD false then failure else pure (sym, 0)
  | .stringLit sym => pure (sym, 0)
  | .member x c i => do
    let (sym, o) ← lvalueAddrP s x
    return (sym, o + memberOffset s c i)
  | .deref p _ => do
    match ← ptrConstP s p with
    | .addr sym o => return (sym, o)
    | _ => failure
  | _ => failure

/-- The value of an address constant or integer-valued pointer constant
(`PEval`, as `lvalueAddrP`). -/
partial def ptrConstP (s : State) (e : AExpr) : PEval PtrConst :=
  match e.node with
  -- `&*q` is `q`, not dereferenced (C11 6.5.3.2p3), also when it is an
  -- integer value (`&*(int *)0`).
  | .addrOf x =>
    match x.node with
    | .deref q _ => ptrConstP s q
    | _ => do
      let (sym, o) ← lvalueAddrP s x
      return .addr sym o
  | .conv .arrayDecay x _ _ | .conv .functionDecay x _ _ => do
    let (sym, o) ← lvalueAddrP s x
    return .addr sym o
  | .conv .pointerToPointer x _ _ => ptrConstP s x
  -- A pointer cast that needs no conversion.
  | .conv .cast x _ _ => if e.ty.ty.isPointer then ptrConstP s x else failure
  | .conv .nullToPointer _ _ _ => pure (.int 0)
  -- A named constant: a `constexpr` pointer object or member (C23 6.6p7),
  -- which is null.
  | .conv .lvalue x _ _ =>
    match namedConstantT s x with
    | some (.scalar v) => ptrConstP s (.ofAst v)
    | some .zero => pure (.int 0)
    | _ => failure
  -- The selected arm of a conditional with a constant condition.
  | .cond c a b => do
    let nz : Bool ←
      if c.ty.ty.isPointer || c.ty.ty matches .nullptr then do
        match ← ptrConstP s c with
        | .int v => pure (v != 0)
        | .addr sym _ => if weakUndefined s sym then failure else pure true
        | .label .. => pure true
      else do
        match ((evalArith s c).run (← get)).run false with
        | .ok ((v, f), _) => set f; pure !v.isZero
        | .error _ => failure
    ptrConstP s (if nz then a else b)
  -- An integer-valued pointer is its bits: the value modulo 2^(pointer
  -- width), as GCC converts (so `(void *)((unsigned __int128)1 << 64)` is
  -- null).
  | .conv .intToPointer x _ _ =>
    match (evalIntConst s x.toAstConst).run false with
    | .ok (v, _) => pure (.int (v % (2 ^ (8 * s.target.pointer.size) : Nat)))
    | .error _ => failure
  | .ptrAdd p i sz sub => do
    let pc ← ptrConstP s p
    match pc, (evalIntConst s i.toAstConst).run false with
    | .addr sym o, .ok (k, _) =>
      return .addr sym (if sub then o - k * sz else o + k * sz)
    | .int v, .ok (k, _) =>
      return .int ((if sub then v - k * sz else v + k * sz) % (2 ^ (8 * s.target.pointer.size) : Nat))
    | _, _ => failure
  | .intConst v => if e.ty.ty matches .nullptr then pure (.int v) else failure
  | .labelAddr f l => pure (.label f l)
  | _ => failure
end

/-- `evalArith` without the free-operation record. -/
def evalArithV (s : State) (e : AExpr) : CEval CVal := (evalArith s e).run' none

/-- `evalArith`, with the first free floating operation it evaluates. -/
def evalArithF (s : State) (e : AExpr) : CEval (CVal × Option SrcPos) := (evalArith s e).run none

/-- The address designated by a static lvalue. -/
def lvalueAddr (s : State) (e : AExpr) : Option (String × Int) := (lvalueAddrP s e).run' none

/-- The value of an address constant or integer-valued pointer constant. -/
def ptrConst (s : State) (e : AExpr) : Option PtrConst := (ptrConstP s e).run' none

/-- `ptrConst`, with the first free floating operation of the conditions it
evaluates. -/
def ptrConstF (s : State) (e : AExpr) : Option (PtrConst × Option SrcPos) := (ptrConstP s e).run none

/-! ## Static initialisers -/

/-- The element and member types an `ITree` follows. -/
def arrayElem (t : QualType) : Option (QualType × Nat) :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (e, n)
  | _ => none

/-- Folding static initialisers: errors, the positions of the constant
expressions whose signed arithmetic overflowed (folded modulo 2^width, as
GCC does; the caller warns), and the first floating operation evaluated
whose result is free (`GlobalInit.freeFloat`). -/
abbrev StaticM := StateT (Array SrcPos × Option SrcPos) (Except (SrcPos × String × String))

/-- Record the free floating operation `f` of a scalar's folding, unless an
earlier one was recorded. -/
def noteStaticFree (f : Option SrcPos) : StaticM Unit :=
  modify fun (o, g) => (o, g <|> f)

/-- A pointer constant with the arithmetic condition of each conditional on
its path folded to the integer constant 1 or 0 (`ptrConst`), so that the
condition is an integer constant expression whatever its type (`1.0i ? &a :
&b`), its integer operands folded to integer constants, and the named
constants it reads (C23 `constexpr`) replaced by their values: a constant
that reads no object (`Check.asmSymbolicImm`). -/
partial def foldPtrConds (s : State) (e : AExpr) : AExpr :=
  let re (n : ExprNode) : AExpr := .mk n e.ty e.cat e.loc e.span
  let int (x : AExpr) : AExpr := match (evalIntConst s x.toAstConst).run false with
    | .ok (v, _) => .mk (.intConst v) x.ty.unqual .rvalue x.loc x.span
    | .error _ => x
  match e.node with
  -- Through the lvalue whose address it is (`&(c ? a : b)[1]`).
  | .conv .arrayDecay x _ _ => re (.conv .arrayDecay (foldLvalue x) false false)
  | .conv .functionDecay x _ _ => re (.conv .functionDecay (foldLvalue x) false false)
  | .addrOf x => re (.addrOf (foldLvalue x))
  | .conv .intToPointer x c fa => re (.conv .intToPointer (int x) c fa)
  | .conv .lvalue x _ _ =>
    match namedConstantT s x with
    | some (.scalar v) => foldPtrConds s (.ofAst v)
    | some .zero => re (.conv .nullToPointer (.mk (.intConst 0) (.ofType (.int .int)) .rvalue e.loc e.span) false false)
    | _ => e
  | .conv k x c _ =>
    if k matches .pointerToPointer || (k matches .cast && e.ty.ty.isPointer) then
      re (.conv k (foldPtrConds s x) c false)
    else e
  | .ptrAdd p i sz sub => re (.ptrAdd (foldPtrConds s p) (int i) sz sub)
  | .cond c a b =>
    -- The truth of a constant condition: then only the selected arm is
    -- kept (the other need not be constant, nor refer to no automatic
    -- object: `1 ? &g : p`), as the arm itself when it has the type of the
    -- conditional, and otherwise with the other arm a null pointer.
    let truth : Option Bool :=
      if c.ty.ty.isPointer || c.ty.ty matches .nullptr then
        match ptrConst s c with
        | some (.int v) => some (v != 0)
        | some (.addr sym _) => if weakUndefined s sym then none else some true
        | some (.label ..) => some true
        | none => none
      else match (evalArithV s c).run false with
        | .ok (v, _) => some !v.isZero
        | .error _ => none
    match truth with
    | some t =>
      let (sel, dead) := if t then (a, b) else (b, a)
      let sel := foldPtrConds s sel
      if sel.ty.ty == e.ty.ty then sel
      else
        let zero : AExpr := .mk (.intConst 0) (.ofType (.int .int)) .rvalue dead.loc dead.span
        let null : AExpr := if dead.ty.ty matches .nullptr then .mk (.intConst 0) dead.ty .rvalue dead.loc dead.span
          else .mk (.conv .nullToPointer zero false false) dead.ty .rvalue dead.loc dead.span
        let c' : AExpr := .mk (.intConst (if t then 1 else 0)) (.ofType (.int .int)) .rvalue c.loc c.span
        re (if t then .cond c' sel null else .cond c' null sel)
    | none => re (.cond (foldPtrConds s c) (foldPtrConds s a) (foldPtrConds s b))
  | _ => e
where
  /-- The lvalue `x` (`lvalueAddr`) with the conditions of the pointer
  constants it is reached through folded. -/
  foldLvalue (x : AExpr) : AExpr :=
    let re (n : ExprNode) : AExpr := .mk n x.ty x.cat x.loc x.span
    match x.node with
    | .member y c i => re (.member (foldLvalue y) c i)
    | .deref p sb => re (.deref (foldPtrConds s p) sb)
    | _ => x

/-- The truth value of a pointer constant converted to `_Bool`: 0 for a
null (or zero-valued) pointer, 1 for any other value or an address,
unless the address may be null (that of an undefined weak symbol). -/
def ptrTruth (s : State) (x : AExpr) : Option (Nat × Option SrcPos) :=
  match ptrConstF s x with
  | some (.int v, free) => some (if v == 0 then 0 else 1, free)
  | some (.addr sym _, free) => if weakUndefined s sym then none else some (1, free)
  | some (.label .., free) => some (1, free)
  | none => none

/-- The value of a folded static initialiser that is a pointer constant
converted to `_Bool` (`staticScalar`). -/
def boolInitValue (s : State) (e : AExpr) : Option Nat :=
  match e.node with
  | .conv .toBool x _ _ => (ptrTruth s x).map (·.1)
  | _ => none

/-- Fold the scalar initialiser `e` (already converted to `t`) of an object
with static storage. One that is not constant but takes the address of a
label (`&&L`) is refused as unsupported: GCC folds more operations on
label addresses (an offset, `&&a - &&b`) than the static data can carry
(`DataItem.labelAddr`, an address with no offset). -/
def staticScalar (s : State) (t : QualType) (e : AExpr) : StaticM AExpr :=
  tryCatch (staticScalarCore s t e) fun (p, id, msg) =>
    if id == "init.not-constant" &&
        TypedSource.foldE (fun b x => b || x.node matches .labelAddr ..) (fun b _ => b) false e then
      throw (p, "unsupported.label-address",
        "initializer element takes the address of a label other than as a pointer, an integer of pointer width or a conversion to _Bool")
    else throw (p, id, msg)
where
  staticScalarCore (s : State) (t : QualType) (e : AExpr) : StaticM AExpr := do
  let ty := t.unqualNonAtomic
  let mk (n : ExprNode) : AExpr := .mk n ty .rvalue e.loc e.span
  -- A pointer constant converted to `_Bool` keeps its operand (as one
  -- converted to an integer does), with the conditions on its path folded
  -- (`foldPtrConds`); its value is 0 or 1 (`ptrTruth`).
  if let .conv .toBool x c _ := e.node then
    if ty.ty == .int .bool && (x.ty.ty.isPointer || x.ty.ty matches .nullptr) then
      match ptrTruth s x with
      | some (_, free) =>
        noteStaticFree free
        return mk (.conv .toBool (foldPtrConds s x) c false)
      | none =>
        match ptrConst s x with
        | some (.addr ..) =>
          throw (e.loc, "init.not-constant",
            "initializer element is not constant: the address of an undefined weak symbol, which may be null")
        | _ => throw (e.loc, "init.not-constant",
            "initializer element is not constant: a pointer that is not an address constant")
  if t.ty.nonAtomic.isArithmetic then
    match (evalArithF s e).run false with
    | .ok ((v, free), ovf) =>
      if ovf then modify fun (o, f) => (o.push e.loc, f)
      noteStaticFree free
      match v with
      | .int v => return mk (.intConst v)
      | .flt v => return mk (.floatConst v)
      | .cpx re im => return mk (.complexConst re im)
    | .error (.unsupported p id msg) => throw (p, id, msg)
    | .error (.notConstant p why) =>
      -- `(long)&x`: an address constant converted to an integer of
      -- pointer width, as GCC accepts.
      if let .conv .pointerToInt a c _ := e.node then
        if (typeLayout s t.ty.nonAtomic).map (·.size) == some s.target.pointer.size then
          if (ptrConst s a).isSome then return mk (.conv .pointerToInt (foldPtrConds s a) c false)
        -- An integer-valued pointer constant (`(int)(void *)0`, or the
        -- implicit conversion `-fpermissive` allows): its bits, converted
        -- to the integer type as GCC does, sign-extended to a wider one
        -- (`(__int128)(void *)-1` is -1) on both targets.
        if let some (.int v, free) := ptrConstF s a then
          if let some k := intKindOf? s ty.ty then
            noteStaticFree free
            let w := 8 * s.target.pointer.size
            let sv : Int := if v ≥ 2 ^ (w - 1) then v - (2 ^ w : Nat) else v
            return mk (.intConst (wrapTo s.target k sv))
      throw (p, "init.not-constant", s!"initializer element is not constant: {why}")
    | .error (.divByZero p) => throw (p, "init.not-constant", "division by zero in a constant expression")
  else if t.ty.nonAtomic.isPointer || t.ty.nonAtomic matches .nullptr then
    match ptrConstF s e with
    | some (_, free) => noteStaticFree free; return foldPtrConds s e
    | none => throw (e.loc, "init.not-constant", "initializer element is not constant")
  else
    throw (e.loc, "init.not-constant", "initializer element is not a constant")

/-- A resolved initialiser as written, typed (`TypedSource.StaticInit`). -/
partial def ITree.typed : ITree → TypedSource.StaticInit
  | .none | .empty _ => .zero
  | .expr e _ _ => .scalar e
  | .string units _ => .string units
  | .arr entries => .array (entries.map fun (lo, hi, t) => (lo, hi, t.typed))
  | .struct members => .struct (members.map (·.typed))
  | .uni idx v => .union idx v.typed

/-- Convert a resolved initialiser of an object of type `t` with static
storage to the typed form, folding every scalar. -/
partial def toStatic (s : State) (t : QualType) : ITree → StaticM StaticInit
  | .none | .empty _ => return .zero
  | .expr e _ _ =>
    match t.ty.nonAtomic with
    | .composite _ | .array .. => throw (e.loc, "init.not-constant", "initializer element is not constant")
    | _ => return .scalar ((← staticScalar s t e).toAst s.lowerCtx)
  | .string units _ =>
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
  | f32 (bits : BitVec 32)
  | f64 (bits : BitVec 64)
  | f80 (bits : BitVec 80)
  | f128 (bits : BitVec 128)
  | addr (symbol : String) (offset : Int)
  | label (fn label : String)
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
    | .floatConst (.binary32 b), .float _ => push (.f32 b)
    | .floatConst (.binary64 b), .float _ => push (.f64 b)
    | .floatConst (.x87Extended b), .float _ => push (.f80 b)
    | .floatConst (.binary128 b), .float _ => push (.f128 b)
    | .complexConst (.binary32 re) (.binary32 im), .complex _ =>
      let st := push (.f32 re)
      { st with pieces := st.pieces.push (off + 4, .f32 im) }
    | .complexConst (.binary64 re) (.binary64 im), .complex _ =>
      let st := push (.f64 re)
      { st with pieces := st.pieces.push (off + 8, .f64 im) }
    | _, _ =>
      match e.node with
      | .conv .toBool .. => match boolInitValue s (.ofAst e) with
        | some v => pushInt v
        | none => st
      | _ =>
      let a := match e.node with
        | .conv .pointerToInt a _ _ => a
        | _ => e
      match ptrConst s (.ofAst a) with
      | some (.int v) => pushInt (toBits (8 * size) v)
      | some (.addr sym o) => push (.addr sym o)
      | some (.label f l) => push (.label f l)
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
            else if let some v := boolInitValue s (.ofAst e) then
              st := writeBits st (off + bf.unitOffset) bf.bitPos bf.width v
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
          match e.node, boolInitValue s (.ofAst e) with
          | .intConst x, _ => writeBits st (off + bf.unitOffset) bf.bitPos bf.width (toBits bf.width x)
          | _, some v => writeBits st (off + bf.unitOffset) bf.bitPos bf.width v
          | _, _ => st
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
      -- The x87 pattern's 10 bytes and the 6 of padding.
      | .f80 b => (if b == 0 then .zeros 16 else .float80 b, 16)
      | .f128 b => (if b == 0 then .zeros 16 else .float128 b, 16)
      | .addr sym off => (.addr sym off, s.target.pointer.size)
      | .label f l => (.labelAddr f l, s.target.pointer.size)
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

/-- The shape of `t`, if it is a complete array or structure or union;
for the structure whose flexible array member a static initialiser is
initialising, with that member's bound (`State.initFlex`). -/
def aggKind (s : State) (t : QualType) : Option AggInfo :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (.array e n)
  | .composite c =>
    match s.initFlex with
    | some (c', ms) => if c == c' then some (.struct c ms) else plain c
    | none => plain c
  | _ => none
where
  plain (c : Nat) : Option AggInfo :=
    match s.composites[c]? with
    | some comp => if comp.isUnion then some (.union c comp.members) else some (.struct c comp.members)
    | none => none

/-- The type of subobject `i` of `t`. -/
def childType (s : State) (t : QualType) (i : Nat) : Option QualType :=
  match aggKind s t with
  | some (.array e n) => if i < n then some e else none
  | some (.struct _ ms) | some (.union _ ms) => ms[i]?.map (·.type)
  | none => none

/-- Whether member `m` takes part in initialisation: unnamed bit-fields do
not (C11 6.7.9p9). -/
def _root_.LeanCFrontend.Ast.Member.initialisable (m : Member) : Bool := !(m.name.isNone && m.bitField.isSome)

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
  | .expr e _ _ => hasSideEffects e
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
the gaps. Returns the new entries, whether `f` reported overriding an
initialiser with side effects, and the initialisers it reported replacing. -/
def updateRange (es : Array (Nat × Nat × ITree)) (lo hi : Nat)
    (f : ITree → Except String (ITree × Bool × Array ITree)) :
    Except String (Array (Nat × Nat × ITree) × Bool × Array ITree) := do
  let i := firstEntryFrom es lo
  if i == es.size then
    -- Past every range: the common case of initialisers in order.
    let (x, _) ← f .none
    return (es.push (lo, hi, x), false, #[])
  -- The entries from `i` to `j - 1` become `mid`.
  let mut mid := #[]
  let mut lost := false
  let mut gone := #[]
  let mut cur := lo
  let mut j := i
  while j < es.size && es[j]!.1 ≤ hi do
    let (a, b, x) := es[j]!
    let a' := max a lo
    if cur < a' then
      let (y, _) ← f .none
      mid := mid.push (cur, a' - 1, y)
    if a < lo then mid := mid.push (a, lo - 1, x)
    let b' := min b hi
    let (y, l, g) ← f x
    lost := lost || l
    -- An entry the elements only cover in part is still the rest's.
    if lo ≤ a && b ≤ hi then gone := gone ++ g
    mid := mid.push (a', b', y)
    if b > hi then mid := mid.push (hi + 1, b, x)
    cur := b' + 1
    j := j + 1
  if cur ≤ hi then
    let (y, _) ← f .none
    mid := mid.push (cur, hi, y)
  -- In place: the entries after `i` are removed and pushed back, so that
  -- designators in increasing order (each splitting the last range, `int
  -- a[N] = { [0 ... N - 1] = v, [1] = 0, [3] = 0, ... }`) cost the entries
  -- after the one they split, not all of them.
  let rest := es.extract j es.size
  let mut out := es
  while out.size > i do out := out.pop
  return (out ++ mid ++ rest, lost, gone)

/-- Set the subobject at `path` to `v`; a step `(lo, hi)` names elements
`lo..hi` of an array (or member `lo` when `lo = hi`). Returns the new tree,
whether the initialiser it overrode had side effects, and the initialisers
it replaced (one in part of a range is still the rest's). -/
partial def ITree.setAt (s : State) (t : QualType) (tree : ITree) (path : List (Nat × Nat)) (v : ITree) :
    Except String (ITree × Bool × Array ITree) :=
  match path with
  | [] => return (v, tree.anySideEffects, if tree.isNone then #[] else #[tree])
  | (i, hi) :: rest => do
    let some ct := childType s t i | throw "designator outside the object"
    -- (A designator into empty braces initialises the rest implicitly.)
    let tree := if tree.isNone || tree matches .empty _ then emptyTree s t else tree
    -- A later designator into an array initialised from a string literal
    -- keeps the literal's other code units (C11 6.7.9p19). Each unit is
    -- stored as the value of the element type it represents: `"\xff"`
    -- gives -1 in a signed `char` (#187).
    let tree := match tree, arrayElem t with
      | .string units key, some (et, n) =>
        ITree.arr ((List.range (min n units.size)).toArray.map fun k =>
          let unit : Int := (units[k]! : Nat)
          let v : Int := (intKindOf? s et.ty).elim unit (wrapTo s.target · unit)
          let u : AExpr := .mk (.intConst v) et.unqual .rvalue default {}
          (k, k, ITree.expr u u key))
      | x, _ => x
    match tree, aggKind s t with
    | .arr es, _ =>
      let (es', lost, gone) ← updateRange es i hi fun x => x.setAt s ct rest v
      return (.arr es', lost, gone)
    | .struct es, _ =>
      let (c, lost, gone) ← es[i]!.setAt s ct rest v
      return (.struct (es.set! i c), lost, gone)
    | .uni j cur, _ =>
      if j == i then
        let (c, lost, gone) ← cur.setAt s ct rest v
        return (.uni i c, lost, gone)
      let (c, _) ← ITree.none.setAt s ct rest v
      return (.uni i c, cur.anySideEffects, #[cur])
    | .none, some (.union ..) =>
      let (c, lost, gone) ← ITree.none.setAt s ct rest v
      return (.uni i c, lost, gone)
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

/-- The initialiser as written (`TypedSource.Init`) of a resolved
automatic initialiser, from which lowering makes the steps: the first read
of a range temporary in layout order (`shareRangeValue` in `Body.lean`;
`temps` maps each to the value it holds and its declaration) is that
range's value, which
lowering evaluates once, there; the others stay reads of the temporary, so
that the value is stored once however many pieces of the range later
designators leave. (A range's elements have one key, and lowering keeps
the steps of a key in layout order, so the first in layout order is the
first in list order, `TypedSource.initSteps`.) -/
partial def ITree.toInit (temps : Std.HashMap String (AExpr × TypedSource.LocalDecl)) (t : ITree) :
    TypedSource.Init :=
  (go t).run' {}
where
  go : ITree → StateM (Std.HashSet String) TypedSource.Init
  | .none => pure .none
  | .empty k => pure (.empty k)
  | .expr e _ k => do
    match e.node with
    | .conv .lvalue x _ _ =>
      match x.node with
      | .var (.local n) =>
        match temps[n]? with
        | some (v, d) =>
          if (← get).contains n then return .expr e k
          modify (·.insert n)
          return .rangeValue d v k
        | Option.none => return .expr e k
      | _ => return .expr e k
    | _ => return .expr e k
  | .string us k => pure (.string us k)
  | .arr es => return .array (← es.mapM fun (lo, hi, x) => return .mk lo hi (← go x))
  | .struct ms => return .struct (← ms.mapM go)
  | .uni i x => return .union i (← go x)

/-! ## `constexpr` objects (C23 6.7.1) -/

/-- Whether some part of an object of this type is `volatile`, `restrict`
or atomic, which a `constexpr` object may not be (C23 6.7.1p5). -/
def hasForbiddenConstexprQual (s : State) (t : QualType) : Bool :=
  anyQualPart s (fun q => q.volatile || q.restrict) t || containsAtomic s t.ty

/-- The value of an arithmetic constant as an exact rational, when finite. -/
def CVal.exact? : CVal → Option Exact
  | .int v => some ⟨v, 1⟩
  | .flt v => exactOf v
  | .cpx re _ => exactOf re

/-- The imaginary part of a value, exactly (zero for a real value). -/
def CVal.imagExact? : CVal → Option Exact
  | .cpx _ im => exactOf im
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
  | .none | .empty _ | .string .. => none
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
  | .expr e src _ =>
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
      else match (evalIntConst s src.toAstConst).run false with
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
      match (evalArithV s src).run false, (evalArithV s e).run false with
      | .ok (a, _), .ok (b, _) =>
        let keeps (x? y? : Option Exact) : Bool :=
          match x?, y? with
          | some x, some y => !(x.lt y || y.lt x)
          -- A finite value that becomes an infinity is not kept exactly.
          | some _, none => false
          -- An infinity or NaN converts exactly only to itself.
          | none, _ => true
        -- A complex value is kept when both parts are (C23 6.7.1p5).
        if keeps a.exact? b.exact? && keeps a.imagExact? b.imagExact? then none else notRep
      | _, _ => none

end LeanCFrontend.Elab
