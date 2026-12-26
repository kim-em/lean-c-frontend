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
- for static and thread storage, the typed initialiser as written, each
  scalar with the folded constant or address constant it gives and the
  pointer constant stored (`TypedSource.StaticInit`), from which lowering
  makes the AST's `StaticInit` and the flattened `DataItem` list
  (`TypedSource/StaticData.lean`).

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

/-- The number of elements an initialiser typed against an unbounded array
(`unboundedFor?`) gives it. -/
def arrayLength : ITree → Nat
  | .arr es => (es.back?.map (·.2.1 + 1)).getD 0
  | .string us _ => us.size
  | _ => 0

def isNone : ITree → Bool
  | .none => true
  | _ => false

end ITree

/-! ## Side effects -/

/-- Whether `e` is a compound literal outside a function, under the nodes
`Expr.node` looks through (`TypedSource.ExprNode.staticCompoundLit`), and
parentheses and generic selections (`(((int){0}), p)`). -/
partial def staticLit (e : AExpr) : Bool :=
  match e.ownNode with
  | .staticCompoundLit _ => true
  | .alignofExpr _ v | .unevaluatedBounds _ v | .folded _ v | .foldedArgs _ v | .extension v | .plus v
  | .calleeWrappers _ v | .realImag _ v | .paren v _ | .generic _ v _ _ _ => staticLit v
  | _ => false

mutual
/-- Whether evaluating an expression may have a side effect: an
assignment, increment, call, `va_arg`, volatile access or statement
expression. With `gcc`, as GCC 14 and 11 count them for `__alignof__`'s
folding (`Elab.gccEffects`, black-box tests, #541, #542): also a compound
literal, at file scope too (`*(char *)((int){0}, p)` is 1 for `long *p`),
and `sizeof` of a variable length array (`(sizeof (vla), p)`). -/
partial def hasSideEffects (e : AExpr) (gcc : Bool := false) : Bool :=
  e.ty.quals.volatile || (gcc && staticLit e) ||
  match e.node with
  | .paren x _ | .sizeofExpr _ x | .offsetof _ _ _ x | .typesCompatible _ _ _ _ x | .generic _ x _ _ _
  | .alignofExpr _ x | .unevaluatedBounds _ x | .folded _ x | .foldedArgs _ x
  | .extension x | .plus x | .calleeWrappers _ x | .staticCompoundLit x | .realImag _ x =>
    hasSideEffects x gcc
  -- (An atomic operation, whose expansion lowering makes: a call, a
  -- compare-exchange loop or an atomic node, each with a side effect.)
  | .builtinCall _ _ _ (.atomic _) | .atomicCompound .. | .atomicOp _ => true
  -- (Not reached: `node` looks through a builtin call.)
  | .builtinCall _ as _ _ => as.any (hasSideEffects · gcc)
  | .vlaSizeofExpr x sz ev => gcc || (ev && hasSideEffects x gcc) || hasSideEffects sz gcc
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. => false
  -- Taking the address of a volatile object (or its decay) does not
  -- access it.
  | .addrOf x | .conv .arrayDecay x _ _ _ | .conv .functionDecay x _ _ _ => designatorEffects x gcc
  | .vlaSizeof _ x => gcc || hasSideEffects x gcc
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .member x _ _
  | .bitField x _ _ | .complexPart _ x => hasSideEffects x gcc
  -- `va_arg` advances its `va_list`.
  | .vaArg _ => true
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => hasSideEffects a gcc || hasSideEffects b gcc
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b =>
    hasSideEffects c gcc || hasSideEffects a gcc || hasSideEffects b gcc
  -- The operand of an object size builtin is not evaluated, and the bit
  -- builtins, `complex`, the overflow predicates and `va_arg_pack_len`
  -- have no side effect of their own (`Ast.Expr.effectFree`).
  | .builtin (.objectSize ..) _ _ _ => false
  | .builtin (.bswap _) args _ _ | .builtin (.clz _) args _ _ | .builtin (.ctz _) args _ _
  | .builtin (.popcount _) args _ _ | .builtin .complex args _ _ | .builtin (.overflowP ..) args _ _
  | .builtin .vaArgPackLen args _ _ => args.any (hasSideEffects · gcc)
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .vlaBoundExpr .. | .vmTypeName .. | .call .. | .builtin .. | .stmtExpr .. => true
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => true
  | .compoundLit _ init _ => gcc || initSideEffects init gcc
  -- (As the literal lowering makes of it.)
  | .vaListCopy x _ => hasSideEffects x gcc
  -- (In a statement expression, which has them.)
  | .stmtExprValue x _ _ => hasSideEffects x gcc

/-- Whether initialising from `i` may have a side effect: a value that
has one, or the assignment of a range temporary (not one of an item later
ones override, which lowering drops). -/
partial def initSideEffects (i : TypedSource.Init) (gcc : Bool := false) : Bool :=
  match i with
  | .expr e _ | .scalar e _ _ _ => hasSideEffects e gcc
  | .rangeValue .. => true
  | .steps ss => ss.any fun | .store _ v => hasSideEffects v gcc | _ => false
  | .list items _ _ => items.any fun it => !it.leftOut && initSideEffects it.init gcc
  | .compound _ _ _ i => initSideEffects i gcc
  | .none | .empty .. | .string .. => false

/-- The side effects of designating the lvalue `x` without accessing it:
those of its subexpressions, not a volatile access of `x` itself. -/
partial def designatorEffects (x : AExpr) (gcc : Bool := false) : Bool :=
  match x.node with
  | .var _ | .stringLit _ => false
  | .member y _ _ => designatorEffects y gcc
  | .deref y _ => hasSideEffects y gcc
  | _ => hasSideEffects x gcc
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

/-- Whether two values are the same: integers, or floating parts with the
same bits (`0.0` and `-0.0` are not). -/
def CVal.same : CVal → CVal → Bool
  | .int a, .int b => a == b
  | .flt a, .flt b => a == b
  | .cpx a b, .cpx c d => a == c && b == d
  | _, _ => false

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
abbrev PtrConst := TypedSource.PtrConst

export TypedSource (arrayElem pushZeros)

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

/-! ## The truth and comparison of pointer constants -/

/-- Whether the lvalue `y` is a thread-local object, or a member of one,
or an element of one of its arrays at a constant index within its bounds
(`a[1]`, not `a[3]` of an `int a[3]`, #631). -/
partial def threadLocalRoot (s : State) (y : AExpr) : Bool :=
  match y.node with
  | .member z _ _ | .bitField z _ _ => threadLocalRoot s z
  | .paren z _ => threadLocalRoot s z
  | .deref p _ =>
    let (q, i?) : AExpr × Option Int := match p.node with
      | .ptrAdd q i _ sub =>
        (q, ((evalIntConst s i.toAstConst).run false).toOption.map fun (v, _) => if sub then -v else v)
      | _ => (p, some 0)
    match q.node, i? with
    | .conv .arrayDecay z _ _ _, some i =>
      match z.ty.ty with
      | .array _ (.fixed n) => 0 ≤ i && i < n && threadLocalRoot s z
      | _ => false
    | _, _ => false
  | .var (.global sym _) =>
    let idx := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
      else match s.symbols[sym]? with
        | some (.global idx) => some idx
        | _ => none
    ((idx.bind (s.globals[·]?)).map (·.threadLocal)).getD false
  | _ => false

/-- What the symbol (or key, `linkKey`) of an address is the address of,
for folding its truth and comparisons: an object (its extent, `none`
while its type is incomplete; whether it is an alias of another symbol), a
function (whose only address is its own), or a string literal (its size).
`none` for a symbol the unit does not know. -/
inductive AddrBase where
  | object (size : Option Nat) (alias : Bool)
  | function (alias : Bool)
  | string (data : Ast.StringData)

def addrBase (s : State) (sym : String) : Option AddrBase :=
  -- An object's extent: its size, and the elements a GNU static
  -- initialiser gives its flexible array member (`flexCount`).
  let flex (idx : Nat) (ty : CType) : Nat :=
    match (s.typedInits[idx]?).map (·.flexCount), ty with
    | some (k + 1), .composite c =>
      match (s.composites[c]?).bind (·.members.back?) with
      | some m => match m.type.ty with
        | .array el _ => (k + 1) * (((typeLayout s el.ty).map (·.size)).getD 0)
        | _ => 0
      | none => 0
    | _, _ => 0
  -- The end of its last member when that is an array, which reaches past
  -- the structure while the object's own initialiser is folded, its
  -- flexible array member then of the elements it gives
  -- (`elabStaticInit`).
  let lastEnd (ty : CType) : Nat :=
    match ty with
    | .composite c =>
      match (s.composites[c]?).bind (·.members.back?) with
      | some m =>
        if m.type.ty matches .array .. then m.offset + (((typeLayout s m.type.ty).map (·.size)).getD 0) else 0
      | none => 0
    | _ => 0
  let obj (idx : Nat) := (s.globals[idx]?).map fun g =>
    AddrBase.object ((typeLayout s g.type.ty).map fun l => max (l.size + flex idx g.type.ty) (lastEnd g.type.ty))
      g.attrs.aliasOf.isSome
  let fn (idx : Nat) := (s.functions[idx]?).map fun f => AddrBase.function f.attrs.aliasOf.isSome
  if sym.startsWith "\x00g" then (sym.drop 2).toNat?.bind obj
  else if sym.startsWith "\x00f" then (sym.drop 2).toNat?.bind fn
  else match s.symbols[sym]? with
    | some (.global idx) => obj idx
    | some (.function idx) => fn idx
    | some .string =>
      (s.strings.find? (·.symbol == sym)).map .string
    | none => none

/-- The reason pointer arithmetic outside its array is refused (`ptrEval`):
an address that is not in its array (or object, an array of one element)
or just past its end (C11 6.5.6p8; for a function or an object of
incomplete type, other than itself). Any such address (`a - 1`, `&x + 2`,
`a[0] + 3` of `int a[2][2]`, `f + 1`) is one whose computation C does not
define, whatever GCC folds it to (`docs/AST.md`, *Static and thread
storage*). -/
def outsideWhy : String :=
  "an address outside its array or object (or past the start of a function or an object of incomplete type), which C does not define (6.5.6p8)"

/-- The reason a fold refuses an integer round trip at an offset
(`PVal.rt`: `(int *)((long)a + 4) == a + 1`). -/
def roundTripWhy : String :=
  "a pointer converted from an address converted to an integer, at an offset from that address, which is not an address constant (6.6p9)"

/-- The extent of the entity whose address `sym` is (`addrBase`): an
object's size (with its flexible array member's elements), a string
literal's, 0 for a function; `none` when unknown (an object of incomplete
type). -/
def objEnd (s : State) (sym : String) : Option Int :=
  match addrBase s sym with
  | some (.object n _) => n.map (·)
  | some (.function _) => some 0
  | some (.string d) => some (d.units.size * (s.target.intLayout d.elem).size)
  | none => none

/-- Whether the symbols `x` and `y` are string literals of the same
elements, neither `__func__` (#638): two such arrays may be one (C11
6.4.5p7), and GCC folds a conditional between them as one (`g ? "ab" :
"ab"`). -/
def sameString (s : State) (x y : String) : Bool :=
  match addrBase s x, addrBase s y with
  | some (.string d), some (.string e) => !d.func && !e.func && d.elem == e.elem && d.units == e.units
  | _, _ => false

/-- A byte range `[lo, hi]` of an object (`hi` unknown for an object of
incomplete type), and whether `o` is in it: an offset of a pointer into it
or just past its end (C11 6.5.6p8); with `hi` unknown, only `lo`. -/
abbrev Extent := Int × Option Int

def Extent.holds (r : Extent) (o : Int) : Bool :=
  r.1 ≤ o && match r.2 with
    | some h => o ≤ h
    | none => o == r.1

/-- A static lvalue as `ptrEval` evaluates it (`lvalP`): its symbol and
offset; its size (`none` for an incomplete type); the array its address
points into (`arr`: the array of an element, or the object itself as an
array of one element, C11 6.5.6p7); the aggregate it is an element or
member of (`agg`); and, as for a pointer (`PVal`), the first operation C
does not define on its path, whether an integer on it overflowed, and
whether it is reached through an integer round trip at an offset. -/
structure LVal where
  sym : String
  off : Int
  size : Option Int
  arr : Extent
  agg : Extent
  ub : Option String := none
  ovf : Bool := false
  rt : Bool := false

/-- The bytes of `l`. -/
def LVal.range (l : LVal) : Extent := (l.off, l.size.map (l.off + ·))

/-- What the evaluation of a pointer constant gives (`ptrEval`), in one
pass: its value (GCC's, also where C does not define it); for an address,
the array it points into, an object not an array counting as an array of
one element (6.5.6p7), in which its arithmetic must stay (`ext`, 6.5.6p8),
and the aggregate whose member or element it points to (`agg`), in which
two pointers are ordered (6.5.8p5); the first operation on its path that C
does not define (`ub`: arithmetic leaving its array, on a null or
integer-valued pointer, an lvalue just past an array's end); and whether
an integer constant on its path overflowed (`ovf`), which the folder flags
as for arithmetic (`const.overflow`); and whether it is converted from an
address converted to an integer at an offset from that address (`rt`:
`(int *)((long)a + 4)`, not an address constant, 6.6p9, which a pointer
object keeps, as GCC does, but no fold knows, `ub` saying so). Every fold of a pointer value to an
integer (its truth, comparisons, its conversion to an integer that is not
kept, #332, #333, #334) needs `ub` to be `none`. -/
structure PVal where
  val : PtrConst
  ext : Extent := (0, some 0)
  agg : Extent := (0, some 0)
  ub : Option String := none
  ovf : Bool := false
  rt : Bool := false
  deriving Inhabited

/-- The truth of a pointer constant (C11 6.3.1.2, 6.5.3.3p5, 6.5.13,
6.5.14, 6.5.15): the one rule for the conversion of a pointer constant to
`_Bool`, its use as a condition, and its comparison with a null pointer
(`ptrCompare`), wherever a static initialiser folds it away. Known only
when its evaluation is one C defines (`PVal.ub`); then an integer value is
true unless 0, the address of a label is true, and an address is true
unless it is that of an undefined weak symbol, which may be null
(`weakUndefined`). Otherwise the reason it is not known. -/
def ptrTruthE (s : State) (p : PVal) : Except String Bool :=
  match p.ub, p.val with
  | some why, _ => .error why
  | none, .int v => .ok (v != 0)
  | none, .label .. => .ok true
  | none, .addr sym _ =>
    if weakUndefined s sym then .error "the address of an undefined weak symbol, which may be null"
    else .ok true

/-- `ptrTruthE` of a pointer that the initialiser keeps: the operand of a
`_Bool` object's own conversion (#68), whose address arithmetic stays in
the typed initialiser for a consumer to check (as a pointer object's
does), so that only an address that may be null (an undefined weak
symbol's) is refused; its value in `flat` is GCC's, 1 for any address. -/
def ptrTruthKept (s : State) : PtrConst → Except String Bool
  | .addr sym _ =>
    if weakUndefined s sym then .error "the address of an undefined weak symbol, which may be null"
    else .ok true
  | v => ptrTruthE s { val := v }

/-- The value of the comparison `a op b` of two pointer constants, when the
frontend knows it (as GCC folds it, black-box tests), or the reason it
does not. Both evaluations must be ones C defines (`PVal.ub`). Then:
- two integer values (a null pointer is 0) are equal when their values
  are; they are not ordered (6.5.8p5: only pointers into one object are);
- an address and a null pointer are unequal when the address is true
  (`ptrTruthE`), and not ordered;
- two addresses in one object (the same symbol) are equal as their
  offsets are; they are ordered by their offsets when they point into one
  array or aggregate (`PVal.agg`: elements of one array, members of one
  structure, 6.5.8p5; not `a[0] < a[1]` of `int a[2][2]`, elements of two
  rows);
- the addresses of two objects or functions are unequal at the same
  offset in each, unless both may be null (undefined weak symbols); not at
  different offsets (one just past the end of an object may be the start
  of another, 6.5.9p6), nor when either is an alias, nor for two string
  literals one of which begins with the other's code units (which may
  share storage, 6.4.5p7), and they are not ordered;
- the address of a label is equal to itself, and unequal to a null
  pointer.
Anything else (an address and a nonzero integer value) is not known. -/
def ptrCompare (s : State) (op : Ast.CmpOp) (a b : PVal) : Except String Bool :=
  let eqOp := op matches .eq | .ne
  let eq (v : Bool) : Except String Bool := .ok (if op == .eq then v else !v)
  let unordered : Except String Bool :=
    .error "an ordered comparison of pointers that are not into the same array or aggregate (6.5.8p5)"
  let alias (sym : String) : Bool := match addrBase s sym with
    | some (.object _ al) | some (.function al) => al
    | _ => false
  -- Whether two string literals may begin at the same address: when one's
  -- code units begin the other's (6.4.5p7 lets them share storage), or
  -- they are of different element types.
  let mayShare (s₁ s₂ : String) : Option Bool :=
    match addrBase s s₁, addrBase s s₂ with
    | some (.string d₁), some (.string d₂) =>
      let (u₁, u₂) := (d₁.units.toList, d₂.units.toList)
      some (d₁.elem != d₂.elem || u₁.isPrefixOf u₂ || u₂.isPrefixOf u₁)
    | _, _ => none
  match a.ub <|> b.ub with
  | some why => .error why
  | none =>
  match a.val, b.val with
  | .int x, .int y => if eqOp then eq (x == y) else unordered
  | q, .int 0 | .int 0, q => do
    -- (`q` is an address or a label's.)
    let _ ← ptrTruthE s { val := q }
    if eqOp then eq false else unordered
  | .addr s₁ o₁, .addr s₂ o₂ =>
    if s₁ == s₂ then
      if !eqOp && a.agg != b.agg then unordered
      else .ok (match op with
        | .eq => o₁ == o₂ | .ne => o₁ != o₂ | .lt => o₁ < o₂ | .gt => o₁ > o₂
        | .le => o₁ ≤ o₂ | .ge => o₁ ≥ o₂)
    else if !eqOp then unordered
    else if alias s₁ || alias s₂ then
      .error "the addresses of two symbols one of which is an alias, which may be equal"
    else if o₁ != o₂ then
      .error "the addresses of two objects at different offsets, which may be equal (6.5.9p6)"
    else if weakUndefined s s₁ && weakUndefined s s₂ then
      .error "the addresses of two undefined weak symbols, which may both be null"
    else if mayShare s₁ s₂ == some true then
      .error "the addresses of two string literals, which may share storage (6.4.5p7)"
    else eq false
  | .label f₁ l₁, .label f₂ l₂ =>
    if eqOp && f₁ == f₂ && l₁ == l₂ then eq true
    else .error "the addresses of two labels, which may be equal"
  | _, _ => .error "an address compared with an integer-valued pointer, which may be equal"

/-! ## Free floating results in folding -/

/-- Folding (`evalArith`), recording where it first evaluates a floating
operation whose result is free (`FloatBits.isFree`: an operation that is
not exact with an operand part that is a signalling NaN or a NaN result part;
`docs/INTERP.md`, *Free floating results*), as the interpreter does when it
evaluates the same expression. -/
abbrev AEval := StateT (Option SrcPos) CEval

/-- The result or error of `m`, the state as it leaves it (unchanged on
an error). -/
@[inline] def AEval.attempt {α : Type} (m : AEval α) : AEval (Except ConstError α) :=
  tryCatch (Except.ok <$> m) fun err => pure (.error err)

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

/-! ## Integers computed from addresses -/

/-- What an address in an integer is of: a symbol (`PtrConst.addr`), or
a label of a function (`PtrConst.label`, the function then the label). -/
abbrev AddrKey := String × Option String

/-- The conversions on the path of an address in an integer computed from
it (`AddrSum.terms`), newest first, in chunks, the newest first. -/
abbrev Trail := List (List ConvKind)

/-- The value of an integer expression computed from address constants
converted to integers of pointer width (`(unsigned long)&x + 3`), as GCC
folds one: `off` plus each address of `terms` times its coefficient,
modulo 2^(pointer width), or, with no terms, the integer `off`, of the
expression's type. `wits` holds, for each address, a pointer constant
whose value it is plus the offset given, from which the value is written
back as a pointer constant (`AddrSum.ptrExpr`). `ub` and `ovf` are those
of the pointer constants it is computed from (`PVal`), and of the integer
constants: an integer computed from an address C does not define is not
known, and an overflow on the way is flagged. `conds` holds the pointer
conditions of the conditionals it selected an operand of (`c ? (long)&y :
(long)&z`), in the order evaluated, each with the expression kept for it
and its truth, which an address it is written back as is kept under
(`AddrSum.keepConds`, #367). (In the fold of a pointer constant, the
witnesses and the kept conditions are folded, `foldPtrConds.addrSumV`.)
Each term also has its trail: the kinds of the conversions on the
source's path from the address converted (`pointerToInt`) to the sum it
was last merged into (`addScaled`), of the operand whose term survives
there (the left one when both have it), newest first, as chunks that
merges share rather than copy; and `convs` holds the conversions applied
to the whole sum since, newest first (a chunk of each of its terms'
trails when it is merged, so that a conversion costs nothing per
address): the conversions a pointer constant written back for the
address replaces (`AddrSum.replaced`, #451). An integer computed from
addresses in a type of another width (#631) has `bits`, that width; in
any, `exts` holds the extensions of such integers to a wider type, each
the sum extended (of its own width, `bits`), whether it is sign-extended
(`true`) or zero-extended, and its coefficient: the value is `off` plus
each address of `terms` and each extension of `exts` times its
coefficient, modulo 2^`bits` (2^(pointer width) without). A conversion to
a narrower type keeps the low bits, so the sum's arithmetic carries over
(`narrow`); an extension does not (it is not additive), so it is an opaque
part, the same only as an extension of the same sum (`same`). Only a sum
of pointer width without extensions is an address (`plain?`, `truth`,
`intToPtrStep`); of the others, only an integer computed from them is a
constant. -/
structure AddrSum where
  off : Int
  terms : List (AddrKey × Int × Trail) := []
  wits : List (AddrKey × AExpr × Int) := []
  ub : Option String := none
  ovf : Bool := false
  conds : List (AExpr × AExpr × Bool) := []
  convs : List ConvKind := []
  bits : Option Nat := none
  exts : List (Bool × AddrSum × Int) := []

namespace AddrSum

/-- Whether `a` is an integer: no address in it (`off`). -/
def isInt (a : AddrSum) : Bool := a.terms.isEmpty && a.exts.isEmpty

/-- Whether `a` and `b` are the same sum, part by part (normalised,
`addScaled`): of the same width, offset, addresses and extensions. -/
partial def sameSum (a b : AddrSum) : Bool :=
  a.off == b.off && a.bits == b.bits && a.terms.length == b.terms.length &&
    a.terms.all (fun (k, x, _) => b.terms.any fun (k', y, _) => k == k' && x == y) &&
    a.exts.length == b.exts.length &&
    a.exts.all fun (sg, x, c) => b.exts.any fun (sg', y, c') => sg == sg' && c == c' && sameSum x y

/-- The addresses in `a`, those in its extensions' sums included. -/
partial def allKeys (a : AddrSum) : List AddrKey :=
  a.terms.map (·.1) ++ a.exts.flatMap fun (_, x, _) => allKeys x

/-- The witnesses of `a`, those of its extensions' sums included. -/
partial def allWits (a : AddrSum) : List (AddrKey × AExpr × Int) :=
  a.wits ++ a.exts.flatMap fun (_, x, _) => allWits x

/-- `a` with each address `k` renamed `f k`, in its extensions too. -/
partial def rekey (f : AddrKey → AddrKey) (a : AddrSum) : AddrSum :=
  { a with terms := a.terms.map (fun (k, c, tr) => (f k, c, tr)), wits := a.wits.map (fun (k, p, o) => (f k, p, o)),
           exts := a.exts.map fun (sg, x, c) => (sg, rekey f x, c) }

/-- `a` plus `c` times `b`, modulo 2^`w`. -/
def addScaled (w : Nat) (a b : AddrSum) (c : Int) : AddrSum :=
  let m : Int := (2 ^ w : Nat)
  -- (Each trail with its sum's pending conversions as a chunk; a term of
  -- both keeps `a`'s.)
  let chunk (x : AddrSum) (tr : Trail) : Trail := if x.convs.isEmpty then tr else x.convs :: tr
  let aTerms := if a.convs.isEmpty then a.terms else a.terms.map fun (k, y, tr) => (k, y, a.convs :: tr)
  let terms := b.terms.foldl (init := aTerms) fun ts (k, x, trb) =>
    let (y, tr) := ((ts.find? (·.1 == k)).map fun (_, y, tr) => (y, tr)).getD (0, chunk b trb)
    let rest := ts.filter (·.1 != k)
    let z := (y + c * x) % m
    if z == 0 then rest else rest ++ [(k, z, tr)]
  -- (An extension is one part: of the same sign and sum, the same, #631.)
  let exts := b.exts.foldl (init := a.exts) fun es (sg, x, cx) =>
    let same (e : Bool × AddrSum × Int) : Bool := e.1 == sg && sameSum e.2.1 x
    let y := ((es.find? same).map (·.2.2)).getD 0
    let rest := es.filter (!same ·)
    let z := (y + c * cx) % m
    if z == 0 then rest else rest ++ [(sg, x, z)]
  { off := (a.off + c * b.off) % m, terms, exts, bits := a.bits <|> b.bits,
    wits := a.wits ++ b.wits.filter fun (k, _) => !a.wits.any (·.1 == k),
    ub := a.ub <|> b.ub, ovf := a.ovf || b.ovf, conds := a.conds ++ b.conds }

/-- `a` converted to an integer type of `w` bits, narrower than its own
(#631): the low `w` bits of its value, an extension of `exts` from a type
at least as wide replaced by the sum it extends (whose low bits it has),
so that what cancels out in the wider type cancels out here; at the
pointer's width (`p` bits), without `bits`. The conversion (`k`) applies
to the whole. -/
partial def narrow (w p : Nat) (a : AddrSum) (k : ConvKind) : AddrSum :=
  let base : AddrSum := { off := 0, ub := a.ub, ovf := a.ovf }
  let r := base.addScaled w { a with exts := [], bits := none } 1
  -- (An unwrapped extension's sum is narrowed in turn, and a kept one is
  -- merged with an equal one already there, `addScaled`.)
  let r := a.exts.foldl (init := r) fun r (sg, x, c) =>
    if w ≤ x.bits.getD p then r.addScaled w { narrow w p x k with convs := x.convs } c
    else r.addScaled w { off := 0, exts := [(sg, x, 1)] } c
  { r with bits := if w == p || r.isInt then none else some w, convs := [k] }

/-- `a` converted to a pointer of `p` bits: from a wider integer type, its
low `p` bits (`narrow`), as GCC folds `(int *)(__int128)(long)&x` (#631).
The conversion is the pointer's own (`convs` unchanged). -/
def toPtrWidth (p : Nat) (a : AddrSum) : AddrSum :=
  match a.bits with
  | some w => if p < w then { narrow p p a .cast with convs := a.convs } else a
  | none => a

/-- The kinds of the source's conversions that the pointer constant of
the address `key` that `a` is written back as (`ptrExpr`), converted to
a pointer, replaces, in source order: `pointerToInt` of its witness, the
conversions between integers on the path from it to `a`, and the
`intToPointer` of `a` (`Ast.ExprNode.conv`, `replaced`; #451). -/
def replaced (a : AddrSum) (key : AddrKey) : List ConvKind :=
  match a.terms.find? (·.1 == key) with
  | some (_, _, tr) => (a.convs :: tr).flatten.reverse ++ [.intToPointer]
  | none => []

/-- `r` with the `ub` and `ovf` of the operands `xs` it is computed from. -/
def withFlags (r : AddrSum) (xs : List AddrSum) : AddrSum :=
  { r with ub := xs.foldl (fun u x => u <|> x.ub) r.ub, ovf := r.ovf || xs.any (·.ovf) }

/-- Whether `a` and `b` are the same value modulo 2^`w`. -/
def same (w : Nat) (a b : AddrSum) : Bool :=
  let m : Int := (2 ^ w : Nat)
  sameSum { a with off := a.off % m } { b with off := b.off % m }

/-- A bound on the magnitude of the value of `a`, an integer of `w` bits
(#631): its offset's and its extensions', each of a sum of fewer bits
(`p` for a pointer's), as a signed value; `none` with an address of `w`
bits in it, whose value may be any. -/
def bound (w p : Nat) (a : AddrSum) : Option Nat :=
  if !a.terms.isEmpty then none else
  let mag (v : Int) : Nat :=
    let m : Int := (2 ^ w : Nat)
    let v := v % m
    (if 2 * v ≥ m then m - v else v).toNat
  some (a.exts.foldl (init := mag a.off) fun n (_, x, c) => n + mag c * 2 ^ x.bits.getD p)

/-- The offset of `a`, an address plus an offset modulo 2^(pointer
width), as a signed offset (`x - 8`, as GCC writes it). -/
def signedOff (a : AddrSum) (t : Target) : Int :=
  let w := 8 * t.pointer.size
  let o := a.off % ((2 ^ w : Nat) : Int)
  if o ≥ 2 ^ (w - 1) then o - (2 ^ w : Nat) else o

/-- The integer `a` (with no terms) as a constant in place of `x`. -/
def lit (a : AddrSum) (x : AExpr) : AExpr := .mk (.intConst a.off) x.ty .rvalue x.loc x.span

/-- Whether `a` is the integer `c` modulo 2^`w`. -/
def isConst (w : Nat) (a : AddrSum) (c : Int) : Bool :=
  a.isInt && a.off % ((2 ^ w : Nat) : Int) == c % ((2 ^ w : Nat) : Int)

/-- The pointer constant whose value is the address `key` plus `off`
bytes: its witness, or, at another offset, the witness converted to `char
*` plus the difference (`(char *)&x + 3`, as `ptrConst` reads it), an
index of type `ptrdiff_t`, as `index` makes it from its constant (folded,
where the witness is, `foldPtrConds`). A label has no offset
(`DataItem.labelAddr`). -/
def ptrExpr (s : State) (a : AddrSum) (key : AddrKey) (off : Int) (loc : SrcPos) (span : TypedSource.Span)
    (index : AExpr → AExpr := id) : Option AExpr :=
  match a.wits.find? (·.1 == key) with
  | some (_, p, o) =>
    if off == o then some p
    else if key.2.isSome then none
    else
      let d := off - o
      if !fitsIn s.target s.target.ptrdiffT d then none
      else
        let cp : QualType := .ofType (.pointer (.ofType (.int .char)))
        let pc : AExpr := .mk (.conv .pointerToPointer p true false []) cp .rvalue loc span
        let i : AExpr := .mk (.intConst d) (.ofType (.int s.target.ptrdiffT)) .rvalue loc span
        some (.mk (.ptrAdd pc (index i) 1 false) cp .rvalue loc span)
  | none => none

/-- The pointer constant `q` (of the address `a` is written back as) under
the pointer conditions `a` was computed through (`conds`), outermost first:
`c ? q : (T)0` for a true one, `c ? (T)0 : q` for a false one, so that a
static initialiser keeps them (#367), each the expression kept for it
folded by `fold`, its null pointer at the condition. -/
def keepConds (a : AddrSum) (fold : AExpr → AExpr) (q : AExpr) : AExpr :=
  a.conds.foldr (init := q) fun (c, k, t) q =>
    let zero : AExpr := .mk (.intConst 0) (.ofType (.int .int)) .rvalue c.loc c.span
    let null : AExpr := .mk (.conv .nullToPointer zero false false []) q.ty .rvalue c.loc c.span
    .mk (if t then .cond (fold k) q null else .cond (fold k) null q) q.ty .rvalue q.loc q.span

/-- The address `a` is of, as a pointer constant (`(unsigned long)&s.b`,
not `(unsigned long)&s + 4`): its key and offset, when its only term is
the address of its witness, with the witness's offset. -/
def plain? (a : AddrSum) (t : Target) : Option (AddrKey × Int) :=
  if a.bits.isSome || !a.exts.isEmpty then none else
  match a.terms with
  | [(key, 1, _)] =>
    match a.wits.find? (·.1 == key) with
    | some (_, _, o) =>
      let m : Int := (2 ^ (8 * t.pointer.size) : Nat)
      if a.off % m == o % m then some (key, o) else none
    | none => none
  | _ => none

/-- The truth of `a`, when it is computed as C defines (`ub`): an integer
is true unless 0, and an address converted to an integer (`plain?`) has
the truth of the pointer constant (`ptrTruthE`: true unless it may be
null, that of an undefined weak symbol). An address plus an offset, or
another sum, is refused, as GCC does. -/
def truth (s : State) (a : AddrSum) : PEval Bool :=
  if a.ub.isSome then failure
  else if a.isInt then pure (a.off != 0)
  else match a.plain? s.target with
    | some ((sym, none), o) => match ptrTruthE s { val := .addr sym o } with
      | .ok v => pure v
      | .error _ => failure
    | some ((_, some _), _) => pure true
    | none => failure

end AddrSum

/-! The steps of `lvalP` and `ptrEval` at one node, given the evaluation of
its operand: shared with `foldPtrCondsV`, which evaluates each node of a
pointer constant once while it folds it (#396). -/

/-- `lvalP` of the member `i` of the composite `c`, of the lvalue `b`. -/
def lvalMember (s : State) (b : LVal) (c i : Nat) : LVal :=
  let ms := (s.composites[c]?.map (·.members)).getD #[]
  let mo := b.off + memberOffset s c i
  let mty := (ms[i]?).map (·.type.ty)
  let mEnd : Option Int := ((mty.bind (typeLayout s ·)).map (·.size)).map (mo + ·)
  let last := i + 1 == ms.size && mty.any (· matches .array ..)
  let hi := if last then b.range.2 <|> mEnd else mEnd
  let r : Extent := (mo, hi)
  { sym := b.sym, off := mo, size := hi.map (· - mo), arr := r, agg := b.range, ub := b.ub, ovf := b.ovf, rt := b.rt }

/-- `lvalP` of the lvalue `e`, `*p` with `p` evaluated to `pv`. -/
def lvalDeref (s : State) (e : AExpr) (pv : PVal) : Option LVal :=
  match pv.val with
  | .addr sym o =>
    let size : Option Int :=
      if e.ty.ty matches .function .. then some 0 else (typeLayout s e.ty.ty).map (·.size)
    let inside := pv.ext.1 ≤ o && match pv.ext.2, size with
      | some h, some n => o + n ≤ h
      | some h, none => o ≤ h
      | none, _ => o == pv.ext.1
    let ub := pv.ub <|> (if inside then none
      else some "an lvalue outside its array or object, which C does not define (6.5.6p8)")
    some { sym, off := o, size, arr := pv.ext, agg := pv.ext, ub, ovf := pv.ovf, rt := pv.rt }
  | _ => none

/-- `ptrEval` of the address of the lvalue `l` (`&x`). -/
def LVal.addrP (l : LVal) : PVal :=
  { val := .addr l.sym l.off, ext := l.arr, agg := l.agg, ub := l.ub, ovf := l.ovf, rt := l.rt }

/-- `ptrEval` of the array or function `l` decayed to a pointer. -/
def LVal.decayP (l : LVal) : PVal :=
  { val := .addr l.sym l.off, ext := l.range, agg := l.range, ub := l.ub, ovf := l.ovf, rt := l.rt }

/-- `ptrEval` of the pointer conversion `e` of `x`, evaluated to `p`:
converted to a pointer to a character type or `void` from another, it may
reach every byte of its object (6.3.2.3p7). -/
def ptrConvStep (s : State) (bounds : Bool) (e x : AExpr) (p : PVal) : PVal :=
  let charOrVoid (t : CType) : Bool :=
    t == .void || (intKindOf? s t).any fun k => k == .char || k == .schar || k == .uchar
  let pointee (t : CType) : Option CType := match t with
    | .pointer q => some q.ty
    | _ => none
  if (pointee e.ty.ty).any charOrVoid && !(pointee x.ty.ty).any charOrVoid then
    match p.val with
    | .addr sym _ => let r : Extent := (0, if bounds then objEnd s sym else none); { p with ext := r, agg := r }
    | _ => p
  else p

/-- `ptrEval` of `p + i` (`p - i` with `sub`) scaled by `sz`, with `p`
evaluated to `pv` and `i` to `idx` (an integer constant, or in a static
initialiser what `evalArith` folds, `indexValue`): arithmetic must give an address in its array or just
past its end (6.5.6p8), and on a null or integer-valued pointer must add
nothing. -/
def ptrAddStep (s : State) (pv : PVal) (i : AExpr) (sz : Nat) (sub : Bool)
    (idx : Option (Int × Bool) := ((evalIntConst s i.toAstConst).run false).toOption) : Option PVal := do
  let m : Int := (2 ^ (8 * s.target.pointer.size) : Nat)
  let some (k, ovf) := idx | none
  let d : Int := if sub then -(k * sz) else k * sz
  let ovf' := pv.ovf || ovf
  match pv.val with
  | .addr sym o =>
    let ub := pv.ub <|> (if pv.ext.holds (o + d) then none else some outsideWhy)
    return { pv with val := .addr sym (o + d), ovf := ovf', ub }
  | .int v =>
    let ub := pv.ub <|> (if d == 0 then none
      else some "arithmetic on a null or integer-valued pointer, which points to no object (6.5.6p8)")
    return { pv with val := .int ((v + d) % m), ovf := ovf', ub }
  | .label .. => none

/-- How `addrSumWith` evaluates the parts of a sum: arithmetic constants
(`evalArith`); a pointer constant converted to an integer (`ptrEval`),
with the expression the sum keeps for it (its witness, `AddrSum.wits`);
the truth of the condition of a conditional (`truthP`), with the
expression kept for a pointer one (`AddrSum.conds`); and, where nothing
is kept, a pointer constant (`ptrVal`, of a difference) and a truth
(`truth`, of `!`, `&&` and `||`). `addrSum` keeps the expressions as they
are; the fold of a pointer constant (`foldPtrConds`), folded, from its
evaluation of each node (#406). With `gnu` (a static initialiser's,
`IntPtrMemo.gnu`), it also folds what GCC folds algebraically (#631): a
sum in an integer type of another width than a pointer's (`AddrSum.bits`),
and a conditional whose condition's truth is not known, but whose
evaluation C defines (`defined`, `Elab.anyValueWhy`: `none`), between
arms of the same value. The sum of an operand is `sub`'s, if given
(`addrSum`'s, which memoises it per node, `NodeMemo`), else `addrSumWith`
of it with the same `ops`. -/
structure AddrOps where
  arith : AExpr → AEval CVal
  ptr : AExpr → PEval (PVal × AExpr)
  cond : AExpr → PEval ((Bool × Bool) × AExpr)
  ptrVal : AExpr → PEval PVal
  truth : AExpr → PEval (Bool × Bool)
  gnu : Bool := false
  defined : AExpr → Option String := fun _ => some "not checked"
  sameExpr : AExpr → AExpr → Bool := fun _ _ => false
  sub : Option (AExpr → PEval AddrSum) := none

/-- `ptrEval` of an integer `a` (`addrSum`) converted to a pointer: an
address converted to an integer and back, as GCC folds it (`(int
*)((unsigned long)&x + 4)`). At an offset from the address converted
(`rt`), it is not an address constant (C11 6.6p9): kept in a pointer
object, as GCC keeps it, but not known to a fold, as GCC refuses it
there. A sum whose addresses cancel out, or that selects none
(`(long)&x - (long)&x`, `(long)&x * 0`, `(int *)(long)0 ? (long)&x : 0`),
is an integer, and converted to a pointer it is that integer-valued
pointer, its bits modulo 2^(pointer width), as GCC folds it wherever it
folds `(int *)5` (#629). -/
def intToPtrStep (s : State) (bounds : Bool) (a : AddrSum) : Option PVal :=
  let a := a.toPtrWidth (8 * s.target.pointer.size)
  if a.bits.isSome || !a.exts.isEmpty then none else
  match a.terms with
  | [] => some { val := .int (a.off % (2 ^ (8 * s.target.pointer.size) : Nat)), ub := a.ub, ovf := a.ovf }
  | [((sym, none), 1, _)] =>
    let o := a.signedOff s.target
    let r : Extent := (0, if bounds then objEnd s sym else none)
    let rt := (a.plain? s.target).isNone
    some { val := .addr sym o, ext := r, agg := r, ovf := a.ovf, rt,
           ub := a.ub <|> (if rt then some roundTripWhy else none) <|>
             (if r.holds o then none else some outsideWhy) }
  | [((f, some l), 1, _)] =>
    if a.off == 0 then some { val := .label f l, ub := a.ub, ovf := a.ovf } else none
  | _ => none

/-- The width of the integer type `ty` (not `_Bool`) in which `addrSumWith`
carries a sum of addresses: a pointer's, or with `gnu` any (#631). -/
def sumWidth (s : State) (gnu : Bool) (ty : CType) : Option Nat :=
  match intKindOf? s ty with
  | some k =>
    if k == .bool then none
    else
      let w := 8 * (s.target.intLayout k).size
      if w == 8 * s.target.pointer.size || gnu then some w else none
  | none => none

/-- Whether `ty` is a signed integer type. -/
def signedIntType (s : State) (ty : CType) : Bool :=
  match intKindOf? s ty with
  | some k => decide (s.target.intMin k < 0)
  | none => false

/-- The value of an integer constant expression computed from address
constants (`AddrSum`), its parts evaluated by `ops` (`addrSum`, and
`foldPtrConds`, #406), with the first free floating operation of the
constants it evaluates (`PEval`) that `ops` records (`addrSum`'s record
each; `foldPtrConds.addrSumV`, which discards the record, not those of
the pointer constants it folds). A part that involves no address is folded by
`evalArith`. An address is an address constant converted to an
integer of pointer width (`pointerToInt`), and it is carried through: a
conversion between integers of pointer width; `+` and `-`; `*` by a
constant; `/` by 1 (or -1, signed), and `%` by them, which is 0; `&` with
all ones or 0, `|` with 0 or all ones, `^` with 0, and `&`, `|` and `^`
of a value with itself; shifts by 0; unary `-` and `~`; and a conditional
whose condition is constant (`truthP`). The difference of two pointers
into the same object is the integer (`&a[2] - &a[0]`). With `ops.gnu`
(a static initialiser's, #631), a conversion to an integer type of another
width is carried too (`AddrSum.bits`, `AddrSum.exts`), and so is a
conditional whose condition's truth is not known between arms of the same
value (`AddrOps.defined`). Other operators and conversions to other types
are refused: their results are not an address plus an offset. Each result carries the `ub` and `ovf` of every
pointer and integer constant it is computed from (`AddrSum`); a
comparison of values C does not define is refused. -/
partial def addrSumWith (s : State) (ops : AddrOps) (e : AExpr) : PEval AddrSum := do
  -- (The sum of an operand, `AddrOps.sub`.)
  let sub (x : AExpr) : PEval AddrSum := match ops.sub with
    | some f => f x
    | none => addrSumWith s ops x
  match ((ops.arith e).run (← get)).run false with
  | .ok ((.int v, f), ovf) => set f; return { off := v, ovf }
  | _ =>
  let t := s.target
  let pw := 8 * t.pointer.size
  let widthOf := sumWidth s ops.gnu
  let w := (widthOf e.ty.ty).getD pw
  let m : Int := (2 ^ w : Nat)
  let kind := intKindOf? s e.ty.ty
  let signed := signedIntType s e.ty.ty
  -- `e` with the integer operands `xs` that its address terms cancelled
  -- out of replaced by their values (`(unsigned long)&x - (unsigned
  -- long)&x + 1 > 0`), folded by `evalArith`.
  let fold (n : ExprNode) (xs : List AddrSum) : PEval AddrSum := do
    match ((ops.arith (.mk n e.ty e.cat e.loc e.span)).run (← get)).run false with
    | .ok ((.int v, f), ovf) =>
      set f; pure ({ (({ off := v, ovf } : AddrSum).withFlags xs) with conds := xs.foldl (· ++ ·.conds) [] })
    | _ => failure
  -- The value of `e`: an integer wrapped to its type, or a sum of
  -- addresses in an integer type that carries one (`widthOf`).
  let res (a : AddrSum) : PEval AddrSum :=
    if a.isInt then
      match kind with
      | some k => pure { a with off := wrapTo t k a.off, bits := none, exts := [] }
      | none => failure
    else match widthOf e.ty.ty with
      | some w' => pure { a with bits := if w' == pw then none else some w' }
      | none => failure
  match e.node with
  | .conv .pointerToInt a _ _ _ =>
    let some w' := widthOf e.ty.ty | failure
    let (p, wit) ← ops.ptr a
    let fl : AddrSum := { off := 0, ub := p.ub, ovf := p.ovf }
    let a0 : AddrSum := match p.val with
      | .int v => { fl with off := v }
      | .addr sym o =>
        { fl with off := o % ((2 ^ pw : Nat) : Int), terms := [((sym, none), 1, [[.pointerToInt]])], wits := [((sym, none), wit, o)] }
      | .label f l => { fl with terms := [((f, some l), 1, [[.pointerToInt]])], wits := [((f, some l), wit, 0)] }
    if w' == pw then res a0
    -- (Narrower, its low bits; wider, sign-extended, as GCC converts a
    -- pointer, #631.)
    else if w' < pw then res { a0.narrow w' pw .pointerToInt with convs := [] }
    else if a0.isInt then
      res { a0 with off := if a0.off ≥ 2 ^ (pw - 1) then a0.off - (2 ^ pw : Nat) else a0.off }
    else res { off := 0, ub := a0.ub, ovf := a0.ovf, exts := [(true, a0, 1)] }
  | .conv k x fc fa rp =>
    let a ← sub x
    if a.isInt then fold (.conv k (a.lit x) fc fa rp) [a]
    -- An address is true, converted to `_Bool` by a cast (GCC refuses
    -- the implicit conversion, `_Bool b = (unsigned long)&x;`, as not
    -- computable at load time).
    else if k matches .toBool then
      if !fc then failure
      else if a.ub.isSome then return { off := 0, ub := a.ub, ovf := a.ovf }
      else return { off := if ← a.truth s then 1 else 0, ovf := a.ovf }
    else if !(k matches .intPromotion | .usualArith | .cast | .assign) then failure
    else match widthOf x.ty.ty, widthOf e.ty.ty with
      | some w₁, some w₂ =>
        -- (The same width: the same value, the conversion on the path of
        -- each address; narrower, its low bits; wider, an extension of a
        -- sum of pointer width, as an opaque part, #631.)
        if w₂ == w₁ then
          res { a with convs := k :: a.convs, exts := a.exts.map fun (sg, y, c) => (sg, { y with convs := k :: y.convs }, c) }
        else if w₂ < w₁ then res (a.narrow w₂ pw k)
        else
          res { off := 0, ub := a.ub, ovf := a.ovf,
                exts := [(signedIntType s x.ty.ty, { a with convs := k :: a.convs, bits := if w₁ == pw then none else some w₁ }, 1)] }
      | _, _ => failure
  | .ptrDiff l r sz =>
    let pl ← ops.ptrVal l
    let pr ← ops.ptrVal r
    match pl.val, pr.val with
    | .addr a o₁, .addr b o₂ =>
      if a == b && sz != 0 && (o₁ - o₂) % (sz : Int) == 0 then
        res { off := (o₁ - o₂) / (sz : Int), ub := pl.ub <|> pr.ub, ovf := pl.ovf || pr.ovf }
      else failure
    | _, _ => failure
  | .arith op k l r fa =>
    let a ← sub l
    let b ← sub r
    if a.isInt && b.isInt then return ← fold (.arith op k (a.lit l) (b.lit r) fa) [a, b]
    let c (x : AddrSum) (v : Int) := x.isConst w v
    let z : AddrSum := { off := 0 }
    -- In a static initialiser (#631), an operand whose value the result
    -- does not depend on must be defined for every value (`AddrOps.defined`:
    -- not `((int)(long)&x / -1) * 0`); and in a signed type of another
    -- width than a pointer's, the operation must not overflow (6.5p5) for
    -- any value of its operands (`AddrSum.bound`, the sum of `k` times
    -- each: `(char)&x + 1`, not `(int)&x + 1`), but for `x - x`.
    let sgn (v : Int) : Int := if 2 * (v % m) ≥ m then v % m - m else v % m
    let drop (xs : List AExpr) : PEval Unit :=
      if ops.gnu && xs.any (ops.defined · |>.isSome) then failure else pure ()
    let fits (xs : List (AddrSum × Int)) : PEval Unit :=
      if !signed || w == pw then pure ()
      else
        let n := xs.foldl (init := some 0) fun n (x, k) => do pure ((← n) + (← x.bound w pw) * k.natAbs)
        if n.any (· < 2 ^ (w - 1)) then pure () else failure
    let v ← match op with
      | .add => do fits [(a, 1), (b, 1)]; res (a.addScaled w b 1)
      | .sub => do
        if !a.same w b then fits [(a, 1), (b, 1)]
        res (a.addScaled w b (-1))
      | .mul =>
        if a.isInt then do
          if c a 0 then drop [r] else fits [(b, sgn a.off)]
          res (z.addScaled w b a.off)
        else if b.isInt then do
          if c b 0 then drop [l] else fits [(a, sgn b.off)]
          res (z.addScaled w a b.off)
        else failure
      | .div =>
        if c b 1 then res a
        else if signed && c b (-1) then do fits [(a, 1)]; res (z.addScaled w a (-1))
        else failure
      | .rem =>
        if c b 1 || (signed && c b (-1)) then do
          drop [l]; if !c b 1 then fits [(a, 1)]
          res z
        else failure
      | .bitAnd =>
        if c b (m - 1) then res a else if c a (m - 1) then res b
        else if c a 0 then do drop [r]; res z
        else if c b 0 then do drop [l]; res z
        else if a.same w b then res a else failure
      | .bitOr =>
        if c b 0 then res a else if c a 0 then res b
        else if c a (m - 1) then do drop [r]; res { off := m - 1 }
        else if c b (m - 1) then do drop [l]; res { off := m - 1 }
        else if a.same w b then res a else failure
      | .bitXor =>
        if c b 0 then res a else if c a 0 then res b
        else if a.same w b then do drop [l]; res z else failure
      | .shl | .shr => if b.isInt && b.off == 0 then res a else failure
    return { v.withFlags [a, b] with conds := a.conds ++ b.conds }
  | .unary op k x =>
    let a ← sub x
    if a.isInt then return ← fold (.unary op k (a.lit x)) [a]
    match op with
    | .neg =>
      -- (Not overflowing, as `.arith`.)
      if signed && w != pw && !((a.bound w pw).any (· < 2 ^ (w - 1))) then failure
      res ({ off := 0 : AddrSum }.addScaled w a (-1))
    | .bitNot => res ({ off := -1 : AddrSum }.addScaled w a (-1))
  | .cond c x y =>
    match (ops.cond c).run (← get) with
    | some (((v, o), k), f) =>
      set f
      let r ← sub (if v then x else y)
      -- (A pointer condition, for the address written back: `conds`.)
      let cs := if c.ty.ty.isPointer || c.ty.ty matches .nullptr then (c, k, v) :: r.conds else r.conds
      res { r with ovf := r.ovf || o, conds := cs }
    | none =>
      -- A condition whose truth is not known, but whose evaluation C
      -- defines (`AddrOps.defined`), between arms of the same value: that
      -- value, as GCC folds it (#631), the conditions of neither arm kept
      -- (neither is known to be evaluated). Each address must be that of
      -- the same pointer constant in both (`wits`), as GCC compares them:
      -- not `&a[1]` and `a` plus 4.
      -- Each arm is evaluated on its own, for its free floating operation:
      -- both free, or neither (as `evalArith`), then the first's. The
      -- addresses in extensions count (`allKeys`, `allWits`).
      if !ops.gnu then failure
      let some (r, fr) := (sub x).run none | failure
      let some (r', fr') := (sub y).run none | failure
      if fr.isSome != fr'.isSome then failure
      -- (An address in the second arm that is not in the first, of a
      -- witness the same as one of the first's, `AddrOps.sameExpr`: a
      -- string literal of the same elements, `sameString`, read as the
      -- first's, as GCC folds `g ? (long)"ab" : (long)"ab"`, #638.)
      let keys := r.allKeys
      let keys' := r'.allKeys
      let ren := r'.allWits.filterMap fun (k', p', o') =>
        if keys.contains k' then none
        else (r.allWits.find? fun (k, p, o) => o == o' && !keys'.contains k && ops.sameExpr p p').map
          fun (k, _, _) => (k', k)
      let r' := if ren.isEmpty then r' else r'.rekey fun k => ((ren.find? (·.1 == k)).map (·.2)).getD k
      let ws := r.allWits ++ r'.allWits
      let sameWits := r.allKeys.all fun key =>
        match r.allWits.find? (·.1 == key), r'.allWits.any (·.1 == key) with
        | some (_, p, o), true =>
          (ws.filter (·.1 == key)).all fun (_, p', o') => o == o' && ops.sameExpr p p'
        | _, _ => false
      if !r.same w r' || !sameWits || (ops.defined c).isSome then failure
      modify (· <|> fr)
      res { r.withFlags [r'] with conds := [] }
  | .logNot x =>
    let (v, o) ← ops.truth x
    return { off := if v then 0 else 1, ovf := o }
  | .logAnd l r =>
    let (v, o) ← ops.truth l
    if !v then return { off := 0, ovf := o }
    let (v', o') ← ops.truth r
    return { off := if v' then 1 else 0, ovf := o || o' }
  | .logOr l r =>
    let (v, o) ← ops.truth l
    if v then return { off := 1, ovf := o }
    let (v', o') ← ops.truth r
    return { off := if v' then 1 else 0, ovf := o || o' }
  | .cmp op k l r fa =>
    if l.ty.ty.isPointer || r.ty.ty.isPointer then failure
    let a ← sub l
    let b ← sub r
    if a.isInt && b.isInt then return ← fold (.cmp op k (a.lit l) (b.lit r) fa) [a, b]
    -- (Of the operands' type.)
    let w := (widthOf l.ty.ty).getD pw
    let ovf := a.ovf || b.ovf
    -- (Of values C defines: otherwise not known, for the consumer to
    -- refuse with the reason.)
    if let some u := a.ub <|> b.ub then return { off := 0, ub := some u, ovf }
    let bool (v : Bool) : PEval AddrSum := pure { off := if v then 1 else 0, ovf }
    let unsignedOps := match intKindOf? s l.ty.ty with
      | some k => decide (t.intMin k = 0)
      | none => false
    let d := a.addScaled w b (-1)
    let pc : AddrKey × Int → PVal
      | ((sym, none), o) => { val := .addr sym o }
      | ((f, some l), _) => { val := .label f l }
    match op, a.plain? t, b.plain? t with
    -- Two addresses compare as the pointer constants do (`ptrCompare`):
    -- in the same object as their offsets, of two objects as different
    -- where that is known.
    | _, some ka, some kb =>
      match ptrCompare s op (pc ka) (pc kb) with
      | .ok v => bool v
      | .error _ => failure
    | _, _, _ =>
      -- A difference that is an integer (`(unsigned long)&x + 1 !=
      -- (unsigned long)&x`).
      if d.isInt && (op matches .eq | .ne) then bool ((d.off != 0) == (op == .ne))
      -- An address against 0: true if not null; unsigned, it is greater.
      else if b.isConst w 0 then
        match op with
        | .eq => bool !(← a.truth s)
        | .ne => bool (← a.truth s)
        | .gt => if unsignedOps then bool (← a.truth s) else failure
        | .le => if unsignedOps then bool !(← a.truth s) else failure
        | .ge => if unsignedOps then bool true else failure
        | .lt => if unsignedOps then bool false else failure
      else if a.isConst w 0 then
        match op with
        | .eq => bool !(← b.truth s)
        | .ne => bool (← b.truth s)
        | .lt => if unsignedOps then bool (← b.truth s) else failure
        | .ge => if unsignedOps then bool !(← b.truth s) else failure
        | .le => if unsignedOps then bool true else failure
        | .gt => if unsignedOps then bool false else failure
      else failure
  | _ => failure

/-- The value of an integer `x` that `ptrEval` converts to a pointer
(`.conv .intToPointer x`), before the conversion: an integer constant
(`evalIntConst`, with whether it overflowed), or else its sum of
addresses (`addrSum`, run from no free floating operation recorded: the
result, and the first it evaluates), if it has one. -/
inductive IntPtrPart where
  | int (v : Int) (ovf : Bool)
  | sum (r : Option (AddrSum × Option SrcPos))

instance : Inhabited IntPtrPart := ⟨.sum none⟩

/-- A comparison of `a` and `b` that is `true` when they are equal: what
`withPtrEq` needs to skip it for two values at the same address. -/
abbrev SameR {α : Type} (a b : α) := {r : Bool // a = b → r = true}

instance {α : Type} (a b : α) : Inhabited (SameR a b) := ⟨⟨true, fun _ => rfl⟩⟩

theorem sameQualType_refl (t : QualType) : sameQualType t t = true := by
  rw [sameQualType_eq]; exact (QualType.beqS_iff t t).2 rfl

/-- Whether two function types are the same, their components by
`sameQualType` (by address first, then `TypeMemo.typeEqDag`): `FunType`'s
`==` walks the types as trees, exponentially larger than in memory for a
chain of `__typeof__` function pointers (#611). -/
def sameFunType : Ast.FunType → Ast.FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    v == v' && p == p' && sameQualType r r' && ps.length == ps'.length &&
      (ps.zip ps').all fun (x, y) => sameQualType x y

theorem sameFunType_refl (t : Ast.FunType) : sameFunType t t = true := by
  cases t with
  | mk r ps v p =>
    have h : ∀ l : List QualType, (l.zip l).all (fun (x, y) => sameQualType x y) = true := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [sameQualType_refl, ih]
    simp [sameFunType, sameQualType_refl, h]

/-- Whether two declarations of automatic objects are the same: every
field, the type by `sameQualType` (#653: the temporaries and literals of
statement expressions, compound literals and atomic operations). -/
def sameLocalDecl : (a b : TypedSource.LocalDecl) → SameR a b
  | .mk (.mk n so t al ea l ar nr) i b v, .mk (.mk n' so' t' al' ea' l' ar' nr') i' b' v' =>
    if h : n = n' ∧ so = so' ∧ sameQualType t t' = true ∧ al = al' ∧ ea = ea' ∧ l = l' ∧ ar = ar' ∧
        nr = nr' ∧ i = i' ∧ b = b' ∧ v = v' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by
      cases e; exact absurd ⟨rfl, rfl, sameQualType_refl t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h⟩

/-- `sameLocalDecl` of two optional declarations. -/
def sameOptDecl : (a b : Option TypedSource.LocalDecl) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameLocalDecl x y).1, fun e => by cases e; exact (sameLocalDecl x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- Whether two `libatomic` functions are the same (`TypedSource.LibFn`),
their types by `sameFunType`. -/
def sameLibFn : (a b : TypedSource.LibFn) → SameR a b
  | .mk f d c g, .mk f' d' c' g' =>
    if h : f = f' ∧ sameFunType d d' = true ∧ sameFunType c c' = true ∧ g = g' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl d, sameFunType_refl c, rfl⟩ h⟩

/-- `sameLibFn` of the optional function, size and literal of a
`__sync` compare-and-swap through `libatomic` (`AtomicLowering.syncCas`). -/
def sameSyncLib : (a b : Option (TypedSource.LibFn × Nat × TypedSource.LocalDecl)) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some (f, z, d), some (f', z', d') =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameLocalDecl d d').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameLocalDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- Whether two atomic read-modify-write operations are the same, their
types by `sameQualType`. -/
def sameRMWOp : (a b : Ast.AtomicRMWOp) → SameR a b
  | .arith o k t tc fc f, .arith o' k' t' tc' fc' f' =>
    if h : o = o' ∧ k = k' ∧ sameQualType t t' = true ∧ tc = tc' ∧ fc = fc' ∧ f = f' then
      ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, sameQualType_refl t, rfl, rfl, rfl⟩ h⟩
  | .nand k t tc fc, .nand k' t' tc' fc' =>
    if h : k = k' ∧ sameQualType t t' = true ∧ tc = tc' ∧ fc = fc' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQualType_refl t, rfl, rfl⟩ h⟩
  | .ptrAdd z b a, .ptrAdd z' b' a' =>
    if h : z = z' ∧ b = b' ∧ a = a' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .intPtrAdd z fc, .intPtrAdd z' fc' =>
    if h : z = z' ∧ fc = fc' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg Ast.AtomicRMWOp.ctorIdx e) h⟩

/-- Whether two lists of designators of `__builtin_offsetof` are the same. -/
def sameOffsetofDesigs : (a b : List TypedSource.OffsetofDesignator) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .member n p s, .member n' p' s' =>
        if h : n = n' ∧ p = p' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | .index v s, .index v' s' =>
        if h : v = v' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
      | .member .., .index .. => ⟨false, fun e => by cases e⟩
      | .index .., .member .. => ⟨false, fun e => by cases e⟩
    ⟨hd.1 && (sameOffsetofDesigs xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameOffsetofDesigs xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- Whether two lists of the types of a generic selection's associations
are the same (`none` for `default`), by `sameQualType`. -/
def sameAssocTypes : (a b : List (Option QualType)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | some t, some t' =>
        if h : sameQualType t t' = true then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd (sameQualType_refl t) h⟩
      | none, none => ⟨true, fun _ => rfl⟩
      | some _, none => ⟨false, fun e => by cases e⟩
      | none, some _ => ⟨false, fun e => by cases e⟩
    ⟨hd.1 && (sameAssocTypes xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameAssocTypes xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

mutual
/-- Whether the expression `a` is `b`, for a `b` of the constructors
`IntPtrMemo` keeps (`intPtrMemoS`): their fields, the types compared
with the shortcut where they are the same value in memory
(`sameQualType`), and then their operands. Exact for such a `b`, and
`true` when `a = b` (`SameR`). Since #653 every constructor is compared
exactly, statement expressions, compound literals, `va_arg`, atomic
operations and those of variably modified types included (an atomic
compound assignment by its lowering, which holds its operands as
written), but for a folded scalar in an initialiser as written
(`Init.scalar`, `sameInitC`),
so that `IntPtrMemo` keeps every expression without one. -/
partial def sameExprC : (a b : AExpr) → SameR a b
  | .mk n t c l s, .mk n' t' c' l' s' =>
    if h : s = s' ∧ l = l' ∧ c = c' ∧ sameQualType t t' = true then
      ⟨(sameNodeC n n').1, fun e => by cases e; exact (sameNodeC n n).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, sameQualType_refl t⟩ h⟩

/-- `sameExprC` of two lists of expressions. -/
partial def sameListC : (a b : List AExpr) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    ⟨(sameExprC x y).1 && (sameListC xs ys).1, fun e => by
      cases e; simp [(sameExprC x x).2 rfl, (sameListC xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two lists of named expressions (the bounds of a
variably modified type). -/
partial def sameBoundsC : (a b : List (String × AExpr)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | (n, x) :: xs, (n', y) :: ys =>
    if h : n = n' then
      ⟨(sameExprC x y).1 && (sameBoundsC xs ys).1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameBoundsC xs xs).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two optional expressions. -/
partial def sameOptC : (a b : Option AExpr) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameExprC x y).1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two memory order operands (`TypedSource.AtomicOrder`). -/
partial def sameOrderC : (a b : TypedSource.AtomicOrder) → SameR a b
  | .const o, .const o' => if h : o = o' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .runtime x, .runtime x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .const _, .runtime _ => ⟨false, fun e => by cases e⟩
  | .runtime _, .const _ => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of the operands of an atomic builtin evaluated before it
(`AtomicLowering.unseq`), each with its temporary. -/
partial def sameOpsC : (a b : List (AExpr × Option TypedSource.LocalDecl)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | (x, d) :: xs, (y, d') :: ys =>
    ⟨(sameExprC x y).1 && (sameOptDecl d d').1 && (sameOpsC xs ys).1, fun e => by
      cases e; simp [(sameExprC x x).2 rfl, (sameOptDecl d d).2 rfl, (sameOpsC xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two atomic operations as typing resolved them
(`TypedSource.AtomicLowering`): every constructor compared exactly, its
operands by `sameExprC` (#653). -/
partial def sameAtomicC : (a b : TypedSource.AtomicLowering) → SameR a b
  | .native x, .native x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .libCall f as, .libCall f' as' =>
    ⟨(sameLibFn f f').1 && (sameListC as.toList as'.toList).1, fun e => by
      cases e; simp [(sameLibFn f f).2 rfl, (sameListC as.toList as.toList).2 rfl]⟩
  | .load f p z o t, .load f' p' z' o' t' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC p p').1 && (sameOrderC o o').1 && (sameLocalDecl t t').1,
        fun e => by
          cases e; simp [(sameLibFn f f).2 rfl, (sameExprC p p).2 rfl, (sameOrderC o o).2 rfl,
            (sameLocalDecl t t).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .store f p v z o d b, .store f' p' v' z' o' d' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameLibFn f f').1 && (sameExprC p p').1 && (sameExprC v v').1 && (sameOrderC o o').1 &&
          (sameLocalDecl d d').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC p p).2 rfl, (sameExprC v v).2 rfl,
          (sameOrderC o o).2 rfl, (sameLocalDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .exchange f p v z o d t, .exchange f' p' v' z' o' d' t' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC p p').1 && (sameExprC v v').1 && (sameOrderC o o').1 &&
          (sameLocalDecl d d').1 && (sameLocalDecl t t').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC p p).2 rfl, (sameExprC v v).2 rfl,
          (sameOrderC o o).2 rfl, (sameLocalDecl d d).2 rfl, (sameLocalDecl t t).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .compareExchange f p x d z o o2 v, .compareExchange f' p' x' d' z' o' o2' v' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC p p').1 && (sameExprC x x').1 && (sameExprC d d').1 &&
          (sameOrderC o o').1 && (sameOrderC o2 o2').1 && (sameLocalDecl v v').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC p p).2 rfl, (sameExprC x x).2 rfl,
          (sameExprC d d).2 rfl, (sameOrderC o o).2 rfl, (sameOrderC o2 o2).2 rfl,
          (sameLocalDecl v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .rmwLoop l c op x v fo o z be ot pt vt od nw, .rmwLoop l' c' op' x' v' fo' o' z' be' ot' pt' vt' od' nw' =>
    if h : fo = fo' ∧ z = z' ∧ be = be' then
      ⟨(sameLibFn l l').1 && (sameLibFn c c').1 && (sameRMWOp op op').1 && (sameExprC x x').1 &&
          (sameExprC v v').1 && (sameOrderC o o').1 && (sameOptDecl ot ot').1 && (sameOptDecl pt pt').1 &&
          (sameOptDecl vt vt').1 && (sameLocalDecl od od').1 && (sameLocalDecl nw nw').1, fun e => by
        cases e; simp [(sameLibFn l l).2 rfl, (sameLibFn c c).2 rfl, (sameRMWOp op op).2 rfl,
          (sameExprC x x).2 rfl, (sameExprC v v).2 rfl, (sameOrderC o o).2 rfl, (sameOptDecl ot ot).2 rfl,
          (sameOptDecl pt pt).2 rfl, (sameOptDecl vt vt).2 rfl, (sameLocalDecl od od).2 rfl,
          (sameLocalDecl nw nw).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .syncCas x o n w d lib, .syncCas x' o' n' w' d' lib' =>
    if h : w = w' then
      ⟨(sameExprC x x').1 && (sameExprC o o').1 && (sameExprC n n').1 && (sameLocalDecl d d').1 &&
          (sameSyncLib lib lib').1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameExprC o o).2 rfl, (sameExprC n n).2 rfl,
          (sameLocalDecl d d).2 rfl, (sameSyncLib lib lib).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .syncValLoop l c p d z dt v q, .syncValLoop l' c' p' d' z' dt' v' q' =>
    if h : z = z' then
      ⟨(sameLibFn l l').1 && (sameLibFn c c').1 && (sameExprC p p').1 && (sameExprC d d').1 &&
          (sameOptDecl dt dt').1 && (sameLocalDecl v v').1 && (sameExprC q q').1, fun e => by
        cases e; simp [(sameLibFn l l).2 rfl, (sameLibFn c c).2 rfl, (sameExprC p p).2 rfl,
          (sameExprC d d).2 rfl, (sameOptDecl dt dt).2 rfl, (sameLocalDecl v v).2 rfl,
          (sameExprC q q).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .unseq ops i, .unseq ops' i' =>
    ⟨(sameOpsC ops.toList ops'.toList).1 && (sameAtomicC i i').1, fun e => by
      cases e; simp [(sameOpsC ops.toList ops.toList).2 rfl, (sameAtomicC i i).2 rfl]⟩
  | .withPre p i, .withPre p' i' =>
    ⟨(sameExprC p p').1 && (sameAtomicC i i').1, fun e => by
      cases e; simp [(sameExprC p p).2 rfl, (sameAtomicC i i).2 rfl]⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.AtomicLowering.ctorIdx e) h⟩

/-- `sameExprC` of what two builtin calls lower to
(`TypedSource.BuiltinLowering`): every constructor compared exactly. -/
partial def sameLoweringC : (a b : TypedSource.BuiltinLowering) → SameR a b
  | .arg c, .arg c' => if h : c = c' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .sequencedArg c t, .sequencedArg c' t' =>
    if h : c = c' then ⟨(sameOptDecl t t').1, fun e => by cases e; exact (sameOptDecl t t).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .intConst v, .intConst v' =>
    if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .floatConst v, .floatConst v' =>
    if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .libCall f d c, .libCall f' d' c' =>
    if h : f = f' ∧ sameFunType d d' = true ∧ sameFunType c c' = true then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl d, sameFunType_refl c⟩ h⟩
  | .atomic x, .atomic x' => ⟨(sameAtomicC x x').1, fun e => by cases e; exact (sameAtomicC x x).2 rfl⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.BuiltinLowering.ctorIdx e) h⟩

/-- `sameExprC` of two lists of initialisation steps. -/
partial def sameStepsC : (a b : List InitStep) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .store p v, .store p' v' =>
        if h : p = p' then ⟨(sameExprC v v').1, fun e => by cases e; exact (sameExprC v v).2 rfl⟩
        else ⟨false, fun e => by cases e; exact absurd rfl h⟩
      | .zero p, .zero p' => if h : p = p' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
      | .string p u c, .string p' u' c' =>
        if h : p = p' ∧ u = u' ∧ c = c' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | n, n' =>
        if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => absurd (congrArg InitStep.ctorIdx e) h⟩
    ⟨hd.1 && (sameStepsC xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameStepsC xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two initialisers as written (`TypedSource.Init`): exact
but for a folded scalar (`Init.scalar`, of an object with static storage,
whose AST value is not compared; `IntPtrMemo` keeps no expression with one
in it, `intPtrMemoInit`). -/
partial def sameInitC : (a b : TypedSource.Init) → SameR a b
  | .none, .none => ⟨true, fun _ => rfl⟩
  | .empty k l s, .empty k' l' s' =>
    if h : k = k' ∧ l = l' ∧ s = s' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .expr x k, .expr x' k' =>
    if h : k = k' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .rangeValue d x k, .rangeValue d' x' k' =>
    if h : k = k' then
      ⟨(sameLocalDecl d d').1 && (sameExprC x x').1, fun e => by
        cases e; simp [(sameLocalDecl d d).2 rfl, (sameExprC x x).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .string x u k, .string x' u' k' =>
    if h : u = u' ∧ k = k' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .list is l s, .list is' l' s' =>
    if h : l = l' ∧ s = s' then
      ⟨(sameItemsC is.toList is'.toList).1, fun e => by cases e; exact (sameItemsC is.toList is.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .compound t l s i, .compound t' l' s' i' =>
    if h : sameQualType t t' = true ∧ l = l' ∧ s = s' then
      ⟨(sameInitC i i').1, fun e => by cases e; exact (sameInitC i i).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQualType_refl t, rfl, rfl⟩ h⟩
  | .steps ss, .steps ss' =>
    ⟨(sameStepsC ss.toList ss'.toList).1, fun e => by cases e; exact (sameStepsC ss.toList ss.toList).2 rfl⟩
  -- (Of different constructors `false`; of two scalars `true`, not compared.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.Init.ctorIdx e) h⟩

/-- `sameExprC` of two lists of items of braced lists (`InitItem`). -/
partial def sameItemsC : (a b : List TypedSource.InitItem) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | .mk ds p i u s dl :: xs, .mk ds' p' i' u' s' dl' :: ys =>
    if h : p = p' ∧ u = u' ∧ s = s' ∧ dl = dl' then
      ⟨(sameDesigsC ds.toList ds'.toList).1 && (sameInitC i i').1 && (sameItemsC xs ys).1, fun e => by
        cases e; simp [(sameDesigsC ds.toList ds.toList).2 rfl, (sameInitC i i).2 rfl, (sameItemsC xs xs).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl⟩ h⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two lists of designators as written. -/
partial def sameDesigsC : (a b : List TypedSource.Designator) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .member n l s, .member n' l' s' =>
        if h : n = n' ∧ l = l' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | .index x v s, .index x' v' s' =>
        if h : v = v' ∧ s = s' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
      | .range a b v w s, .range a' b' v' w' s' =>
        if h : v = v' ∧ w = w' ∧ s = s' then
          ⟨(sameExprC a a').1 && (sameExprC b b').1, fun e => by
            cases e; simp [(sameExprC a a).2 rfl, (sameExprC b b).2 rfl]⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | n, n' =>
        if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => absurd (congrArg TypedSource.Designator.ctorIdx e) h⟩
    ⟨hd.1 && (sameDesigsC xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameDesigsC xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two statements (of a statement expression, #653): every
constructor compared exactly, their expressions by `sameExprC` and
initialisers by `sameInitC`. -/
partial def sameStmtC : (a b : TypedSource.Stmt) → SameR a b
  | .expr x, .expr x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .init n ss, .init n' ss' =>
    if h : n = n' then
      ⟨(sameStepsC ss.toList ss'.toList).1, fun e => by cases e; exact (sameStepsC ss.toList ss.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .initObject n t i, .initObject n' t' i' =>
    if h : n = n' ∧ sameQualType t t' = true then ⟨(sameInitC i i').1, fun e => by cases e; exact (sameInitC i i).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQualType_refl t⟩ h⟩
  | .block k b, .block k' b' =>
    if h : k = k' then ⟨(sameStmtsC b.toList b'.toList).1, fun e => by cases e; exact (sameStmtsC b.toList b.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .seq b, .seq b' => ⟨(sameStmtsC b.toList b'.toList).1, fun e => by cases e; exact (sameStmtsC b.toList b.toList).2 rfl⟩
  | .declare d, .declare d' => ⟨(sameLocalDecl d d').1, fun e => by cases e; exact (sameLocalDecl d d).2 rfl⟩
  | .ite c t o, .ite c' t' o' =>
    ⟨(sameExprC c c').1 && (sameStmtC t t').1 && (sameOptStmtC o o').1, fun e => by
      cases e; simp [(sameExprC c c).2 rfl, (sameStmtC t t).2 rfl, (sameOptStmtC o o).2 rfl]⟩
  | .while c b, .while c' b' =>
    ⟨(sameExprC c c').1 && (sameStmtC b b').1, fun e => by cases e; simp [(sameExprC c c).2 rfl, (sameStmtC b b).2 rfl]⟩
  | .doWhile b c, .doWhile b' c' =>
    ⟨(sameExprC c c').1 && (sameStmtC b b').1, fun e => by cases e; simp [(sameExprC c c).2 rfl, (sameStmtC b b).2 rfl]⟩
  | .for c st b i, .for c' st' b' i' =>
    if h : i = i' then
      ⟨(sameOptC c c').1 && (sameOptC st st').1 && (sameStmtC b b').1, fun e => by
        cases e; simp [(sameOptC c c).2 rfl, (sameOptC st st).2 rfl, (sameStmtC b b).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .switch x b, .switch x' b' =>
    ⟨(sameExprC x x').1 && (sameStmtC b b').1, fun e => by cases e; simp [(sameExprC x x).2 rfl, (sameStmtC b b).2 rfl]⟩
  | .case lo hi b, .case lo' hi' b' =>
    if h : lo = lo' ∧ hi = hi' then ⟨(sameStmtC b b').1, fun e => by cases e; exact (sameStmtC b b).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .default b, .default b' => ⟨(sameStmtC b b').1, fun e => by cases e; exact (sameStmtC b b).2 rfl⟩
  | .label n b, .label n' b' =>
    if h : n = n' then ⟨(sameStmtC b b').1, fun e => by cases e; exact (sameStmtC b b).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .goto n, .goto n' => if h : n = n' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .computedGoto x, .computedGoto x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .ret x, .ret x' => ⟨(sameOptC x x').1, fun e => by cases e; exact (sameOptC x x).2 rfl⟩
  | .vlaBound n z d, .vlaBound n' z' d' =>
    if h : n = n' then
      ⟨(sameExprC z z').1 && (sameOptDecl d d').1, fun e => by
        cases e; simp [(sameExprC z z).2 rfl, (sameOptDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .typeofOperand x v, .typeofOperand x' v' =>
    ⟨(sameExprC x x').1 && (sameExprC v v').1, fun e => by cases e; simp [(sameExprC x x).2 rfl, (sameExprC v v).2 rfl]⟩
  | .vlaAlloc n z a, .vlaAlloc n' z' a' =>
    if h : n = n' ∧ a = a' then ⟨(sameExprC z z').1, fun e => by cases e; exact (sameExprC z z).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .vlaObject n t z a l, .vlaObject n' t' z' a' l' =>
    if h : n = n' ∧ sameQualType t t' = true ∧ z = z' ∧ a = a' ∧ l = l' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQualType_refl t, rfl, rfl, rfl⟩ h⟩
  | .vmStatic n t, .vmStatic n' t' | .typedef n t, .typedef n' t' =>
    if h : n = n' ∧ sameQualType t t' = true then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQualType_refl t⟩ h⟩
  | .asm i os is, .asm i' os' is' =>
    if h : i = i' then
      ⟨(sameListC os.toList os'.toList).1 && (sameListC is.toList is'.toList).1, fun e => by
        cases e; simp [(sameListC os.toList os.toList).2 rfl, (sameListC is.toList is.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .pragma p, .pragma p' => if h : p = p' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  -- (Of different constructors, `false`; of the same without fields,
  -- `break`, `continue` and `null`, `true`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.Stmt.ctorIdx e) h⟩

/-- `sameStmtC` of two lists of statements. -/
partial def sameStmtsC : (a b : List TypedSource.Stmt) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    ⟨(sameStmtC x y).1 && (sameStmtsC xs ys).1, fun e => by
      cases e; simp [(sameStmtC x x).2 rfl, (sameStmtsC xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameStmtC` of two optional statements. -/
partial def sameOptStmtC : (a b : Option TypedSource.Stmt) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameStmtC x y).1, fun e => by cases e; exact (sameStmtC x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two nodes: every constructor compared exactly (#653),
an atomic compound assignment by its lowering, which holds its operands
as written, two of different constructors not the same. -/
partial def sameNodeC : (n n' : ExprNode) → SameR n n'
  | .paren x i, .paren x' i' =>
    if h : i = i' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .conv k x f a r, .conv k' x' f' a' r' =>
    if h : k = k' ∧ f = f' ∧ a = a' ∧ r = r' then
      ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl⟩ h⟩
  | .unary o k x, .unary o' k' x' =>
    if h : o = o' ∧ k = k' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .logNot x, .logNot x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .extension x, .extension x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .plus x, .plus x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .staticCompoundLit x, .staticCompoundLit x' =>
    ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .realImag m x, .realImag m' x' =>
    if h : m = m' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .addrOf x, .addrOf x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .deref x b, .deref x' b' =>
    if h : b = b' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .member x c i, .member x' c' i' =>
    if h : c = c' ∧ i = i' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .complexPart m x, .complexPart m' x' =>
    if h : m = m' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .arith o k l r f, .arith o' k' l' r' f' =>
    if h : o = o' ∧ k = k' ∧ f = f' then
      ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .cmp o k l r f, .cmp o' k' l' r' f' =>
    if h : o = o' ∧ k = k' ∧ f = f' then
      ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .ptrAdd p i z b, .ptrAdd p' i' z' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameExprC p p').1 && (sameExprC i i').1, fun e => by
        cases e; simp [(sameExprC p p).2 rfl, (sameExprC i i).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .ptrDiff l r z, .ptrDiff l' r' z' =>
    if h : z = z' then
      ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .logAnd l r, .logAnd l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .logOr l r, .logOr l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .sizeofExpr l r, .sizeofExpr l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .alignofExpr l r, .alignofExpr l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .folded l r, .folded l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .cond c x y, .cond c' x' y' =>
    ⟨(sameExprC c c').1 && (sameExprC x x').1 && (sameExprC y y').1, fun e => by
      cases e; simp [(sameExprC c c).2 rfl, (sameExprC x x).2 rfl, (sameExprC y y).2 rfl]⟩
  | .builtin b as n f, .builtin b' as' n' f' =>
    if h : b = b' ∧ n = n' ∧ f = f' then
      ⟨(sameListC as.toList as'.toList).1, fun e => by
        cases e; exact (sameListC as.toList as.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  -- (Calls, assignments and bit-fields, which the evaluators do not take
  -- apart, compared exactly too, so that `IntPtrMemo` keeps an expression
  -- with one in it, in an unselected arm say, #650.)
  | .call f as t g, .call f' as' t' g' =>
    if h : g = g' ∧ sameFunType t t' = true then
      ⟨(sameExprC f f').1 && (sameListC as.toList as'.toList).1, fun e => by
        cases e; simp [(sameExprC f f).2 rfl, (sameListC as.toList as.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl t⟩ h⟩
  | .bitField x c i, .bitField x' c' i' =>
    if h : c = c' ∧ i = i' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .assign l r, .assign l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .comma l r, .comma l' r' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
  | .compoundAssign o k l r t tc fc f, .compoundAssign o' k' l' r' t' tc' fc' f' =>
    if h : o = o' ∧ k = k' ∧ sameQualType t t' = true ∧ tc = tc' ∧ fc = fc' ∧ f = f' then
      ⟨(sameExprC l l').1 && (sameExprC r r').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, sameQualType_refl t, rfl, rfl, rfl⟩ h⟩
  | .ptrCompoundAssign p i z b, .ptrCompoundAssign p' i' z' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameExprC p p').1 && (sameExprC i i').1, fun e => by
        cases e; simp [(sameExprC p p).2 rfl, (sameExprC i i).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .intPtrAddAssign l p z k, .intPtrAddAssign l' p' z' k' =>
    if h : z = z' ∧ k = k' then
      ⟨(sameExprC l l').1 && (sameExprC p p').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC p p).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .incDec p i l k t f, .incDec p' i' l' k' t' f' =>
    if h : p = p' ∧ i = i' ∧ k = k' ∧ sameQualType t t' = true ∧ f = f' then
      ⟨(sameExprC l l').1, fun e => by cases e; exact (sameExprC l l).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, sameQualType_refl t, rfl⟩ h⟩
  | .ptrIncDec p i l z, .ptrIncDec p' i' l' z' =>
    if h : p = p' ∧ i = i' ∧ z = z' then
      ⟨(sameExprC l l').1, fun e => by cases e; exact (sameExprC l l).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  -- (Statement expressions, compound literals, `va_arg`, atomic
  -- operations, builtin calls as written and the operations of variably
  -- modified types, compared exactly too, #653.)
  | .vaArg x, .vaArg x' => ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
  | .unevaluatedBounds bs x, .unevaluatedBounds bs' x' =>
    ⟨(sameBoundsC bs.toList bs'.toList).1 && (sameExprC x x').1, fun e => by
      cases e; simp [(sameBoundsC bs.toList bs.toList).2 rfl, (sameExprC x x).2 rfl]⟩
  | .typesCompatible a b ab bb v, .typesCompatible a' b' ab' bb' v' =>
    if h : sameQualType a a' = true ∧ sameQualType b b' = true then
      ⟨(sameBoundsC ab.toList ab'.toList).1 && (sameBoundsC bb.toList bb'.toList).1 && (sameExprC v v').1,
        fun e => by
          cases e; simp [(sameBoundsC ab.toList ab.toList).2 rfl, (sameBoundsC bb.toList bb.toList).2 rfl,
            (sameExprC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQualType_refl a, sameQualType_refl b⟩ h⟩
  | .offsetof t ds is v, .offsetof t' ds' is' v' =>
    if h : sameQualType t t' = true then
      ⟨(sameOffsetofDesigs ds.toList ds'.toList).1 && (sameListC is.toList is'.toList).1 && (sameExprC v v').1,
        fun e => by
          cases e; simp [(sameOffsetofDesigs ds.toList ds.toList).2 rfl, (sameListC is.toList is.toList).2 rfl,
            (sameExprC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd (sameQualType_refl t) h⟩
  | .generic c x ts os i, .generic c' x' ts' os' i' =>
    if h : i = i' then
      ⟨(sameExprC c c').1 && (sameExprC x x').1 && (sameAssocTypes ts.toList ts'.toList).1 &&
          (sameListC os.toList os'.toList).1, fun e => by
        cases e; simp [(sameExprC c c).2 rfl, (sameExprC x x).2 rfl, (sameAssocTypes ts.toList ts.toList).2 rfl,
          (sameListC os.toList os.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .calleeWrappers ws x, .calleeWrappers ws' x' =>
    if h : ws = ws' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vaListCopy x d, .vaListCopy x' d' =>
    ⟨(sameExprC x x').1 && (sameLocalDecl d d').1, fun e => by
      cases e; simp [(sameExprC x x).2 rfl, (sameLocalDecl d d).2 rfl]⟩
  | .foldedArgs as x, .foldedArgs as' x' =>
    ⟨(sameListC as.toList as'.toList).1 && (sameExprC x x').1, fun e => by
      cases e; simp [(sameListC as.toList as.toList).2 rfl, (sameExprC x x).2 rfl]⟩
  | .builtinCall n as us l, .builtinCall n' as' us' l' =>
    if h : n = n' then
      ⟨(sameListC as.toList as'.toList).1 && (sameListC us.toList us'.toList).1 && (sameLoweringC l l').1,
        fun e => by
          cases e; simp [(sameListC as.toList as.toList).2 rfl, (sameListC us.toList us.toList).2 rfl,
            (sameLoweringC l l).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .atomicLoad x o b, .atomicLoad x' o' b' =>
    if h : o = o' ∧ b = b' then ⟨(sameExprC x x').1, fun e => by cases e; exact (sameExprC x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicStore x v o b, .atomicStore x' v' o' b' =>
    if h : o = o' ∧ b = b' then
      ⟨(sameExprC x x').1 && (sameExprC v v').1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameExprC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicExchange x v o b, .atomicExchange x' v' o' b' =>
    if h : o = o' ∧ b = b' then
      ⟨(sameExprC x x').1 && (sameExprC v v').1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameExprC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicRMW op x v f o, .atomicRMW op' x' v' f' o' =>
    if h : f = f' ∧ o = o' then
      ⟨(sameRMWOp op op').1 && (sameExprC x x').1 && (sameExprC v v').1, fun e => by
        cases e; simp [(sameRMWOp op op).2 rfl, (sameExprC x x).2 rfl, (sameExprC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicCompareExchange x p d w o o2 b wb, .atomicCompareExchange x' p' d' w' o' o2' b' wb' =>
    if h : w = w' ∧ o = o' ∧ o2 = o2' ∧ b = b' ∧ wb = wb' then
      ⟨(sameExprC x x').1 && (sameExprC p p').1 && (sameExprC d d').1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameExprC p p).2 rfl, (sameExprC d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ h⟩
  | .atomicFence o, .atomicFence o' | .atomicSignalFence o, .atomicSignalFence o' =>
    if h : o = o' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  -- (The operation and its lowering, which holds the operands as written,
  -- shared (`Elab.Body.assignment`), and is all the evaluators read
  -- (`Expr.node`): comparing those operands too would compare each twice,
  -- at each nested assignment, as walking them would, #653's review.)
  | .atomicCompound op _ _ a, .atomicCompound op' _ _ a' =>
    if h : op = op' then
      ⟨(sameAtomicC a a').1, fun e => by cases e; exact (sameAtomicC a a).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .atomicOp a, .atomicOp a' => ⟨(sameAtomicC a a').1, fun e => by cases e; exact (sameAtomicC a a).2 rfl⟩
  | .vmPtrAdd p i z b, .vmPtrAdd p' i' z' b' =>
    if h : b = b' then
      ⟨(sameExprC p p').1 && (sameExprC i i').1 && (sameExprC z z').1, fun e => by
        cases e; simp [(sameExprC p p).2 rfl, (sameExprC i i).2 rfl, (sameExprC z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmPtrCompoundAssign p i z b, .vmPtrCompoundAssign p' i' z' b' =>
    if h : b = b' then
      ⟨(sameExprC p p').1 && (sameExprC i i').1 && (sameExprC z z').1, fun e => by
        cases e; simp [(sameExprC p p).2 rfl, (sameExprC i i).2 rfl, (sameExprC z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmPtrDiff l r z, .vmPtrDiff l' r' z' =>
    ⟨(sameExprC l l').1 && (sameExprC r r').1 && (sameExprC z z').1, fun e => by
      cases e; simp [(sameExprC l l).2 rfl, (sameExprC r r).2 rfl, (sameExprC z z).2 rfl]⟩
  | .vmPtrIncDec p i l z, .vmPtrIncDec p' i' l' z' =>
    if h : p = p' ∧ i = i' then
      ⟨(sameExprC l l').1 && (sameExprC z z').1, fun e => by
        cases e; simp [(sameExprC l l).2 rfl, (sameExprC z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .vlaSizeof t z, .vlaSizeof t' z' =>
    if h : sameQualType t t' = true then ⟨(sameExprC z z').1, fun e => by cases e; exact (sameExprC z z).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd (sameQualType_refl t) h⟩
  | .vlaSizeofExpr x z v, .vlaSizeofExpr x' z' v' =>
    if h : v = v' then
      ⟨(sameExprC x x').1 && (sameExprC z z').1, fun e => by
        cases e; simp [(sameExprC x x).2 rfl, (sameExprC z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vlaBoundExpr b z x, .vlaBoundExpr b' z' x' =>
    if h : b = b' then
      ⟨(sameExprC z z').1 && (sameExprC x x').1, fun e => by
        cases e; simp [(sameExprC z z).2 rfl, (sameExprC x x).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmTypeName bs x, .vmTypeName bs' x' =>
    ⟨(sameStmtsC bs.toList bs'.toList).1 && (sameExprC x x').1, fun e => by
      cases e; simp [(sameStmtsC bs.toList bs.toList).2 rfl, (sameExprC x x).2 rfl]⟩
  | .stmtExpr k b v, .stmtExpr k' b' v' =>
    if h : k = k' then
      ⟨(sameStmtsC b.toList b'.toList).1 && (sameOptC v v').1, fun e => by
        cases e; simp [(sameStmtsC b.toList b.toList).2 rfl, (sameOptC v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .stmtExprValue x d b, .stmtExprValue x' d' b' =>
    ⟨(sameExprC x x').1 && (sameLocalDecl d d').1 && (sameStmtsC b.toList b'.toList).1, fun e => by
      cases e; simp [(sameExprC x x).2 rfl, (sameLocalDecl d d).2 rfl, (sameStmtsC b.toList b.toList).2 rfl]⟩
  | .compoundLit n i d, .compoundLit n' i' d' =>
    if h : n = n' then
      ⟨(sameInitC i i').1 && (sameOptDecl d d').1, fun e => by
        cases e; simp [(sameInitC i i).2 rfl, (sameOptDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .intConst v, .intConst v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .enumConst m v, .enumConst m' v' =>
    if h : m = m' ∧ v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .floatConst v, .floatConst v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .complexConst a b, .complexConst a' b' =>
    if h : a = a' ∧ b = b' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .stringLit v, .stringLit v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .var v, .var v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .labelAddr f l, .labelAddr f' l' =>
    if h : f = f' ∧ l = l' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .sizeofType t v b, .sizeofType t' v' b' =>
    if h : sameQualType t t' = true ∧ v = v' ∧ b = b' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQualType_refl t, rfl, rfl⟩ h⟩
  | .alignofType t v b, .alignofType t' v' b' =>
    if h : sameQualType t t' = true ∧ v = v' ∧ b = b' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQualType_refl t, rfl, rfl⟩ h⟩
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg ExprNode.ctorIdx e) h⟩
end

mutual
/-- Whether the expression `a` is `b`, for any `b`: as `sameExprC`, but
every node with only expressions, types and scalars as fields compared
exactly, its types by `sameQualType` and `sameFunType` (by address first,
#611: the derived `==` compares types as trees, exponentially larger than in
memory for a chain of `__typeof__` function pointers, the type of a call in
an unselected arm, say), the others by the derived `==` (and nothing shown
of it when `a = b`, so no shortcut by address). -/
partial def sameExprX (a b : AExpr) : Bool :=
  match a, b with
  | .mk n t c l s, .mk n' t' c' l' s' =>
    s == s' && l == l' && c == c' && sameQualType t t' && sameNodeX n n'

/-- `sameExprX` of two arrays of expressions. -/
partial def sameArrX (as bs : Array AExpr) : Bool :=
  as.size == bs.size && (as.zip bs).all fun (x, y) => sameExprX x y

/-- `sameExprX` of two arrays of named expressions (the bounds of a
variably modified type). -/
partial def sameBoundsX (as bs : Array (String × AExpr)) : Bool :=
  as.size == bs.size && (as.zip bs).all fun ((n, x), (m, y)) => n == m && sameExprX x y

/-- `sameExprX` of two nodes. -/
partial def sameNodeX (n n' : ExprNode) : Bool :=
  match n, n' with
  | .paren x i, .paren x' i' => i == i' && sameExprX x x'
  | .sizeofExpr x v, .sizeofExpr x' v' | .alignofExpr x v, .alignofExpr x' v'
  | .folded x v, .folded x' v' | .assign x v, .assign x' v' | .comma x v, .comma x' v' =>
    sameExprX x x' && sameExprX v v'
  | .offsetof t ds is v, .offsetof t' ds' is' v' =>
    sameQualType t t' && ds == ds' && sameArrX is is' && sameExprX v v'
  | .typesCompatible a b ab bb v, .typesCompatible a' b' ab' bb' v' =>
    sameQualType a a' && sameQualType b b' && sameBoundsX ab ab' && sameBoundsX bb bb' && sameExprX v v'
  | .unevaluatedBounds bs x, .unevaluatedBounds bs' x' => sameBoundsX bs bs' && sameExprX x x'
  | .foldedArgs as x, .foldedArgs as' x' => sameArrX as as' && sameExprX x x'
  | .extension x, .extension x' | .plus x, .plus x' | .staticCompoundLit x, .staticCompoundLit x'
  | .logNot x, .logNot x' | .addrOf x, .addrOf x' | .vaArg x, .vaArg x' => sameExprX x x'
  | .calleeWrappers ws x, .calleeWrappers ws' x' => ws == ws' && sameExprX x x'
  | .realImag i x, .realImag i' x' | .complexPart i x, .complexPart i' x' => i == i' && sameExprX x x'
  | .generic c x ts os i, .generic c' x' ts' os' i' =>
    i == i' && sameExprX c c' && sameExprX x x' && ts.size == ts'.size &&
      (ts.zip ts').all (fun
        | (some t, some t') => sameQualType t t'
        | (none, none) => true
        | _ => false) && sameArrX os os'
  | .vlaSizeofExpr x z e, .vlaSizeofExpr x' z' e' => e == e' && sameExprX x x' && sameExprX z z'
  | .vlaSizeof t z, .vlaSizeof t' z' => sameQualType t t' && sameExprX z z'
  | .vlaBoundExpr b z r, .vlaBoundExpr b' z' r' => b == b' && sameExprX z z' && sameExprX r r'
  | .sizeofType t v e, .sizeofType t' v' e' | .alignofType t v e, .alignofType t' v' e' =>
    v == v' && e == e' && sameQualType t t'
  | .conv k x f a r, .conv k' x' f' a' r' => k == k' && f == f' && a == a' && r == r' && sameExprX x x'
  | .unary o k x, .unary o' k' x' => o == o' && k == k' && sameExprX x x'
  | .deref x b, .deref x' b' => b == b' && sameExprX x x'
  | .member x c i, .member x' c' i' | .bitField x c i, .bitField x' c' i' =>
    c == c' && i == i' && sameExprX x x'
  | .arith o k l r f, .arith o' k' l' r' f' => o == o' && k == k' && f == f' && sameExprX l l' && sameExprX r r'
  | .cmp o k l r f, .cmp o' k' l' r' f' => o == o' && k == k' && f == f' && sameExprX l l' && sameExprX r r'
  | .ptrAdd p i z b, .ptrAdd p' i' z' b' | .ptrCompoundAssign p i z b, .ptrCompoundAssign p' i' z' b' =>
    z == z' && b == b' && sameExprX p p' && sameExprX i i'
  | .ptrDiff l r z, .ptrDiff l' r' z' => z == z' && sameExprX l l' && sameExprX r r'
  | .vmPtrAdd p i z b, .vmPtrAdd p' i' z' b' | .vmPtrCompoundAssign p i z b, .vmPtrCompoundAssign p' i' z' b' =>
    b == b' && sameExprX p p' && sameExprX i i' && sameExprX z z'
  | .vmPtrDiff l r z, .vmPtrDiff l' r' z' => sameExprX l l' && sameExprX r r' && sameExprX z z'
  | .logAnd l r, .logAnd l' r' | .logOr l r, .logOr l' r' => sameExprX l l' && sameExprX r r'
  | .cond c x y, .cond c' x' y' => sameExprX c c' && sameExprX x x' && sameExprX y y'
  | .compoundAssign o k l r t tc fc f, .compoundAssign o' k' l' r' t' tc' fc' f' =>
    o == o' && k == k' && tc == tc' && fc == fc' && f == f' && sameExprX l l' && sameExprX r r' &&
      sameQualType t t'
  | .intPtrAddAssign l p z k, .intPtrAddAssign l' p' z' k' =>
    z == z' && k == k' && sameExprX l l' && sameExprX p p'
  | .incDec p i l k t f, .incDec p' i' l' k' t' f' =>
    p == p' && i == i' && k == k' && f == f' && sameExprX l l' && sameQualType t t'
  | .ptrIncDec p i l z, .ptrIncDec p' i' l' z' => p == p' && i == i' && z == z' && sameExprX l l'
  | .vmPtrIncDec p i l z, .vmPtrIncDec p' i' l' z' => p == p' && i == i' && sameExprX l l' && sameExprX z z'
  | .call f as t g, .call f' as' t' g' => g == g' && sameExprX f f' && sameArrX as as' && sameFunType t t'
  | .builtin b as m f, .builtin b' as' m' f' => b == b' && m == m' && f == f' && sameArrX as as'
  | .atomicLoad x o b, .atomicLoad x' o' b' => o == o' && b == b' && sameExprX x x'
  | .atomicStore x v o b, .atomicStore x' v' o' b' | .atomicExchange x v o b, .atomicExchange x' v' o' b' =>
    o == o' && b == b' && sameExprX x x' && sameExprX v v'
  | .atomicRMW op x v f o, .atomicRMW op' x' v' f' o' =>
    op == op' && f == f' && o == o' && sameExprX x x' && sameExprX v v'
  | .atomicCompareExchange x e d w s f b wb, .atomicCompareExchange x' e' d' w' s' f' b' wb' =>
    w == w' && s == s' && f == f' && b == b' && wb == wb' && sameExprX x x' && sameExprX e e' &&
      sameExprX d d'
  | n, n' => n == n'
end

/-- The number of nodes of `x` (through the operands `hasPtrCond` walks),
or `k + 1` if it has more than `k`: in time at most `k`. -/
partial def sizeUpTo (x : AExpr) (k : Nat) : Nat :=
  -- (`n` nodes counted, then those of `y`; no list made, #650.)
  let step (n : Nat) (y : AExpr) : Nat := if n > k then n else n + sizeUpTo y (k - n)
  if k == 0 then 1 else
  match x.node with
  | .cond c a b => step (step (step 1 c) a) b
  | .paren y _ | .conv _ y _ _ _ | .unary _ _ y | .logNot y | .deref y _ | .addrOf y | .member y _ _
  | .bitField y _ _ | .complexPart _ y => step 1 y
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b =>
    step (step 1 a) b
  | .builtin _ args _ _ => args.foldl step 1
  | _ => 1

mutual
/-- The number of nodes of the part of `x` that the evaluators evaluate
together (through the operands `sizeUpTo` counts, but not into an integer
converted to a pointer, which is a part of its own that `IntPtrMemo.map`
evaluates once, `intPtrPart`), or more than `b` if it has more than `b`,
a part in it has more than `k`, or it has an operation a fold of GCC's
identities may take apart (an arithmetic, comparison, unary or logical
operator): in time at most linear in `x`'s nodes. `staticScalar` keeps
the evaluations of each node of an initialiser (`IntPtrMemo.memoNodes`)
only then (#650). A conditional 24 deep in the conditions of
conditionals, each the one before converted to a pointer (`((int *)E ?
(long)&g : 0)`), has parts of a few nodes, evaluated once each, and no
fold, so that keeping the evaluations of each of its nodes only cost time
(17% more to elaborate the int-pointer-conditions shape). A fold's checks
(`ptrCondIn`, `floatingIn`, `effectsIn`, `anyVal`) walk the operand they
drop through the conversions to pointers, again at each fold, so that
one with small parts needs them too (1.3 s against 0.46 s for 128
initialisers of 50 conversions with 4 levels of `& 0` between each,
#650's review). -/
partial def partUpTo (x : @& AExpr) (b k : Nat) : Nat :=
  if b == 0 then 1 else
  -- (Through the nodes `Expr.node` looks through, one at a time, to the
  -- same node, without a call of `Expr.node` at each node, #653.)
  match x.ownNode with
  | .paren y _ | .extension y | .plus y | .realImag _ y | .staticCompoundLit y | .folded _ y
  | .alignofExpr _ y | .unevaluatedBounds _ y | .foldedArgs _ y | .calleeWrappers _ y | .sizeofExpr _ y
  | .offsetof _ _ _ y | .typesCompatible _ _ _ _ y | .generic _ y _ _ _ => partUpTo y b k
  | .enumConst .. | .builtinCall .. | .atomicCompound .. | .stmtExpr .. => partNode x.node b k
  | n => partNode n b k

/-- `partUpTo` of an expression whose node, as `Expr.node` sees it, is
`n`. -/
partial def partNode (n : @& ExprNode) (b k : Nat) : Nat :=
  match n with
  | .conv .intToPointer y _ _ _ => if partUpTo y k k > k then b + 1 else 1
  | .arith .. | .cmp .. | .unary .. | .logNot _ | .logAnd .. | .logOr .. => b + 1
  | .cond c a d => partStep (partStep (partStep 1 c b k) a b k) d b k
  | .paren y _ | .conv _ y _ _ _ | .deref y _ | .addrOf y | .member y _ _
  | .bitField y _ _ | .complexPart _ y => partStep 1 y b k
  | .ptrAdd a d _ _ | .ptrDiff a d _ => partStep (partStep 1 a b k) d b k
  | .builtin _ args _ _ => args.foldl (partStep · · b k) 1
  | _ => 1

/-- `n` nodes counted, then those of `y` (`partUpTo`), as `sizeStep`. -/
partial def partStep (n : Nat) (y : @& AExpr) (b k : Nat) : Nat :=
  if n > b then n else n + partUpTo y (b - n) k
end

/-- A value for each of the evaluators' settings that change what they
fold in a static initialiser (`IntPtrMemo.same`, `IntPtrMemo.trusted`). -/
structure ByFlags (α : Type) where
  plain : α
  same : α
  trusted : α
  both : α

/-- The value of `v` for the settings `same` and `trusted`. -/
def ByFlags.pick {α : Type} (v : ByFlags α) (same trusted : Bool) : α :=
  match same, trusted with
  | false, false => v.plain
  | true, false => v.same
  | false, true => v.trusted
  | true, true => v.both

/-- The evaluations of one node of a static initialiser (#648), for each
setting (`ByFlags`), each computed when first read (a `Thunk`): `evalArith`
run from no free floating operation recorded and no overflow, `addrSum`
run from none, and `anyVal`. The evaluators record the first free floating
operation and whether an integer overflowed (`AEval`) only by adding to
what is recorded, whatever it was, so that an evaluation run from none
gives the evaluation from any record (`replayArith`, `replaySum`). -/
structure NodeMemo where
  arith : Thunk (ByFlags (Thunk (Except ConstError ((CVal × Option SrcPos) × Bool))))
  sum : Thunk (ByFlags (Thunk (Option (AddrSum × Option SrcPos))))
  any : Thunk (ByFlags (Thunk (Except String (Option CVal))))
  /-- `hasPtrCond`, `hasFloating` and `hasSideEffects` (as GCC counts
  them) of the node, from its operands'. -/
  ptrCond : Thunk Bool
  floating : Thunk Bool
  effects : Thunk Bool

/-- `evalArith`'s evaluation `r`, run from no record (`NodeMemo.arith`), as
run from the current one: its free floating operation if none was
recorded, and its overflow. -/
def replayArith (r : Except ConstError ((CVal × Option SrcPos) × Bool)) : AEval CVal := do
  match r with
  | .ok ((v, f), ovf) =>
    modify (· <|> f)
    if ovf then monadLift (set true : CEval Unit)
    pure v
  | .error err => throw err

/-- `addrSum`'s evaluation `r`, run from no record (`NodeMemo.sum`), as
run from the current one (`replayArith`). -/
def replaySum (r : Option (AddrSum × Option SrcPos)) : PEval AddrSum := do
  match r with
  | some (a, f) => modify (· <|> f); pure a
  | none => failure

/-- The `IntPtrPart`s of the integers converted to pointers in an
expression (`intPtrMemo`), each keyed by the integer, found by its span
and then by its address, or else compared in full (`sameExprC`; an
integer with other constructors, `sameExprX`), and computed when it is
first read (a `Thunk`). The evaluators (`evalArith`, `ptrEval`, `addrSum`,
`truthP`) read it: `addrSum` tries `evalArith` before it takes an
expression apart, and both reach the pointer constants converted to
integers in it, so without it an integer converted to a pointer that
nests in another's operand was evaluated about three times as often as
that one (`((int *)(long)((int *)(long)1 ? 1 : 0) ? 1 : 0)`, exponential
in the depth: 37 s at 16 levels, #607). -/
structure IntPtrMemo where
  map : Std.TreeMap Nat (List (AExpr × Bool × Thunk IntPtrPart)) := {}
  /-- Whether the evaluators fold what GCC folds algebraically in a static
  initialiser (#631): `x * 0` of an operand whose value is not known
  (`evalArith`), a conditional between arms of the same value whose
  condition's truth is not known (`evalArith`, `addrSum`), and sums of
  addresses in integers of another width than a pointer's (`addrSum`);
  and GCC's identities (#638): `x & 0`, `x | -1`, `x % 1`, `x && 0`, `x ||
  1`, an operand with itself (`same`), and arms compared after GCC's
  folds (`sameFolded`). Not in a `constexpr` initialiser nor anywhere
  else, which GCC refuses. -/
  gnu : Bool := false
  /-- With `gnu`, whether the evaluators also fold what compares two
  operands (`sameFolded`, #638): an operation between two operands that
  are the same (`x - x`, `x ^ x`, `x == x`), and a conditional whose
  condition's truth is not known between arms that are pointer constants
  or addresses (`ptrEqualArms`, `addrSumWith`). Off in the evaluations
  `sameFolded` makes itself (its indices, conditions and constants), so
  that comparing operands evaluates no operand again through another
  comparison, which took time exponential in the depth (`g - g - g -
  ...`, and an index that compares conditionals in an arm of a
  conditional, `&a[(g ? &a[...] : &a[1]) == &a[1]]`). -/
  same : Bool := true
  /-- Whether every operand of the expression evaluated is already known
to be defined for every value (`anyVal`, which checks the operands of an
operation before it evaluates the operation with `addrSum`): the folds
then drop operands without checking them again (`anyValueWhy` is
`none`). Each check would otherwise check the operands again, through
`addrSum`, which checks each part again, in time exponential in the
depth (`((((long)&x & 0) + (long)&x + 1) & 0) + ...`, #631, #638's
review). -/
  trusted : Bool := false
  /-- Whether `intPtrMemo` also keeps the evaluations of each node it walks
  (`nodes`, `NodeMemo`): in a static initialiser with a part evaluated
  together large enough to need it (`staticScalar`, #648, `partUpTo`,
  #650). Without it `nodes` is empty, so that the evaluators look no node
  up (#653). -/
  memoNodes : Bool := false
  /-- The evaluations of the nodes (`NodeMemo`), each keyed by the node, as
  `map`, of the nodes made of the constructors `sameExprC` compares
  exactly only (whose lookups compare no node in full, #648's review;
  calls, assignments and bit-fields among them, #650).
  The evaluators read them, so that each node is evaluated once for
  each setting, not once for each evaluation of an expression it is in:
  `addrSum` tries `evalArith` at every node before it takes it apart, and
  the folds check the operands they drop (`anyVal`) through `addrSum`,
  which took time about n³ to n⁴ in the depth (`(((long)&x & 0) +
  (long)&x + 1) & 0 ...`, chains of `-`, #648). -/
  nodes : Std.TreeMap Nat (List (AExpr × Thunk NodeMemo)) := {}

/-- Whether `IntPtrMemo.nodes` keeps no evaluation of `x`: a pointer,
which `evalArith`, `addrSum` and `anyVal` do not take apart (`ptrEval`
does, each of its integers once through `IntPtrMemo.map`), and which
costs no lookup (`IntPtrMemo.node?`); or an expression of 4 nodes or fewer
(`g`, `(long)g`, `(long)&g`, `g + 1`), which they evaluate at once. -/
def leafish (x : AExpr) : Bool :=
  x.ty.ty.isPointer || x.ty.ty matches .nullptr || sizeUpTo x 4 ≤ 4

/-- The evaluations kept for the node `x` in `m` (`IntPtrMemo.nodes`), found
by its span and then by its address, as `IntPtrMemo.entry?` finds an
integer's part made of such constructors. Only in a static
initialiser (`IntPtrMemo.gnu`), whose evaluations they are, and not of a
pointer (`leafish`). An expression of 4 nodes or fewer is looked up, not
counted (`sizeUpTo` at each lookup, which cost time, #650): none is kept,
and none is the same as one kept. -/
def IntPtrMemo.node? (m : IntPtrMemo) (x : AExpr) : Option NodeMemo :=
  if !m.gnu || m.nodes.isEmpty || x.ty.ty.isPointer || x.ty.ty matches .nullptr then none else
  (m.nodes[x.span.packed]?).bind fun l =>
    (l.find? fun (k, _) => withPtrEq x k (fun _ => (sameExprC x k).1) (sameExprC x k).2).map (·.2.get)

/-- The entry of the integer `x` in `m` (`IntPtrMemo`): whether it is made
of the constructors `sameExprC` compares exactly (`simple`), and its part.
A simple key is found by address first, any other compared in full
(`sameExprX`). -/
def IntPtrMemo.entry? (m : IntPtrMemo) (x : AExpr) : Option (Bool × Thunk IntPtrPart) :=
  (m.map[x.span.packed]?).bind fun l =>
    (l.find? fun (k, simple, _) =>
      if simple then withPtrEq x k (fun _ => (sameExprC x k).1) (sameExprC x k).2
      else sameExprX x k).map (·.2)

/-- The memoised part of the integer `x` (`IntPtrMemo.entry?`). -/
def IntPtrMemo.find? (m : IntPtrMemo) (x : AExpr) : Option (Thunk IntPtrPart) :=
  (m.entry? x).map (·.2)

/-- `m` with the part `v` of the integer `x`, `simple` if `x` is made of
the constructors `sameExprC` compares exactly. (A persistent map: each
part's thunk keeps the memo it was made with, #607's review.) -/
def IntPtrMemo.insert (m : IntPtrMemo) (x : AExpr) (simple : Bool) (v : Thunk IntPtrPart) :
    IntPtrMemo :=
  { m with map := m.map.insert x.span.packed ((x, simple, v) :: (m.map[x.span.packed]?.getD [])) }

/-- Whether the pointer constants `x` and `y`, of arms that are the same
(`sameFolded`), evaluated with the extents of objects, are the same, so
that either is the conditional's (#638): the same address (or into string
literals of the same elements, `sameString`), array and aggregate (not
`(int *)(void *)&a[0][0] + 1` and `&a[0][0] + 1`, which may reach other
elements), the same first operation C does not define, overflow and
round trip. -/
def sameArmVal (s : State) (x y : PVal) : Bool :=
  x.ub == y.ub && x.ext == y.ext && x.agg == y.agg && x.ovf == y.ovf && x.rt == y.rt &&
    (x.val == y.val || match x.val, y.val with
      | .addr p o, .addr q o' => o == o' && sameString s p q
      | _, _ => false)

/-- `hasPtrCond` of `x`, that of each operand by `r`. -/
@[inline] def hasPtrCondStep (r : AExpr → Bool) (x : AExpr) : Bool :=
  match x.node with
  | .cond c a b => c.ty.ty.isPointer || c.ty.ty matches .nullptr || r c || r a || r b
  | .paren y _ | .conv _ y _ _ _ | .unary _ _ y | .logNot y | .deref y _ | .addrOf y | .member y _ _
  | .bitField y _ _ | .complexPart _ y => r y
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b =>
    r a || r b
  | .builtin _ args _ _ => args.any r
  | _ => false

/-- Whether `x` has a conditional with a pointer condition in it, which
`addrSum` keeps (`AddrSum.conds`, #367), through the operands the
evaluators evaluate. -/
partial def hasPtrCond (x : AExpr) : Bool := hasPtrCondStep hasPtrCond x

/-- `hasFloating` of `x`, that of each operand by `r`. -/
@[inline] def hasFloatingStep (r : AExpr → Bool) (x : AExpr) : Bool :=
  (!x.ty.ty.isInteger && !x.ty.ty.isPointer && !(x.ty.ty matches .nullptr)) ||
  match x.node with
  | .cond c a b => r c || r a || r b
  | .paren y _ | .conv _ y _ _ _ | .unary _ _ y | .logNot y | .deref y _ | .addrOf y | .member y _ _
  | .bitField y _ _ | .complexPart _ y => r y
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b =>
    r a || r b
  | .builtin _ args _ _ => args.any r
  | _ => false

/-- Whether `x` has an expression of a floating or complex type in it,
through the operands the evaluators evaluate, which may make a free
floating operation (`AEval`). -/
partial def hasFloating (x : AExpr) : Bool := hasFloatingStep hasFloating x

/-- `designatorEffects y true`, the side effects of the operands it
evaluates by `r` (`gccEffectsStep`). -/
partial def gccDesignatorStep (r : AExpr → Bool) (y : AExpr) : Bool :=
  match y.node with
  | .var _ | .stringLit _ => false
  | .member z _ _ => gccDesignatorStep r z
  | .deref z _ => r z
  | _ => r y

/-- `hasSideEffects x true` (as GCC counts them), that of each operand of
the constructors the evaluators walk by `r` (`IntPtrMemo.nodes`), of any
other by `hasSideEffects`. -/
def gccEffectsStep (r : AExpr → Bool) (x : AExpr) : Bool :=
  let desig := gccDesignatorStep r
  x.ty.quals.volatile || staticLit x ||
  match x.node with
  | .addrOf y | .conv .arrayDecay y _ _ _ | .conv .functionDecay y _ _ _ => desig y
  | .conv _ y _ _ _ | .unary _ _ y | .logNot y | .deref y _ | .member y _ _ | .bitField y _ _
  | .complexPart _ y => r y
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b => r a || r b
  | .cond c a b => r c || r a || r b
  | _ => hasSideEffects x true

/-- `hasPtrCond x`, of the nodes `m` keeps (`IntPtrMemo.nodes`) as kept. -/
partial def ptrCondIn (m : IntPtrMemo) (x : AExpr) : Bool :=
  if !m.memoNodes || m.nodes.isEmpty then hasPtrCond x else
  match m.node? x with
  | some nm => nm.ptrCond.get
  | none => hasPtrCondStep (ptrCondIn m) x

/-- `hasFloating x`, of the nodes `m` keeps as kept (`ptrCondIn`). -/
partial def floatingIn (m : IntPtrMemo) (x : AExpr) : Bool :=
  if !m.memoNodes || m.nodes.isEmpty then hasFloating x else
  match m.node? x with
  | some nm => nm.floating.get
  | none => hasFloatingStep (floatingIn m) x

/-- `hasSideEffects x true`, of the nodes `m` keeps as kept (`ptrCondIn`). -/
partial def effectsIn (m : IntPtrMemo) (x : AExpr) : Bool :=
  if !m.memoNodes || m.nodes.isEmpty then hasSideEffects x true else
  match m.node? x with
  | some nm => nm.effects.get
  | none => gccEffectsStep (effectsIn m) x

/-- Whether neither of `a` and `b` has more nodes than twice the other's
and 8 (`sizeUpTo`), as `sameFolded` requires: in time linear in
the smaller, so that comparing the operands of each operation of a chain
(`g - h - g - ...`) takes time quasi-linear in its length, not
quadratic (#638's review). -/
partial def comparableSize (a b : AExpr) : Bool :=
  let rec go (c : Nat) : Bool :=
    let sa := sizeUpTo a c
    let sb := sizeUpTo b c
    if sa > c && sb > c then go (4 * c) else
    let bound := 2 * min sa sb + 8
    sizeUpTo a bound ≤ bound && sizeUpTo b bound ≤ bound
  go 2

/-- Whether the expressions `a` and `b`, as `normFolded` leaves them, are
the same (`sameFolded`, #638): the same constructors, symbols (or, with
`strs`, string literals of the same elements, `sameString`) and fields,
of the same types (but for pointers, whose value is their address), the
operands of `+`, `*`, `&`, `|`, `^`, `==` and `!=` in either order, and
`x < y` the same as `y > x`, as GCC compares them. -/
partial def eqShape (s : State) (strs : Bool) (a b : AExpr) : Bool :=
  let isPtr (ty : CType) : Bool := ty.isPointer || ty matches .nullptr
  let r := eqShape s strs
  let arithConv (k : ConvKind) : Bool := k matches .intPromotion | .usualArith | .cast | .assign
  let swap : Ast.CmpOp → Ast.CmpOp
    | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | .eq => .eq | .ne => .ne
  a.cat == b.cat && ((isPtr a.ty.ty && isPtr b.ty.ty && a.cat == .rvalue) || sameQualType a.ty.unqual b.ty.unqual) &&
  match a.node, b.node with
  | .var (.global x _), .var (.global y _) => x == y
  | .stringLit x, .stringLit y => x == y || (strs && sameString s x y)
  | .intConst v, .intConst w => v == w
  | .floatConst v, .floatConst w => v == w
  | .labelAddr f l, .labelAddr f' l' => f == f' && l == l'
  | .addrOf x, .addrOf y | .logNot x, .logNot y => r x y
  | .deref x i, .deref y j => i == j && r x y
  | .member x c i, .member y d j | .bitField x c i, .bitField y d j => c == d && i == j && r x y
  | .complexPart m x, .complexPart n y => m == n && r x y
  | .conv k x _ _ _, .conv k' y _ _ _ => (k == k' || (arithConv k && arithConv k')) && r x y
  | .unary o k x, .unary o' k' y => o == o' && k == k' && r x y
  | .arith o k l₁ r₁ _, .arith o' k' l₂ r₂ _ =>
    o == o' && k == k' &&
      ((r l₁ l₂ && r r₁ r₂) || ((o matches .add | .mul | .bitAnd | .bitOr | .bitXor) && r l₁ r₂ && r r₁ l₂))
  | .cmp o k l₁ r₁ _, .cmp o' k' l₂ r₂ _ =>
    k == k' && ((o == o' && r l₁ l₂ && r r₁ r₂) || (o' == swap o && r l₁ r₂ && r r₁ l₂))
  | .logAnd l₁ r₁, .logAnd l₂ r₂ | .logOr l₁ r₁, .logOr l₂ r₂ => r l₁ l₂ && r r₁ r₂
  | .cond c x y, .cond c' x' y' => r c c' && r x x' && r y y'
  | .ptrAdd p i z sb, .ptrAdd q j z' sb' => z == z' && sb == sb' && r p q && r i j
  | .ptrDiff l₁ r₁ z, .ptrDiff l₂ r₂ z' => z == z' && r l₁ l₂ && r r₁ r₂
  | _, _ => false

mutual
/-- Fold an arithmetic constant expression (C11 6.6p8): integer, floating
and character constants, `sizeof` and `_Alignof` results, and casts between
arithmetic types, combined by operators other than assignment, increment,
call and comma. The state records the first free floating operation
evaluated (`AEval`): operands first, and of `&&`, `||` and `?:` only the
operands evaluated. A node whose evaluations `memo` keeps
(`IntPtrMemo.nodes`) is evaluated once (`replayArith`). -/
partial def evalArith (s : State) (e : AExpr) (memo : IntPtrMemo := {}) : AEval CVal := fun f o =>
  -- (No lookup where `memo` keeps no evaluation of a node, #653.)
  if !memo.memoNodes then evalArithCore s e memo f o else
  match memo.node? e with
  | some nm => replayArith (nm.arith.get.pick memo.same memo.trusted).get f o
  | none => evalArithCore s e memo f o

/-- `evalArith` of a node, evaluated. -/
partial def evalArithCore (s : State) (e : AExpr) (memo : IntPtrMemo := {}) : AEval CVal := do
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
  -- The evaluation of a pointer constant operand (`ptrEval`).
  let ptrA (x : AExpr) : AEval PVal := do
    match (ptrEval s (memo := memo) x).run (← get) with
    | some (v, f) =>
      set f
      -- (An overflow on its path is flagged as in arithmetic.)
      if v.ovf then monadLift (set true : CEval Unit)
      pure v
    | none => notC "a pointer that is not an address constant"
  -- The truth of a scalar operand: of a pointer constant by `ptrTruthE`,
  -- the rule for every pointer truth in a static initialiser.
  let truthA (x : AExpr) : AEval Bool := do
    if x.ty.ty.isPointer || x.ty.ty matches .nullptr then
      match ptrTruthE s (← ptrA x) with
      | .ok v => pure v
      | .error why => notC why
    else pure !(← evalArith s (memo := memo) x).isZero
  if let some f ← cfmtOf e.ty.ty then
    match e.node with
    | .complexConst re im => return .cpx re im
    | .builtin .complex #[x, y] _ _ =>
      -- The parts, of the real type: no conversion.
      let (re, _) := (← evalArith s (memo := memo) x).toCpx f
      let (im, _) := (← evalArith s (memo := memo) y).toCpx f
      return .cpx re im
    | .conv .lvalue x _ _ _ =>
      match namedConstantT s x with
      | some (.scalar v) => return ← evalArith s (memo := memo) (.ofAst v)
      | some .zero => return .cpx (.zero f) (.zero f)
      | _ => notC "an object's value"
    | .conv kind x _ _ _ =>
      if !(kind matches .usualArith | .cast | .assign) then
        notC "a conversion that is not allowed in an arithmetic constant expression"
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      let (re, im) ← toCpxNote e.loc f (← evalArith s (memo := memo) x)
      return .cpx re im
    | .unary .neg _ x =>
      let (re, im) := (← evalArith s (memo := memo) x).toCpx f
      return .cpx (← neg re) (← neg im)
    | .arith op _ l r _ =>
      let vl ← evalArith s (memo := memo) l
      let vr ← evalArith s (memo := memo) r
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
    -- (A conditional as a real one, below: its arms of the same value
    -- with a condition not known too, #631.)
    | .cond .. => pure ()
    | _ => notC "an expression that is not an arithmetic constant"
  match e.node with
  | .intConst v => return .int v
  | .sizeofType _ v _ | .alignofType _ v _ => return .int v
  | .complexPart imag x =>
    match ← evalArith s (memo := memo) x with
    | .cpx re im => return .flt (if imag then im else re)
    | _ => notC "a part of a non-complex value"
  | .floatConst v =>
    match ← fmtOf e.ty.ty with
    | some _ => return .flt v
    | none => notC "a floating constant of non-floating type"
  | .conv .lvalue x _ _ _ =>
    if let .complexPart imag y := x.node then
      -- A part of a `constexpr` complex object.
      match namedConstantT s y, ← fmtOf e.ty.ty with
      | some (.scalar v), _ =>
        match ← evalArith s (memo := memo) (.ofAst v) with
        | .cpx re im => return .flt (if imag then im else re)
        | _ => notC "a part of a non-complex value"
      | some .zero, some f => return .flt (.zero f)
      | _, _ => notC "an object's value"
    else
    match namedConstantT s x, ← fmtOf e.ty.ty with
    | some (.scalar v), _ => evalArith s (memo := memo) (.ofAst v)
    | some .zero, some f => return .flt (.zero f)
    | some .zero, none => if e.ty.ty.isInteger then return .int 0 else notC "an object's value"
    | _, _ => notC "an object's value"
  | .conv .toBool x _ _ _ =>
    -- A pointer constant converts too, by its truth (`ptrTruthE`).
    if x.ty.ty.isPointer || x.ty.ty matches .nullptr then
      return .int (if ← truthA x then 1 else 0)
    else
      let v ← evalArith s (memo := memo) x
      if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
      return .int (if v.isZero then 0 else 1)
  | .conv kind x _ _ _ =>
    if !(kind matches .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion) then
      notC "a conversion that is not allowed in an arithmetic constant expression"
    if !x.ty.ty.isArithmetic then notC "a conversion from a non-arithmetic type"
    -- A complex value converts to a real type by its real part (6.3.1.7).
    let v ← match ← evalArith s (memo := memo) x with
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
    match ← evalArith s (memo := memo) x, op with
    | .int v, .neg => return .int (← normArith kind (-v))
    | .int v, .bitNot => return .int (← normArith kind (-v - 1))
    | .flt b, .neg => return .flt (← neg b)
    | .flt _, .bitNot => notC "~ on a floating value"
    | .cpx .., _ => notC "a complex operand"
  | .logNot x => return .int (if ← truthA x then 0 else 1)
  | .arith op kind l r _ =>
    -- In a static initialiser, an integer product with a factor 0 is 0,
    -- as GCC folds it, whatever the value of the other factor, whose
    -- evaluation must be defined for every value (`anyValueWhy`, #631);
    -- and so for the other identities below (#638). (Other operators are
    -- evaluated as outside one: a chain of `+` as fast.)
    if memo.gnu && e.ty.ty.isInteger && op matches .mul | .bitAnd | .bitOr | .rem | .sub | .bitXor then
      let vl ← AEval.attempt (evalArith s (memo := memo) l)
      -- (A left operand that is a constant that does not decide the value,
      -- the usual case: the right one as outside a static initialiser.)
      let decides : Bool := match vl, op with
        | .ok (.int a), .mul | .ok (.int a), .bitAnd => a == 0
        | .ok (.int _), .bitOr => true
        | .ok (.int _), _ => false
        | _, _ => true
      if !decides then
        if let .ok (.int a) := vl then
          match ← evalArith s (memo := memo) r with
          | .int b => return .int (← foldIntArith e.loc op kind a b)
          | _ => notC "mixed integer and floating operands"
      -- (Not of an operand with a pointer condition in it, which `addrSum`
      -- folds so, keeping the pointer conditions of the operands, #367:
      -- `(&x ? (long)&s : 0) - (&f ? (long)&s : 0)`.)
      let noSum (x : AExpr) : Bool := !ptrCondIn memo x
      -- (`x - x` and `x ^ x`: a left operand not known, of a right one
      -- that is not the same, is the value's error, the right one not
      -- evaluated, so that a chain `g - h - g - ...` fails as fast as
      -- outside a static initialiser, #638's review.)
      if op matches .sub | .bitXor then
        if let .error err := vl then
          if !(err matches .notConstant ..) ||
              !(memo.same && sameFolded s memo false l r && noSum l && noSum r) then
            throw err
      let vr ← AEval.attempt (evalArith s (memo := memo) r)
      let unknown (v : Except ConstError CVal) : Bool := v matches .error (.notConstant ..)
      -- The value `v`, of operands `xs` whose evaluation must be defined.
      let folded (v : Int) (xs : List AExpr) : AEval CVal := do
        for x in xs do
          if let some why := anyValueWhy s memo x then throw (.notConstant x.loc why)
        return .int v
      if op matches .mul then
        -- (A factor 0 that is not an arithmetic constant but whose value is
        -- defined and 0 for every value, `anyVal`: `(int)(long)&h -
        -- (int)(long)&h`.)
        let zero (v : Except ConstError CVal) (y : AExpr) : Bool := match v with
          | .ok (.int 0) => true
          | .error (.notConstant ..) => (anyVal s memo y matches .ok (some (.int 0)))
          | _ => false
        let other : Option AExpr :=
          if unknown vl && zero vr r then some l
          else if unknown vr && zero vl l then some r
          else none
        if let some x := other then return ← folded 0 [x]
      -- Other operations whose value does not depend on an operand not
      -- known, as GCC folds them (#638): `x & 0`, `x | -1` (all ones in
      -- the type), `x % 1`, and `x - x` and `x ^ x` of the same operand
      -- (`sameFolded`). Not `x % -1` nor `x / x`, which C does not define
      -- for every value (6.5.5p5, p6).
      let wrap (v : Int) : Int := match intKindOf? s e.ty.ty with
        | some k => wrapTo t k v
        | none => v
      let isC (v : Except ConstError CVal) (c : Int) : Bool := match v with
        | .ok (.int i) => wrap i == wrap c
        | _ => false
      match op with
      | .bitAnd =>
        if isC vl 0 && unknown vr && noSum r then return ← folded 0 [r]
        if isC vr 0 && unknown vl && noSum l then return ← folded 0 [l]
      | .bitOr =>
        if isC vl (-1) && unknown vr && noSum r then return ← folded (wrap (-1)) [r]
        if isC vr (-1) && unknown vl && noSum l then return ← folded (wrap (-1)) [l]
      | .rem => if isC vr 1 && unknown vl && noSum l then return ← folded 0 [l]
      | .sub | .bitXor =>
        -- (The operands the same, above.)
        if unknown vl && unknown vr then return ← folded 0 [l, r]
      | _ => pure ()
      match vl, vr with
      | .ok (.int a), .ok (.int b) => return .int (← foldIntArith e.loc op kind a b)
      | .error err, _ | _, .error err => throw err
      | _, _ => notC "mixed integer and floating operands"
    match ← evalArith s (memo := memo) l, ← evalArith s (memo := memo) r with
    -- The operator applies to the operands' values, already evaluated.
    | .int a, .int b => return .int (← foldIntArith e.loc op kind a b)
    | .flt a, .flt b => return .flt (← ar op a b)
    | _, _ => notC "mixed integer and floating operands"
  | .cmp op _ l r _ =>
    let plain : AEval CVal := do
      -- Pointer constants compare as `ptrCompare` says, where it knows.
      if l.ty.ty.isPointer || l.ty.ty matches .nullptr || r.ty.ty.isPointer || r.ty.ty matches .nullptr then
        let a ← ptrA l
        let b ← ptrA r
        match ptrCompare s op a b with
        | .ok v => return .int (if v then 1 else 0)
        | .error why => notC why
      let res : Bool ← match ← evalArith s (memo := memo) l, ← evalArith s (memo := memo) r with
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
    -- In a static initialiser, a comparison of an operand not known with
    -- itself (`sameFolded`), of integers, or of pointers by `==` or `!=`,
    -- whose evaluation is defined for every value (`anyValueWhy`): its
    -- value, as GCC folds it (`g == g` is 1, `g < g` 0, #638). Not of
    -- floating values (a NaN is not equal to itself).
    let isPtr (y : AExpr) : Bool := y.ty.ty.isPointer || y.ty.ty matches .nullptr
    if !(memo.gnu && memo.same &&
        ((l.ty.ty.isInteger && r.ty.ty.isInteger) || (isPtr l && isPtr r && op matches .eq | .ne))) then
      return ← plain
    match ← AEval.attempt plain with
    | .ok v => return v
    | .error err =>
      let .notConstant .. := err | throw err
      -- An operand with a conditional on a pointer condition is left to
      -- the integers computed from addresses, which keep its conditions
      -- (#367), as for `x - x` above.
      if !sameFolded s memo false l r || ptrCondIn memo l || ptrCondIn memo r then throw err
      for x in [l, r] do
        if let some why := anyValueWhy s memo x then throw (.notConstant x.loc why)
      return .int (if op matches .eq | .le | .ge then 1 else 0)
  | .logAnd l r | .logOr l r =>
    let and := e.node matches .logAnd ..
    match ← AEval.attempt (truthA l) with
    | .ok v =>
      if v != and then return .int (if v then 1 else 0)
      return .int (if ← truthA r then 1 else 0)
    | .error err =>
      -- In a static initialiser, a left operand whose truth is not known,
      -- but whose evaluation is defined for every value (`anyValueWhy`),
      -- and a right one that decides (`g && 0`, `g || 1`): that value, as
      -- GCC folds it (#638), if the right one has no free floating
      -- operation (it is evaluated only for some values, as the arms of a
      -- conditional, `.cond`).
      let .notConstant .. := err | throw err
      if !memo.gnu then throw err
      let rv ← AEval.attempt (monadLift ((truthA r).run none) : AEval (Bool × Option SrcPos))
      let .ok (v, none) := rv | throw err
      if v == and then throw err
      if let some why := anyValueWhy s memo l then throw (.notConstant l.loc why)
      return .int (if and then 0 else 1)
  | .cond c a b =>
    if !memo.gnu then return ← (if ← truthA c then evalArith s (memo := memo) a else evalArith s (memo := memo) b)
    match ← AEval.attempt (truthA c) with
    | .ok v => if v then evalArith s (memo := memo) a else evalArith s (memo := memo) b
    | .error err =>
      -- In a static initialiser, a condition whose truth is not known
      -- between arms of the same value, which C determines (no free
      -- floating operation): that value, as GCC folds it, if the
      -- condition's evaluation is defined for every value
      -- (`anyValueWhy`, #631).
      let .notConstant .. := err | throw err
      let arm (x : AExpr) : AEval (Option (CVal × Option SrcPos)) := do
        match ← AEval.attempt (monadLift ((evalArith s x memo).run none) : AEval (CVal × Option SrcPos)) with
        | .ok r => pure (some r)
        | .error _ => pure none
      let (some (va, fa), some (vb, fb)) := (← arm a, ← arm b) | throw err
      -- (Both free, or neither: then the first arm's free operation.)
      if !va.same vb || fa.isSome != fb.isSome then throw err
      if let some why := anyValueWhy s memo c then throw (.notConstant c.loc why)
      modify (· <|> fa)
      return va
  | .builtin b args _ _ =>
    -- A bit builtin of a constant, where it is defined, as `evalIntConst`.
    match b.bitWidth?, args.toList with
    | some w, [x] =>
      match ← evalArith s (memo := memo) x with
      | .int v =>
        match b.bitValue (v % (2 ^ w : Int)).toNat with
        | some r => return .int r
        | none => notC s!"{(b.defaultName.drop "__builtin_".length).toString} of zero, which is undefined"
      | _ => notC "a builtin of a non-integer value"
    | _, [x, y, c] =>
      match b with
      | .overflowP op sg w =>
        if !(c.toAst s.lowerCtx).effectFree then notC "an overflow predicate whose third operand has side effects"
        match ← evalArith s (memo := memo) x, ← evalArith s (memo := memo) y with
        | .int vx, .int vy => return .int (Ast.Builtin.overflowPValue op sg w vx vy)
        | _, _ => notC "an overflow predicate of non-integer values"
      | _ => notC "a builtin call that is not a constant"
    | _, _ => notC "a builtin call that is not a constant"
  | _ => notC "an expression that is not an arithmetic constant"

/-- A static lvalue (`LVal`), evaluated with its path (`PEval`: recording
the free floating operations of the conditions it evaluates). An object
or string literal is its own array and aggregate. A member is in the
aggregate of the lvalue it is a member of; one of array type that is the
last member reaches the end of that lvalue (a flexible array member, or
one used as one, as the interpreter has it). An element (`*p`) is in the
array `p` points into, and must lie in it (C11 6.5.6p8: `a[2]` of `int
a[2][2]` is not an lvalue C defines). -/
partial def lvalP (s : State) (e : AExpr) (bounds : Bool := true) (memo : IntPtrMemo := {}) : PEval LVal :=
  let self (sym : String) : LVal :=
    let n := if bounds then objEnd s sym else none
    { sym, off := 0, size := n, arr := (0, n), agg := (0, n) }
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
    if ((idx.bind (s.globals[·]?)).map (·.threadLocal)).getD false then failure else pure (self sym)
  | .stringLit sym => pure (self sym)
  | .member x c i => do
    let b ← lvalP s (memo := memo) x bounds
    return lvalMember s b c i
  | .deref p _ => do
    let pv ← ptrEval s (memo := memo) p bounds
    let some l := lvalDeref s e pv | failure
    return l
  | _ => failure

/-- Evaluate the address constant or integer-valued pointer constant `e`
(`PVal`), in one pass over it: its value, the array and aggregate it
points into, the first operation C does not define on its path, and
whether an integer constant on it overflowed (`PEval`, as `lvalP`). Its
array is that of the lvalue whose address it is, or that the lvalue is
(an array that decays); converted to a pointer to a character type or
`void` from another, it may reach every byte of its object (6.3.2.3p7),
as one computed from an integer may (`(int *)((long)&x + 4)`, which GCC
folds). Arithmetic must give an address in its array or just past its
end (6.5.6p8), and on a null or integer-valued pointer must add nothing.
Without `bounds`, the extents of objects are not looked up: the value and
`ovf` are the same, but `ub` and the arrays are not meaningful (for a
pointer kept as it is, whose arithmetic is the consumer's to check). -/
partial def ptrEval (s : State) (e : AExpr) (bounds : Bool := true) (memo : IntPtrMemo := {}) : PEval PVal :=
  let w := 8 * s.target.pointer.size
  let m : Int := (2 ^ w : Nat)
  let conv (x : AExpr) : PEval PVal := do
    return ptrConvStep s bounds e x (← ptrEval s (memo := memo) x bounds)
  match e.node with
  -- `&*q` is `q`, not dereferenced (C11 6.5.3.2p3), also when it is an
  -- integer value (`&*(int *)0`).
  | .addrOf x =>
    match x.node with
    | .deref q _ => ptrEval s (memo := memo) q bounds
    | _ => return (← lvalP s (memo := memo) x bounds).addrP
  | .conv .arrayDecay x _ _ _ | .conv .functionDecay x _ _ _ => return (← lvalP s (memo := memo) x bounds).decayP
  | .conv .pointerToPointer x _ _ _ => conv x
  -- A pointer cast that needs no conversion.
  | .conv .cast x _ _ _ => if e.ty.ty.isPointer then conv x else failure
  | .conv .nullToPointer _ _ _ _ => pure { val := .int 0 }
  -- A named constant: a `constexpr` pointer object or member (C23 6.6p7),
  -- which is null.
  | .conv .lvalue x _ _ _ =>
    match namedConstantT s x with
    | some (.scalar v) => ptrEval s (memo := memo) (.ofAst v) bounds
    | some .zero => pure { val := .int 0 }
    | _ => failure
  -- The selected arm of a conditional with a constant condition, whose
  -- truth is known (`ptrTruthE` for a pointer).
  | .cond c a b => do
    let truth : PEval (Bool × Bool) :=
      if c.ty.ty.isPointer || c.ty.ty matches .nullptr then do
        let pc ← ptrEval s (memo := memo) c true
        match ptrTruthE s pc with
        | .ok v => pure (v, pc.ovf)
        | .error _ => failure
      else do
        match ((evalArith s (memo := memo) c).run (← get)).run false with
        | .ok ((v, f), ovf) => set f; pure (!v.isZero, ovf)
        | .error _ => failure
    match truth.run (← get) with
    | some ((nz, o), f) =>
      set f
      let p ← ptrEval s (memo := memo) (if nz then a else b) bounds
      return { p with ovf := p.ovf || o }
    | none =>
      -- (Its arms the same pointer constant, `ptrEqualArms`, #631.)
      let some p := ptrEqualArms s memo e c a b | failure
      return p
  -- An integer-valued pointer is its bits: the value modulo 2^(pointer
  -- width), as GCC converts (so `(void *)((unsigned __int128)1 << 64)` is
  -- null).
  -- (Its value before the conversion is memoised, `IntPtrMemo`: found
  -- there, or computed with the memo of those nested in it.)
  | .conv .intToPointer x _ _ _ =>
    let part := match memo.find? x with
      | some v => v.get
      | none => intPtrPart s (intPtrMemo s memo x) x
    match part with
    | .int v ovf => pure { val := .int (v % m), ovf }
    | .sum none => failure
    | .sum (some (a, f)) => do
      -- An address converted to an integer and back (`intToPtrStep`),
      -- with the first free floating operation of its evaluation if none
      -- was recorded before.
      modify (· <|> f)
      let some p := intToPtrStep s bounds a | failure
      return p
  | .ptrAdd p i sz sub => do
    let pv ← ptrEval s (memo := memo) p bounds
    let some q := ptrAddStep s pv i sz sub (indexValue s memo i) | failure
    return q
  | .intConst v => if e.ty.ty matches .nullptr then pure { val := .int v } else failure
  | .labelAddr f l => pure { val := .label f l }
  | _ => failure

/-- The value of an integer constant expression computed from address
constants (`AddrSum`, `addrSumWith`), with the first free floating
operation of the constants it evaluates (`PEval`). -/
partial def addrSum (s : State) (e : AExpr) (memo : IntPtrMemo := {}) : PEval AddrSum := fun f =>
  -- (As `evalArith`.)
  if !memo.memoNodes then addrSumCore s e memo f else
  match memo.node? e with
  | some nm => replaySum (nm.sum.get.pick memo.same memo.trusted).get f
  | none => addrSumCore s e memo f

/-- `addrSum` of a node, evaluated, its operands by `addrSum` where `memo`
keeps evaluations of nodes (so each once, `IntPtrMemo.nodes`). -/
partial def addrSumCore (s : State) (e : AExpr) (memo : IntPtrMemo := {}) : PEval AddrSum :=
  addrSumWith s { arith := fun x => evalArith s x memo, ptr := fun a => return (← ptrEval s a true memo, a),
                  cond := fun c => return ((← truthP s c memo), c), ptrVal := fun a => ptrEval s a true memo,
                  truth := fun x => truthP s x memo, gnu := memo.gnu, defined := anyValueWhy s memo,
                  sameExpr := fun a b => memo.same && sameFolded s memo true a b,
                  sub := if memo.nodes.isEmpty then none else some fun x => addrSum s x memo } e

/-- In a static initialiser, the pointer constant that a conditional whose
condition's truth is not known, but whose evaluation C defines
(`anyValueWhy`), has when its arms are that constant written the same way
up to what GCC folds (`sameFolded`), as GCC folds it (`g ? &g : &g`, #631;
`g ? &a[1] : &a[1] + 0`, `g ? "ab" : "ab"`, #638): the first arm's (a
string literal of the same elements as the second's is that one). The
arms are evaluated with the extents of objects whatever the caller's
bounds (`sameArmVal`), so that every evaluation of the conditional
agrees (`armsEqual`). -/
partial def ptrEqualArms (s : State) (memo : IntPtrMemo) (e c a b : AExpr) : Option PVal :=
  let pa := Thunk.mk fun _ => (ptrEval s a true memo).run' none
  let pb := Thunk.mk fun _ => (ptrEval s b true memo).run' none
  if armsEqual s memo e c a b pa pb then pa.get else none

/-- Whether the conditional `e`, whose condition `c`'s truth is not
known, is its first arm `a`, which is a pointer constant as its second
arm `b` is (`pa` and `pb`, evaluated with the extents of objects): in a
static initialiser, of arms of the conditional's type that are the same
after GCC's folds (`sameFolded`) and the same pointer constant
(`sameArmVal`), of a condition whose evaluation C defines
(`anyValueWhy`), as GCC folds it (#631, #638). The one decision of
`ptrEqualArms`, which evaluates the conditional, and `foldPtrConds`,
which writes it back, so that they agree (#638's review). -/
partial def armsEqual (s : State) (memo : IntPtrMemo) (e c a b : AExpr)
    (pa pb : Thunk (Option PVal)) : Bool :=
  memo.gnu && memo.same && sameQualType a.ty e.ty && sameFolded s memo true a b &&
    match pa.get, pb.get with
    | some x, some y => sameArmVal s x y && (anyValueWhy s memo c).isNone
    | _, _ => false

/-- The value of the index `i` of pointer arithmetic, with whether it
overflowed: an integer constant, or in a static initialiser what
`evalArith` folds (`&a[g * 0 + 1]`, as GCC folds it, #631). -/
partial def indexValue (s : State) (memo : IntPtrMemo) (i : AExpr) : Option (Int × Bool) :=
  match (evalIntConst s i.toAstConst).run false with
  | .ok r => some r
  | .error _ =>
    if !memo.gnu then none
    else match ((evalArith s i memo).run' none).run false with
      | .ok (.int k, ovf) => some (k, ovf)
      | _ => none

/-- `x` as GCC folds it before it compares two operands (`sameFolded`,
#638), of the same value wherever `x` is defined, each node once, its
operands first: without its parentheses, a conversion between pointers
(whose value is the address) or between integers of the same type, `&*p`
and `*&y` (of `y`'s type; but not `&p[i]`, which GCC keeps: `&a[1]` is
not `a + 1`), an addition or subtraction of 0 and a product by 1 (`&a[1] +
0`, `g + 0`, `1 * g`), a pointer plus an index of value 0, an index by its
value (`indexValue`: `&a[g * 0 + 1]` is `&a[1]`), an integer operation
of constants by its value (`(1 + 2)` is 3), and a conditional whose
condition's truth is known by its selected arm, or between arms that are
the same (`eqShape`, string literals of the same elements with `strs`) by
the first. Its constants are evaluated without the folds that compare
operands (`IntPtrMemo.same`). -/
partial def normFolded (s : State) (memo : IntPtrMemo) (strs : Bool) (x : AExpr) : AExpr :=
  let memo := { memo with same := false }
  let n := normFolded s memo strs
  let re (node : ExprNode) : AExpr := .mk node x.ty x.cat x.loc x.span
  let int (v : Int) (y : AExpr) : AExpr := .mk (.intConst v) y.ty.unqual .rvalue y.loc y.span
  let isK (y : AExpr) : Bool := y.node matches .intConst _
  let isV (y : AExpr) (c : Int) : Bool := match y.node with
    | .intConst v => v == c
    | _ => false
  -- (An integer operation of constants: its value.)
  let fold (y : AExpr) : AExpr :=
    let consts := match y.node with
      | .arith _ _ a b _ | .cmp _ _ a b _ | .logAnd a b | .logOr a b => isK a && isK b
      | .unary _ _ a | .logNot a => isK a
      | .conv k a _ _ _ => isK a && (k matches .intPromotion | .usualArith | .cast | .assign)
      | _ => false
    if !(consts && y.ty.ty.isInteger) then y
    else match ((evalArith s y memo).run' none).run false with
      | .ok (.int v, false) => int v y
      | _ => y
  match x.node with
  | .paren y _ => n y
  | .enumConst _ v => int v x
  | .sizeofType _ v _ | .alignofType _ v _ => int v x
  | .conv k y fc fa rp =>
    let y' := n y
    if (k matches .pointerToPointer | .cast) && x.ty.ty.isPointer && y.ty.ty.isPointer then y'
    else if (k matches .intPromotion | .usualArith | .cast | .assign) && x.ty.ty.isInteger &&
        sameQualType y.ty.unqual x.ty.unqual then y'
    else fold (re (.conv k y' fc fa rp))
  | .addrOf y =>
    let y' := n y
    match y'.node with
    | .deref q false => q
    | _ => re (.addrOf y')
  | .deref y sb =>
    let y' := n y
    match sb, y'.node with
    | false, .addrOf z => if sameQualType z.ty.unqual x.ty.unqual then z else re (.deref y' sb)
    | _, _ => re (.deref y' sb)
  | .ptrAdd p i z sb =>
    let p' := n p
    match indexValue s memo i with
    | some (0, false) => p'
    | some (v, false) => re (.ptrAdd p' (int v i) z sb)
    | _ => re (.ptrAdd p' (n i) z sb)
  | .arith op k l r fa =>
    let l' := n l
    let r' := n r
    if x.ty.ty.isInteger && ((op matches .add | .sub && isV r' 0) || (op matches .mul && isV r' 1)) then l'
    else if x.ty.ty.isInteger && ((op matches .add && isV l' 0) || (op matches .mul && isV l' 1)) then r'
    else fold (re (.arith op k l' r' fa))
  | .unary op k y => fold (re (.unary op k (n y)))
  | .logNot y => fold (re (.logNot (n y)))
  | .cmp op k l r fa => fold (re (.cmp op k (n l) (n r) fa))
  | .logAnd l r => fold (re (.logAnd (n l) (n r)))
  | .logOr l r => fold (re (.logOr (n l) (n r)))
  | .member y c i => re (.member (n y) c i)
  | .bitField y c i => re (.bitField (n y) c i)
  | .complexPart m y => re (.complexPart m (n y))
  | .ptrDiff l r z => re (.ptrDiff (n l) (n r) z)
  | .cond c a b =>
    match (truthP s c memo).run' none with
    | some (v, _) => n (if v then a else b)
    | none =>
      let a' := n a
      let b' := n b
      if eqShape s strs a' b' then a' else re (.cond (n c) a' b')
  | _ => x

/-- Whether the operands `a` and `b` of a static initialiser are the same
expression up to what GCC folds before it compares them (#638): the same
after `normFolded` (`eqShape`), so that their values are the same
wherever both are defined, which the caller checks (`anyValueWhy`). With
`strs` (the arms of a conditional, either of which may be its value),
string literals of the same elements are the same; not otherwise (`"a"
== "a"` is not known, 6.4.5p7). As GCC compares them: `g - g`, `(u + 1) -
(1 + u)`, `g ? &a[1] : &a[1] + 0`; not `&a[1]` and `a + 1`, nor `a[1]`
and `*(a + 1)`, which GCC does not fold. Only of operands neither of
which has more than twice the other's nodes and 8 (`comparableSize`), so that a comparison takes time linear in the
smaller. -/
partial def sameFolded (s : State) (memo : IntPtrMemo) (strs : Bool) (a b : AExpr) : Bool :=
  comparableSize a b && eqShape s strs (normFolded s memo strs a) (normFolded s memo strs b)

/-- The truth of the scalar `x` (a condition) whose value is a constant
computed from addresses, with whether an integer on its path overflowed:
a pointer constant (`ptrEval`, `ptrTruthE`), or an integer (`addrSum`,
`AddrSum.truth`). -/
partial def truthP (s : State) (x : AExpr) (memo : IntPtrMemo := {}) : PEval (Bool × Bool) := do
  if x.ty.ty.isPointer || x.ty.ty matches .nullptr then
    let p ← ptrEval s (memo := memo) x
    match ptrTruthE s p with
    | .ok v => pure (v, p.ovf)
    | .error _ => failure
  else
    match ((evalArith s (memo := memo) x).run (← get)).run false with
    | .ok ((v, f), ovf) => set f; pure (!v.isZero, ovf)
    | _ =>
      let a ← addrSum s (memo := memo) x
      pure (← a.truth s, a.ovf)

/-- Whether the evaluation of `x`, an operand of a static initialiser that
is not a constant, is defined whatever the values of the objects it reads
and of the addresses in it (#631): `none` if so, else why not. Such an
operand is kept only where the result does not depend on its value (`x *
0`, `x & 0`, `x - x`, `evalArith`, #638; the condition of a conditional whose arms have the same
value, `evalArith`, `addrSumWith`), as GCC folds it. It has no side
effect (`hasSideEffects`, as GCC counts them), and is made of: constants
and pointer constants (`ptrEval`, as C defines them, `PVal.ub`); integers
computed from addresses (`addrSum`); reads of objects that are not
volatile (an atomic one's is a load, which is not), designated by static
lvalues as C defines them (`lvalP`, not the undefined weak symbols, which
may be null) or thread-local (the same in every thread, for this); and,
on these, the conversions between arithmetic types (but from a floating
type to an integer one, undefined out of range, 6.3.1.4p1), `~`, `!`,
`&`, `|`, `^`, comparisons (of pointers, equality only: 6.5.8p5), `&&`,
`||` and `?:`, and the operators that may overflow (6.5p5) only where they
cannot: on unsigned integers or floating values, or with an operand that
makes them exact (`x + 0`, `x - 0`, `x * 1`, `x * 0`); `/` and `%` by a
constant other than 0 (and -1, signed); shifts by a constant less than
the width, `<<` of an unsigned value only. -/
partial def anyValueWhy (s : State) (memo : IntPtrMemo) (x : AExpr) : Option String :=
  if memo.trusted then none else
  match anyVal s memo x with
  | .ok _ => none
  | .error why => some why

/-- `anyValueWhy`, with the value of `x` when it is a constant (`some`), or
`none` when it depends on the value of an object or an address. A node
whose evaluations `memo` keeps (`IntPtrMemo.nodes`) is checked once. -/
partial def anyVal (s : State) (memo : IntPtrMemo) (x : AExpr) : Except String (Option CVal) :=
  -- (As `evalArith`.)
  if !memo.memoNodes then anyValCore s memo x else
  match memo.node? x with
  | some nm => (nm.any.get.pick memo.same memo.trusted).get
  | none => anyValCore s memo x

/-- `anyVal` of a node, checked. -/
partial def anyValCore (s : State) (memo : IntPtrMemo) (x : AExpr) : Except String (Option CVal) := do
  let t := s.target
  let isPtr (ty : CType) : Bool := ty.isPointer || ty matches .nullptr
  -- No side effect (`hasSideEffects`, as GCC counts them) where `x` is
  -- evaluated: each part that is not evaluated part by part below is
  -- checked whole, and the operand of `&&`, `||` or `?:` that is not
  -- evaluated for any value is not (`g && (0 && f())`).
  let noEffect (y : AExpr) : Except String Unit :=
    if effectsIn memo y then throw "an expression with a side effect" else pure ()
  let ovfWhy := "an operation that overflows on a value it may be evaluated with, which C does not define (6.5p5)"
  -- The node `n` (`x`'s, with its operands' values in place) folded.
  let here (n : ExprNode) : Except String (Option CVal) :=
    match ((evalArith s (.mk n x.ty x.cat x.loc x.span) memo).run' none).run false with
    | .ok (_, true) => throw ovfWhy
    | .ok (v, false) => pure (some v)
    | .error (.notConstant _ why) => throw why
    | .error (.divByZero _) => throw "division by zero in a constant expression"
    | .error (.unsupported _ _ msg) => throw msg
  -- An operand's value in its place, when it is one.
  let lit (y : AExpr) (v : CVal) : Option AExpr := match v with
    | .int i => some (.mk (.intConst i) y.ty.unqual .rvalue y.loc y.span)
    | .flt b => some (.mk (.floatConst b) y.ty.unqual .rvalue y.loc y.span)
    | .cpx .. => none
  -- An integer computed from addresses (`addrSum`, which in a signed type
  -- of another width than a pointer's does not overflow for any value of
  -- the addresses, and keeps an operand it discards only when it is
  -- defined): the arithmetic GCC folds on them is not refused here. Of
  -- an operation whose operands are checked (`checked`), its evaluation
  -- not checking them again (`IntPtrMemo.trusted`).
  let sum (why : String) (checked : Bool := true) : Except String (Option CVal) := do
    noEffect x
    match (addrSum s x (if checked then { memo with trusted := true } else memo)).run' none with
    | some a =>
      match a.ub with
      | some u => throw u
      | none =>
        if a.ovf then throw ovfWhy
        else pure (if a.isInt then some (.int a.off) else none)
    | none => throw why
  -- (An operand evaluated only for some values, the right one of `&&`
  -- or `||` and the arms of `?:`, without a free floating operation,
  -- as `evalArith` has it: not `g && (0.0 / 0.0 == 0)`, #638's review.)
  -- (`y` checked, `IntPtrMemo.trusted`.)
  let noFree (y : AExpr) : Bool := !floatingIn memo y ||
    (((evalArith s y { memo with trusted := true }).run none).run false matches .ok ((_, none), _))
  let kind := intKindOf? s x.ty.ty
  let signed := kind.any (t.isSigned ·)
  let overflowWhy := "signed arithmetic on a value that is not known, which C does not define where it overflows (6.5p5)"
  -- A read of the object `y`.
  let read (y : AExpr) : Except String (Option CVal) := do
    if y.ty.quals.volatile then throw "a volatile object's value"
    noEffect y
    if threadLocalRoot s y then return none
    -- (A bit-field, in the object its structure is.)
    let y := match y.node with
      | .bitField z _ _ => z
      | _ => y
    match (lvalP s y true memo).run' none with
    | some l =>
      if let some u := l.ub then throw u
      if weakUndefined s l.sym then
        throw "the value of an undefined weak symbol, whose address may be null"
      return none
    | none => throw "the value of an object that is not designated by an address constant, which may not be an object (6.5.3.2p4)"
  if isPtr x.ty.ty then
    if let .conv .lvalue y _ _ _ := x.node then
      if (namedConstantT s y).isNone then return ← read y
    noEffect x
    match (ptrEval s x true memo).run' none with
    | some pv => if let some u := pv.ub then throw u else return none
    | none =>
      -- (The address of a thread-local object, which is not null.)
      match x.node with
      | .addrOf y | .conv .arrayDecay y _ _ _ => if threadLocalRoot s y then return none
      | _ => pure ()
      throw "a pointer that is not an address constant"
  match x.node with
  | .conv .lvalue y _ _ _ =>
    if (namedConstantT s y).isSome then here x.node else read y
  | .conv .pointerToInt y _ _ _ =>
    -- (Of a pointer whose value is not known too: `(long)p`.)
    noEffect y
    match (addrSum s x memo).run' none with
    | some a => if let some u := a.ub then throw u else return (if a.isInt then some (.int a.off) else none)
    | none => do let _ ← anyVal s memo y; return none
  | .conv k y fc fa rp =>
    match ← anyVal s memo y with
    | some v => here ((lit y v).map (.conv k · fc fa rp) |>.getD x.node)
    | none =>
      if !(k matches .intPromotion | .usualArith | .cast | .assign | .toBool) then
        throw "a conversion that is not allowed in an arithmetic constant expression"
      if kind.isSome && !(k matches .toBool) && !y.ty.ty.isInteger && !isPtr y.ty.ty then
        throw "a floating value converted to an integer, which C does not define where it is out of range (6.3.1.4)"
      return none
  | .unary op k y =>
    match ← anyVal s memo y with
    | some v => here ((lit y v).map (.unary op k ·) |>.getD x.node)
    | none => if op matches .neg && signed then sum overflowWhy else return none
  | .logNot y =>
    match ← anyVal s memo y with
    | some v => here ((lit y v).map (.logNot ·) |>.getD x.node)
    | none => return none
  | .arith op k l r fa =>
    let vl ← anyVal s memo l
    let vr ← anyVal s memo r
    match vl, vr with
    | some a, some b => here ((do pure (ExprNode.arith op k (← lit l a) (← lit r b) fa)).getD x.node)
    | _, _ =>
    if !x.ty.ty.isInteger then return none
    let isInt (v : Option CVal) (c : Int) : Bool := match v with
      | some (.int i) => i == c
      | _ => false
    let width := (kind.map (t.intWidth ·)).getD 0
    let amount : Option Int := match vr with
      | some (.int i) => some i
      | _ => none
    -- (All ones in the type, `x | -1`.)
    let ones : Int := match kind with
      | some k => wrapTo t k (-1)
      | none => -1
    let isOnes (v : Option CVal) : Bool := match v, kind with
      | some (.int i), some k => wrapTo t k i == ones
      | _, _ => false
    -- (An operand not known compared with itself, `evalArith`, #638.)
    let same : Unit → Bool := fun _ => memo.same && vl.isNone && vr.isNone && sameFolded s memo false l r
    match op with
    | .mul =>
      if isInt vl 0 || isInt vr 0 then return some (.int 0)
      if !signed || isInt vl 1 || isInt vr 1 then return none
      sum overflowWhy
    | .add => if !signed || isInt vl 0 || isInt vr 0 then return none else sum overflowWhy
    | .sub =>
      if same () then return some (.int 0)
      if !signed || isInt vr 0 then return none else sum overflowWhy
    | .div | .rem =>
      if op matches .rem && isInt vr 1 then return some (.int 0)
      if (amount.any (· != 0)) && (!signed || amount != some (-1 : Int)) then return none
      sum "a division by a value that may be 0 (or -1), which C does not define (6.5.5p5)"
    | .shl | .shr =>
      if (amount.any fun n => 0 ≤ n && n < (width : Int)) && (op matches .shr || !signed) then return none
      sum "a shift C does not define for every value of its operands (6.5.7)"
    | .bitAnd => return (if isInt vl 0 || isInt vr 0 then some (.int 0) else none)
    | .bitOr => return (if isOnes vl || isOnes vr then some (.int ones) else none)
    | .bitXor => return (if same () then some (.int 0) else none)
  | .cmp op k l r fa =>
    let vl ← anyVal s memo l
    let vr ← anyVal s memo r
    match vl, vr with
    | some a, some b => here ((do pure (ExprNode.cmp op k (← lit l a) (← lit r b) fa)).getD x.node)
    | _, _ =>
      if (isPtr l.ty.ty || isPtr r.ty.ty) && !(op matches .eq | .ne) then
        sum "an ordered comparison of pointers that may not point into one object (6.5.8p5)"
      -- (Of an operand not known with itself, `evalArith`, #638.)
      else if memo.same && vl.isNone && vr.isNone &&
          ((l.ty.ty.isInteger && r.ty.ty.isInteger) || (isPtr l.ty.ty && isPtr r.ty.ty)) && sameFolded s memo false l r then
        return some (.int (if op matches .eq | .le | .ge then 1 else 0))
      else return none
  | .logAnd l r | .logOr l r =>
    let and := x.node matches .logAnd ..
    let vl ← anyVal s memo l
    -- (The right operand is not evaluated when the left decides.)
    if let some a := vl then
      if a.isZero == and then return some (.int (if and then 0 else 1))
    match vl, ← anyVal s memo r with
    | some _, some b => return some (.int (if b.isZero then 0 else 1))
    -- (A right operand that decides, `evalArith`, #638.)
    | none, some b =>
      return (if b.isZero == and && noFree r then some (.int (if and then 0 else 1)) else none)
    | _, _ => return none
  | .cond c a b =>
    let truth : Option Bool ← if isPtr c.ty.ty then do
        let _ ← anyVal s memo c
        pure (((ptrEval s c true memo).run' none).bind fun p => (ptrTruthE s p).toOption)
      else pure ((← anyVal s memo c).map (!·.isZero))
    match truth with
    | some v => anyVal s memo (if v then a else b)
    | none =>
      match ← anyVal s memo a, ← anyVal s memo b with
      | some va, some vb => return (if va.same vb && noFree a && noFree b then some va else none)
      | _, _ => return none
  | _ =>
    noEffect x
    match ((evalArith s x memo).run' none).run false with
    | .ok (_, true) => throw ovfWhy
    | .ok (v, false) => return some v
    | .error (.notConstant _ why) => sum why (checked := false)
    | .error (.divByZero _) => throw "division by zero in a constant expression"
    | .error (.unsupported _ _ msg) => throw msg

/-- The value before the conversion of the integer `x` that `ptrEval`
converts to a pointer (`IntPtrPart`), evaluated with `memo`. -/
partial def intPtrPart (s : State) (memo : IntPtrMemo) (x : AExpr) : IntPtrPart :=
  match (evalIntConst s x.toAstConst).run false with
  | .ok (v, ovf) => .int v ovf
  | .error _ => .sum ((addrSum s x memo).run none)

/-- `memo` with the part (`intPtrPart`) of every integer converted to a
pointer in `e`, innermost first, each computed, when it is first read,
with those nested in it: through the operands that the evaluators
evaluate. An integer already in `memo` has those nested in it there
too. -/
partial def intPtrMemo (s : State) (memo : IntPtrMemo) (e : AExpr) : IntPtrMemo :=
  (intPtrMemoS s memo e).1

/-- `intPtrMemo`, with whether `e` is made of the constructors that
`sameExprC` compares exactly (an integer kept with that, `IntPtrMemo`),
and whether it may not be a constant: it reads or designates an object, a
string literal or a label, or has a constructor `intPtrMemoN` does not
walk. Through the wrappers of one operand that the evaluators look
through (`Expr.node`: parentheses, `__extension__`, unary `+`, `__real__`
and `__imag__` as typing folded them, a compound literal at file scope).
With `memoNodes`, `IntPtrMemo.nodes` keeps the evaluations of each node
(`intPtrMemoKeep`; of a wrapper, not of what it wraps: the evaluators are
given the wrapper) made of such constructors that may not be a constant
(a constant is evaluated in one pass) and that is not `leafish`. -/
partial def intPtrMemoS (s : State) (memo : IntPtrMemo) (e : AExpr) (self : Bool := true) :
    IntPtrMemo × Bool × Bool :=
  -- (Of the expression a wrapper wraps, not kept itself: the evaluators
  -- are given the wrapper, `self`.)
  match e.ownNode with
  | .paren x _ | .extension x | .plus x | .realImag _ x | .staticCompoundLit x =>
    let r := intPtrMemoS s memo x false
    if self && memo.memoNodes then intPtrMemoKeep s e r else r
  | n =>
    let r := intPtrMemoN s memo n
    -- (Not kept if not made of such constructors, `intPtrMemoKeep`.)
    if self && memo.memoNodes then intPtrMemoKeep s e r else r

/-- `r` (`intPtrMemoS` after the operands of `e`), its memo with the
evaluations of `e` (`IntPtrMemo.nodes`) if it keeps them. -/
partial def intPtrMemoKeep (s : State) (e : AExpr) (r : IntPtrMemo × Bool × Bool) :
    IntPtrMemo × Bool × Bool :=
  let (m, simple, vary) := r
  if !(m.gnu && simple && vary) || leafish e then r else
  let nm : Thunk NodeMemo := Thunk.mk fun _ =>
    -- (Each made when first read.)
    let flags {α : Type} (f : IntPtrMemo → α) : Thunk (ByFlags (Thunk α)) := Thunk.mk fun _ =>
      { plain := Thunk.mk fun _ => f { m with same := false, trusted := false }
        same := Thunk.mk fun _ => f { m with same := true, trusted := false }
        trusted := Thunk.mk fun _ => f { m with same := false, trusted := true }
        both := Thunk.mk fun _ => f { m with same := true, trusted := true } }
    { arith := flags fun m' => ((evalArithCore s e m').run none).run false
      sum := flags fun m' => (addrSumCore s e m').run none
      any := flags fun m' => anyValCore s m' e
      ptrCond := Thunk.mk fun _ => hasPtrCondStep (ptrCondIn m) e
      floating := Thunk.mk fun _ => hasFloatingStep (floatingIn m) e
      effects := Thunk.mk fun _ => gccEffectsStep (effectsIn m) e }
  ({ m with nodes := m.nodes.alter e.span.packed fun l => some ((e, nm) :: l.getD []) }, simple, vary)

/-- `intPtrMemoS` of an expression of the node `n`: not made of the
constructors `sameExprC` compares exactly, and maybe not a constant, for
another constructor. (Its operands by `intPtrMemoS` and `intPtrMemoTwo`
called directly, and no `Option` made: a closure and an object at each
node, which cost time, #653.) -/
partial def intPtrMemoN (s : State) (memo : IntPtrMemo) (n : ExprNode) : IntPtrMemo × Bool × Bool :=
  match n with
  | .paren x _ => intPtrMemoS s memo x
  -- (A value as typing folded it, which the evaluators read, `Expr.node`,
  -- and its operand as written, not evaluated: a constant if its value
  -- is.)
  | .sizeofExpr o v | .alignofExpr o v | .folded o v =>
    let (m, x, _) := intPtrMemoS s memo o; let (m, y, w) := intPtrMemoS s m v; (m, x && y, w)
  | .conv .intToPointer x _ _ _ =>
    match memo.entry? x with
    -- (Of an integer already kept, may not be a constant.)
    | some (sx, _) => (memo, sx, true)
    | none =>
      let (memo, sx, vx) := intPtrMemoS s memo x
      (memo.insert x sx (Thunk.mk fun _ => intPtrPart s memo x), sx, vx)
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x => intPtrMemoS s memo x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b => intPtrMemoTwo s memo a b
  -- (Calls and assignments, compared exactly, `sameNodeC`, #650: not
  -- constants.)
  | .assign a b | .comma a b | .compoundAssign _ _ a b .. | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ => let (m, x, _) := intPtrMemoTwo s memo a b; (m, x, true)
  | .incDec _ _ l .. | .ptrIncDec _ _ l _ => let (m, x, _) := intPtrMemoS s memo l; (m, x, true)
  | .call f args _ _ =>
    let (m, x, _) := intPtrMemoS s memo f
    let (m, x) := args.foldl (fun (m, x) a => let (m, y, _) := intPtrMemoS s m a; (m, x && y)) (m, x)
    (m, x, true)
  | .cond c a b => let (m, x, v) := intPtrMemoTwo s memo c a; let (m, y, w) := intPtrMemoS s m b; (m, x && y, v || w)
  | .builtin _ args _ _ =>
    (args.foldl (fun (m, x, v) a => let (m, y, w) := intPtrMemoS s m a; (m, x && y, v || w)) (memo, true, false))
  | .stringLit _ | .var _ | .labelAddr .. => (memo, true, true)
  | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .sizeofType .. | .alignofType .. =>
    (memo, true, false)
  -- (Statement expressions, compound literals, `va_arg`, atomic
  -- operations and the operations of variably modified types, compared
  -- exactly, `sameNodeC`, #653: not constants. Their statements,
  -- initialisers and atomic operations are walked for whether they are
  -- made of such constructors, `intPtrMemoStmt`.)
  | .vaArg x | .vaListCopy x _ | .atomicLoad x .. | .vlaSizeof _ x => let (m, y, _) := intPtrMemoS s memo x; (m, y, true)
  | .atomicStore a b .. | .atomicExchange a b .. | .atomicRMW _ a b .. | .vmPtrIncDec _ _ a b
  | .vlaSizeofExpr a b _ | .vlaBoundExpr _ a b => let (m, x, _) := intPtrMemoTwo s memo a b; (m, x, true)
  | .atomicCompareExchange a b c .. | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .vmPtrCompoundAssign a b c _ =>
    let (m, x, _) := intPtrMemoTwo s memo a b; let (m, y, _) := intPtrMemoS s m c; (m, x && y, true)
  | .atomicFence _ | .atomicSignalFence _ => (memo, true, true)
  | .atomicOp a => let (m, x) := intPtrMemoAtomic s memo a; (m, x, true)
  -- (Its lowering, which holds the operands as written and is all
  -- `sameNodeC` compares: walking them as well would walk each twice, at
  -- each nested assignment, #653's review.)
  | .atomicCompound _ _ _ a => let (m, z) := intPtrMemoAtomic s memo a; (m, z, true)
  -- (The arguments as written, not evaluated, and the call, `folded`.)
  | .foldedArgs as v =>
    let (m, x) := intPtrMemoAll s memo as
    let (m, y, w) := intPtrMemoS s m v
    (m, x && y, w)
  -- (Of the other nodes `Expr.node` looks through, the value read, and
  -- the operands as written, not evaluated, as `folded`.)
  | .unevaluatedBounds bs v =>
    let (m, x) := intPtrMemoAll s memo (bs.map (·.2))
    let (m, y, w) := intPtrMemoS s m v
    (m, x && y, w)
  | .typesCompatible _ _ ab bb v =>
    let (m, x) := intPtrMemoAll s memo (ab.map (·.2) ++ bb.map (·.2))
    let (m, y, w) := intPtrMemoS s m v
    (m, x && y, w)
  | .offsetof _ _ is v =>
    let (m, x) := intPtrMemoAll s memo is
    let (m, y, w) := intPtrMemoS s m v
    (m, x && y, w)
  | .generic c v _ os _ =>
    let (m, x) := intPtrMemoAll s memo (#[c] ++ os)
    let (m, y, w) := intPtrMemoS s m v
    (m, x && y, w)
  | .calleeWrappers _ v => intPtrMemoS s memo v
  -- (What the evaluators read, `Expr.node`, is made of the arguments, as
  -- the lowering gives it, `Expr.builtinValue`: a constant if they are,
  -- for the lowering to one of them, `arg`.)
  | .builtinCall _ as us l =>
    let (m, x, v) := as.foldl (fun (m, x, v) a => let (m, y, w) := intPtrMemoS s m a; (m, x && y, v || w)) (memo, true, false)
    let (m, y) := intPtrMemoAll s m us
    match l with
    | .arg _ => (m, x && y, v)
    | .intConst _ | .floatConst _ => (m, x && y, false)
    | .atomic a => let (m, z) := intPtrMemoAtomic s m a; (m, x && y && z, true)
    | .sequencedArg .. | .libCall .. => (m, x && y, true)
  | .vmTypeName bs x =>
    let (m, y) := intPtrMemoStmts s memo bs
    let (m, z, _) := intPtrMemoS s m x
    (m, y && z, true)
  | .stmtExpr _ b v =>
    let (m, x) := intPtrMemoStmts s memo b
    let (m, y) := match v with
      | some v => let (m, y, _) := intPtrMemoS s m v; (m, y)
      | none => (m, true)
    (m, x && y, true)
  | .stmtExprValue x _ b =>
    let (m, y, _) := intPtrMemoS s memo x
    let (m, z) := intPtrMemoStmts s m b
    (m, y && z, true)
  | .compoundLit _ i _ => let (m, x) := intPtrMemoInit s memo i; (m, x, true)
  | _ => (memo, false, true)

/-- `intPtrMemoS` of `a`, then of `b`. -/
partial def intPtrMemoTwo (s : State) (memo : IntPtrMemo) (a b : AExpr) : IntPtrMemo × Bool × Bool :=
  let (m, x, v) := intPtrMemoS s memo a; let (m, y, w) := intPtrMemoS s m b; (m, x && y, v || w)

/-- `intPtrMemoS` of each expression of `as`, with whether all are made of
the constructors `sameExprC` compares exactly. -/
partial def intPtrMemoAll (s : State) (memo : IntPtrMemo) (as : Array AExpr) : IntPtrMemo × Bool :=
  as.foldl (fun (m, x) a => let (m, y, _) := intPtrMemoS s m a; (m, x && y)) (memo, true)

/-- `intPtrMemoS` of each expression of the atomic operation `a`, with
whether all are made of the constructors `sameExprC` compares exactly
(`sameAtomicC` compares every constructor of `a` exactly, #653). -/
partial def intPtrMemoAtomic (s : State) (memo : IntPtrMemo) (a : TypedSource.AtomicLowering) :
    IntPtrMemo × Bool :=
  let all := intPtrMemoAll s
  let ord (m : IntPtrMemo) : TypedSource.AtomicOrder → IntPtrMemo × Bool
    | .const _ => (m, true)
    | .runtime x => all m #[x]
  let and (p : IntPtrMemo × Bool) (f : IntPtrMemo → IntPtrMemo × Bool) : IntPtrMemo × Bool :=
    let (m, x) := p; let (m, y) := f m; (m, x && y)
  match a with
  | .native x => all memo #[x]
  | .libCall _ as => all memo as
  | .load _ p _ o _ => and (all memo #[p]) (ord · o)
  | .store _ p v _ o .. | .exchange _ p v _ o .. | .rmwLoop _ _ _ p v _ o .. => and (all memo #[p, v]) (ord · o)
  | .compareExchange _ p x d _ o o2 _ => and (and (all memo #[p, x, d]) (ord · o)) (ord · o2)
  | .syncCas x o n .. => all memo #[x, o, n]
  | .syncValLoop _ _ p d _ _ _ q => all memo #[p, d, q]
  | .unseq ops i => and (all memo (ops.map (·.1))) (intPtrMemoAtomic s · i)
  | .withPre p i => and (all memo #[p]) (intPtrMemoAtomic s · i)

/-- `intPtrMemoS` of each expression of the statements `bs` (of a
statement expression, which the evaluators do not take apart), with
whether they are made of the constructors `sameStmtC` and `sameExprC`
compare exactly (#653). -/
partial def intPtrMemoStmts (s : State) (memo : IntPtrMemo) (bs : Array TypedSource.Stmt) :
    IntPtrMemo × Bool :=
  bs.foldl (fun (m, x) b => let (m, y) := intPtrMemoStmt s m b; (m, x && y)) (memo, true)

/-- `intPtrMemoStmts` of one statement. -/
partial def intPtrMemoStmt (s : State) (memo : IntPtrMemo) (b : TypedSource.Stmt) : IntPtrMemo × Bool :=
  let all := intPtrMemoAll s
  let opt (m : IntPtrMemo) : Option AExpr → IntPtrMemo × Bool
    | some x => all m #[x]
    | none => (m, true)
  let and (p : IntPtrMemo × Bool) (f : IntPtrMemo → IntPtrMemo × Bool) : IntPtrMemo × Bool :=
    let (m, x) := p; let (m, y) := f m; (m, x && y)
  match b with
  | .expr x | .computedGoto x | .vlaAlloc _ x _ | .vlaBound _ x _ => all memo #[x]
  | .typeofOperand x v => all memo #[x, v]
  | .ret x => opt memo x
  | .init _ ss => intPtrMemoSteps s memo ss
  | .initObject _ _ i => intPtrMemoInit s memo i
  | .block _ bs | .seq bs => intPtrMemoStmts s memo bs
  | .ite c t e =>
    and (and (all memo #[c]) (intPtrMemoStmt s · t)) fun m => match e with
      | some e => intPtrMemoStmt s m e
      | none => (m, true)
  | .while c t | .doWhile t c | .switch c t => and (all memo #[c]) (intPtrMemoStmt s · t)
  | .for c st t _ => and (and (opt memo c) (opt · st)) (intPtrMemoStmt s · t)
  | .case _ _ t | .default t | .label _ t => intPtrMemoStmt s memo t
  | .asm _ os is => and (all memo os) (all · is)
  | .declare _ | .goto _ | .break | .continue | .null | .vlaObject .. | .vmStatic .. | .typedef ..
  | .pragma _ => (memo, true)

/-- `intPtrMemoStmts` of the steps of an initialisation. -/
partial def intPtrMemoSteps (s : State) (memo : IntPtrMemo) (ss : Array InitStep) : IntPtrMemo × Bool :=
  intPtrMemoAll s memo (ss.filterMap fun | .store _ v => some v | _ => none)

/-- `intPtrMemoStmts` of an initialiser as written (`sameInitC`): not
made of such constructors if it has a folded scalar (`Init.scalar`). -/
partial def intPtrMemoInit (s : State) (memo : IntPtrMemo) (i : TypedSource.Init) : IntPtrMemo × Bool :=
  let all := intPtrMemoAll s
  match i with
  | .none | .empty .. => (memo, true)
  | .expr x _ | .rangeValue _ x _ | .string x _ _ => all memo #[x]
  | .scalar .. => (memo, false)
  | .compound _ _ _ i => intPtrMemoInit s memo i
  | .steps ss => intPtrMemoSteps s memo ss
  | .list is _ _ =>
    is.foldl (fun (m, x) (.mk ds _ i _ _ _) =>
      let (m, y) := ds.foldl (fun (m, y) d => match d with
        | .member .. => (m, y)
        | .index x _ _ => let (m, z) := all m #[x]; (m, y && z)
        | .range a b .. => let (m, z) := all m #[a, b]; (m, y && z)) (m, x)
      let (m, z) := intPtrMemoInit s m i
      (m, y && z)) (memo, true)
end

/-- `evalArith` without the free-operation record. -/
def evalArithV (s : State) (e : AExpr) : CEval CVal := (evalArith s e).run' none

/-- `evalArith`, with the first free floating operation it evaluates. -/
def evalArithF (s : State) (e : AExpr) (memo : IntPtrMemo := {}) : CEval (CVal × Option SrcPos) :=
  (evalArith s e memo).run none

/-- The address designated by a static lvalue. -/
def lvalueAddr (s : State) (e : AExpr) : Option (String × Int) :=
  ((lvalP s e false).run' none).map fun l => (l.sym, l.off)

/-- `ptrEval` of `e`, with the first free floating operation of the
conditions it evaluates. -/
def ptrEvalF (s : State) (e : AExpr) (bounds : Bool := true) (memo : IntPtrMemo := {}) :
    Option (PVal × Option SrcPos) :=
  (ptrEval s e bounds memo).run none

/-- The value of an address constant or integer-valued pointer constant. -/
def ptrConst (s : State) (e : AExpr) : Option PtrConst := ((ptrEval s e false).run' none).map (·.val)

/-- `ptrConst`, with the first free floating operation of the conditions it
evaluates. -/
def ptrConstF (s : State) (e : AExpr) : Option (PtrConst × Option SrcPos) :=
  (ptrEvalF s e false).map fun (p, f) => (p.val, f)

/-! ## Static initialisers -/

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
that reads no object (`Check.asmSymbolicImm`). A constant condition stays
in its conditional (below), as a static initialiser keeps it (#367); with
`keepConds` false (an `asm` immediate, whose place GCC chooses from the
selected arm alone, `Expr.plainAddress`), a pointer condition is folded to
1 or 0 too, and a conditional whose selected arm has its type is that
arm. -/
partial def foldPtrConds (s : State) (e : AExpr) (keepConds : Bool := true)
    (memo : IntPtrMemo := intPtrMemo s {} e) : AExpr :=
  (foldPtrCondsV e keepConds).1
where
  /-- `foldPtrConds`, with the evaluation of `e` as it is (not folded),
  `(ptrEval s e).run' none`, as a thunk: the truth of a pointer condition
  is that of its evaluation, which is computed from those of its operands,
  so that each node of a pointer constant is evaluated once however deep
  its conditions nest in the conditions of others (`((&g ? &g : 0) ? &g :
  0) ? &g : 0`, #396), not once for each conditional it is under. An
  evaluation that is not a step of its operands' (`lvalP` of a symbol, an
  integer converted to a pointer) is `ptrEval`'s own. -/
  foldPtrCondsV (e : AExpr) (keepConds : Bool) : AExpr × Thunk (Option PVal) :=
    let re (n : ExprNode) : AExpr := .mk n e.ty e.cat e.loc e.span
    let int (x : AExpr) : AExpr := match (evalIntConst s x.toAstConst).run false with
      | .ok (v, _) => .mk (.intConst v) x.ty.unqual .rvalue x.loc x.span
      | .error _ => x
    -- (An index, folded as `ptrEval` folds it, `indexValue`.)
    let index (x : AExpr) : AExpr := match indexValue s memo x with
      | some (v, _) => .mk (.intConst v) x.ty.unqual .rvalue x.loc x.span
      | none => x
    -- `ptrEval` of `e`, when needed.
    let own : Thunk (Option PVal) := Thunk.mk fun _ => (ptrEval s e true memo).run' none
    match e.node with
    -- Through the lvalue whose address it is (`&(c ? a : b)[1]`).
    | .conv .arrayDecay x _ _ _ =>
      let (x', l) := foldLvalueV x keepConds
      (re (.conv .arrayDecay x' false false []), l.map (·.map (·.decayP)))
    | .conv .functionDecay x _ _ _ =>
      let (x', l) := foldLvalueV x keepConds
      (re (.conv .functionDecay x' false false []), l.map (·.map (·.decayP)))
    | .addrOf x =>
      match x.node with
      -- (`&*q` is `q`, as `ptrEval` has it.)
      | .deref q sb =>
        let (q', pq) := foldPtrCondsV q keepConds
        (re (.addrOf (.mk (.deref q' sb) x.ty x.cat x.loc x.span)), pq)
      | _ =>
        let (x', l) := foldLvalueV x keepConds
        (re (.addrOf x'), l.map (·.map (·.addrP)))
    | .conv .intToPointer x c fa rp =>
      match (evalIntConst s x.toAstConst).run false with
      | .ok _ => (re (.conv .intToPointer (int x) c fa rp), own)
      | .error _ =>
        -- An address converted to an integer and back: the pointer
        -- constant of that address (`addrSum`, `AddrSum.ptrExpr`), its
        -- witness and conditions folded (`addrSumV`), and the evaluation
        -- of `e` from the sum's (`intToPtrStep`, as `ptrEval`).
        let a? := (addrSumV x keepConds).map (·.toPtrWidth (8 * s.target.pointer.size))
        let pv : Thunk (Option PVal) := Thunk.mk fun _ => a?.bind (intToPtrStep s true)
        match a? with
        | some a =>
          -- (Not an integer of another width than a pointer's, #631.)
          if a.bits.isSome || !a.exts.isEmpty then (e, pv) else
          match a.terms with
          -- An integer (`intToPtrStep`): that integer constant converted
          -- to a pointer, its conditions not kept, as for any arithmetic
          -- operand of `intToPointer` (#629).
          | [] => (re (.conv .intToPointer (a.lit x) c fa rp), pv)
          | [(key, 1, _)] =>
            match a.ptrExpr s key (a.signedOff s.target) e.loc e.span (index := int) with
            | some q =>
              -- (In a static initialiser, with the conversions it stands
              -- for, #451.)
              let q := if keepConds then a.keepConds id q else q
              (re (.conv .pointerToPointer q c false (if keepConds then a.replaced key else [])), pv)
            | none => (e, pv)
          | _ => (e, pv)
        | none => (e, pv)
    | .conv .lvalue x _ _ _ =>
      match namedConstantT s x with
      | some (.scalar v) => foldPtrCondsV (.ofAst v) keepConds
      | some .zero =>
        (re (.conv .nullToPointer (.mk (.intConst 0) (.ofType (.int .int)) .rvalue e.loc e.span) false false []), own)
      | _ => (e, own)
    -- A `nullptr_t` value converted to a pointer (C23 6.3.2.4): its operand
    -- folded as a pointer constant (`(int *)(1 ? nullptr : n)` keeps the
    -- conditional, without the arm not evaluated); one that is not constant
    -- (a `nullptr_t` object read, `(int *)n`, which GCC accepts, every such
    -- value being null) is that value, `intConst 0` of type `nullptr_t`.
    | .conv .nullToPointer x c fa rp =>
      if x.ty.ty matches .nullptr then
        let x' := foldPtrConds s x keepConds memo
        let x' := if ((ptrEval s x' true memo).run' none).isSome then x'
          else .mk (.intConst 0) x.ty.unqual .rvalue x.loc x.span
        (re (.conv .nullToPointer x' c fa rp), own)
      else (e, own)
    | .conv k x c _ rp =>
      if k matches .pointerToPointer || (k matches .cast && e.ty.ty.isPointer) then
        let (x', p) := foldPtrCondsV x keepConds
        (re (.conv k x' c false (if keepConds then rp else [])), p.map (·.map (ptrConvStep s true e x)))
      else (e, own)
    | .ptrAdd p i sz sub =>
      let (p', pv) := foldPtrCondsV p keepConds
      (re (.ptrAdd p' (index i) sz sub), pv.map (·.bind (ptrAddStep s · i sz sub (indexValue s memo i))))
    | .cond c a b =>
      -- A constant condition: the conditional stays, with its condition
      -- (evaluated, 6.5.15p4) and the selected arm, and a null pointer of
      -- its type for the other arm, which is not evaluated (it need not be
      -- constant, nor refer to no automatic object: `1 ? &g : p`). A
      -- pointer condition is kept as the pointer constant it is, its own
      -- conditions folded (`&f ? f : 0`, `(F)1 ? f : 0`: a consumer walking
      -- the initialiser sees it, #367); an arithmetic one, as the integer
      -- constant 1 or 0 (its value: arithmetic in a static initialiser is
      -- folded, `1.0i ? &a : &b`).
      let ptrC := c.ty.ty.isPointer || c.ty.ty matches .nullptr
      -- The condition folded (a pointer one that is kept; another is folded
      -- only when its truth is not known), and its truth, with whether an
      -- integer on its path overflowed (`ptrEval`'s). Without `keepConds`
      -- a known condition is dropped, so it is only evaluated, once, its
      -- conditions not folded.
      let ptrTruthOvf (v : PVal) : Option (Bool × Bool) := (ptrTruthE s v).toOption.map (·, v.ovf)
      let (cF, truth) : Option AExpr × Option (Bool × Bool) :=
        if ptrC && keepConds then
          let (c', pc) := foldPtrCondsV c keepConds
          (some c', pc.get.bind ptrTruthOvf)
        else if ptrC then (none, ((ptrEval s c true memo).run' none).bind ptrTruthOvf)
        else match ((evalArith s c memo).run' none).run false with
          | .ok (v, ovf) => (none, some (!v.isZero, ovf))
          | .error _ => (none, none)
      let cFold : Unit → AExpr := fun _ => cF.getD (foldPtrConds s c keepConds memo)
      match truth with
      | some (t, o) =>
        let (sel, dead) := if t then (a, b) else (b, a)
        let (sel, ps) := foldPtrCondsV sel keepConds
        let v := ps.map (·.map fun p => { p with ovf := p.ovf || o })
        let zero : AExpr := .mk (.intConst 0) (.ofType (.int .int)) .rvalue dead.loc dead.span
        let null : AExpr := if dead.ty.ty matches .nullptr then .mk (.intConst 0) dead.ty .rvalue dead.loc dead.span
          else .mk (.conv .nullToPointer zero false false []) dead.ty .rvalue dead.loc dead.span
        if !keepConds && sel.ty.ty == e.ty.ty then (sel, v) else
        let c' : AExpr := if ptrC && keepConds then cFold ()
          else .mk (.intConst (if t then 1 else 0)) (.ofType (.int .int)) .rvalue c.loc c.span
        (re (if t then .cond c' sel null else .cond c' null sel), v)
      | none =>
        -- (Arms that are the same pointer constant: that arm, folded, the
        -- condition not kept, as `ptrEqualArms` has it, #631; each arm
        -- folded and evaluated once, so that a chain of conditionals in
        -- the arms is evaluated once per level, #638.)
        let (a', pa) := foldPtrCondsV a keepConds
        let (b', pb) := foldPtrCondsV b keepConds
        if armsEqual s memo e c a b pa pb then (a', pa) else
        (re (.cond (cFold ()) a' b'), Thunk.pure none)
    | _ => (e, own)
  /-- The lvalue `x` (`lvalueAddr`) with the conditions of the pointer
  constants it is reached through folded, and `(lvalP s x).run' none` (as
  `foldPtrCondsV`). -/
  foldLvalueV (x : AExpr) (keepConds : Bool) : AExpr × Thunk (Option LVal) :=
    let re (n : ExprNode) : AExpr := .mk n x.ty x.cat x.loc x.span
    match x.node with
    | .member y c i =>
      let (y', l) := foldLvalueV y keepConds
      (re (.member y' c i), l.map (·.map (lvalMember s · c i)))
    | .deref p sb =>
      let (p', pv) := foldPtrCondsV p keepConds
      (re (.deref p' sb), pv.map (·.bind (lvalDeref s x ·)))
    | _ => (x, Thunk.mk fun _ => (lvalP s x true memo).run' none)
  /-- `(addrSum s x).run' none`, with the witnesses and the pointer
  conditions it keeps folded (`AddrSum.wits`, `AddrSum.conds`): each
  such pointer constant folded and evaluated once (`foldPtrCondsV`, whose
  evaluation is `ptrEval`'s), as the address it is converted back to is
  (`((int *)(long)((int *)(long)&g ? &g : 0) ? &g : 0)`, #406), not
  evaluated by `addrSum` and then folded. What it does not keep (the
  operands of a difference, the operands of `!`, `&&` and `||`, and a
  condition that is not a pointer) is evaluated as `addrSum` evaluates
  it. -/
  addrSumV (x : AExpr) (keepConds : Bool) : Option AddrSum :=
    (addrSumWith s { arith := fun x => evalArith s x memo, ptr := (ptrV · keepConds), cond := (condV · keepConds),
                     ptrVal := fun a => ptrEval s a true memo,
                     truth := fun x => truthP s x memo, gnu := memo.gnu, defined := anyValueWhy s memo,
                     sameExpr := fun a b => memo.same && sameFolded s memo true a b } x).run' none
  /-- `ptrEval s a` (`addrSum`'s), with `a` folded. -/
  ptrV (a : AExpr) (keepConds : Bool) : PEval (PVal × AExpr) :=
    let (a', pa) := foldPtrCondsV a keepConds
    match pa.get with
    | some p => pure (p, a')
    | none => failure
  /-- `truthP s c` (`addrSum`'s), with `c` folded if it is a pointer (the
  condition kept, `AddrSum.conds`). -/
  condV (c : AExpr) (keepConds : Bool) : PEval ((Bool × Bool) × AExpr) := do
    if c.ty.ty.isPointer || c.ty.ty matches .nullptr then
      let (c', pc) := foldPtrCondsV c keepConds
      let some p := pc.get | failure
      match ptrTruthE s p with
      | .ok v => pure ((v, p.ovf), c')
      | .error _ => failure
    else return ((← truthP s c memo), c)

/-- The truth value of a pointer constant converted to `_Bool` that a
`_Bool` object, element or bit-field keeps (`ptrTruthKept`): 0 for a null
(or zero-valued) pointer, 1 for any other value or an address, unless the
address may be null (that of an undefined weak symbol). -/
def ptrTruth (s : State) (x : AExpr) : Option (Nat × Option SrcPos) :=
  match ptrConstF s x with
  | some (v, free) =>
    match ptrTruthKept s v with
    | .ok b => some (if b then 1 else 0, free)
    | .error _ => none
  | none => none

/-- The value of a folded static initialiser that is a pointer constant
converted to `_Bool` (`staticScalar`). -/
def boolInitValue (s : State) (e : AExpr) : Option Nat :=
  match e.node with
  | .conv .toBool x _ _ _ => (ptrTruth s x).map (·.1)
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
  -- (The integers converted to pointers in `e`, evaluated once for the
  -- evaluations below, `IntPtrMemo`.)
  -- (And, in one large enough to need them, the evaluations of each node,
  -- `IntPtrMemo.nodes`, #648: with a part of more than 32 nodes, or a fold
  -- whose checks walk the parts, `partUpTo`, #650.)
  let memoNodes := sizeUpTo e 32 > 32 && partUpTo e 32 32 > 32
  let memo := intPtrMemo s { gnu := true, memoNodes } e
  -- A pointer constant converted to `_Bool` keeps its operand (as one
  -- converted to an integer does), with the conditions on its path folded
  -- (`foldPtrConds`); its value is 0 or 1 (`ptrTruth`).
  -- The overflow of an integer on the path of a pointer constant
  -- (`PVal.ovf`), flagged as in arithmetic.
  let noteOvf (p : PVal) : StaticM Unit :=
    if p.ovf then modify fun (o, f) => (o.push e.loc, f) else pure ()
  if let .conv .toBool x c _ _ := e.node then
    if ty.ty == .int .bool && (x.ty.ty.isPointer || x.ty.ty matches .nullptr) then
      match ptrEvalF s x false memo with
      | some (pv, free) =>
        if let .error why := ptrTruthKept s pv.val then
          throw (e.loc, "init.not-constant", s!"initializer element is not constant: {why}")
        -- (Not an integer round trip at an offset, which GCC refuses as
        -- not computable at load time.)
        if pv.rt then
          throw (e.loc, "init.not-constant", s!"initializer element is not constant: {roundTripWhy}")
        noteOvf pv
        noteStaticFree free
        return mk (.conv .toBool (foldPtrConds s x true memo) c false [])
      | none => throw (e.loc, "init.not-constant",
          "initializer element is not constant: a pointer that is not an address constant")
  if t.ty.nonAtomic.isArithmetic then
    match (evalArithF s e memo).run false with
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
      if let .conv .pointerToInt a c _ _ := e.node then
        let pa := ptrEvalF s a true memo
        if (typeLayout s t.ty.nonAtomic).map (·.size) == some s.target.pointer.size then
          if let some (pv, free) := pa then
            noteOvf pv
            noteStaticFree free
            return mk (.conv .pointerToInt (foldPtrConds s a true memo) c false [])
        -- An integer-valued pointer constant (`(int)(void *)0`, or the
        -- implicit conversion `-fpermissive` allows): its bits, converted
        -- to the integer type as GCC does, sign-extended to a wider one
        -- (`(__int128)(void *)-1` is -1) on both targets.
        if let some (pv, free) := pa then
          if let (.int v, some k) := (pv.val, intKindOf? s ty.ty) then
            -- (From arithmetic C defines: `PVal.ub`, #334.)
            if let some why := pv.ub then
              throw (e.loc, "init.not-constant", s!"initializer element is not constant: {why}")
            noteOvf pv
            noteStaticFree free
            let w := 8 * s.target.pointer.size
            let sv : Int := if v ≥ 2 ^ (w - 1) then v - (2 ^ w : Nat) else v
            return mk (.intConst (wrapTo s.target k sv))
      -- An integer computed from addresses (`(long)(unsigned long)&x`,
      -- `(unsigned long)&x + 3`, `(unsigned long)&a[3] - (unsigned
      -- long)a`), as GCC folds it: an integer, or an address plus an
      -- offset in an integer of pointer width, `pointerToInt` of that
      -- pointer constant.
      if let .conv k x fc fa rp := e.node then
        if intKindOf? s ty.ty |>.isNone then
          if let some (a, free) := (addrSum s x memo).run none then
            if a.isInt && a.ub.isNone then
              if let .ok ((.flt v, free'), ovf) := (evalArithF s (mk (.conv k (a.lit x) fc fa rp)) memo).run false then
                if a.ovf || ovf then modify fun (o, f) => (o.push e.loc, f)
                noteStaticFree (free <|> free')
                return mk (.floatConst v)
      if let some (a, free) := (addrSum s e memo).run none then
        -- (A sum with extensions, of an integer wider than a pointer, is
        -- not a constant, #631.)
        match (if a.exts.isEmpty then a.terms else [(("", none), 0, [])]), intKindOf? s ty.ty with
        | [], some k =>
          -- (An integer from addresses C defines: `AddrSum.ub`.)
          if let some why := a.ub then
            throw (p, "init.not-constant", s!"initializer element is not constant: {why}")
          if a.ovf then modify fun (o, f) => (o.push e.loc, f)
          noteStaticFree free
          return mk (.intConst (wrapTo s.target k a.off))
        | [(key, 1, _)], some _ =>
          if a.bits.isNone && a.exts.isEmpty && (typeLayout s ty.ty).map (·.size) == some s.target.pointer.size then
            if let some q := a.ptrExpr s key (a.signedOff s.target) e.loc e.span then
              if a.ovf then modify fun (o, f) => (o.push e.loc, f)
              noteStaticFree free
              return mk (.conv .pointerToInt (a.keepConds (foldPtrConds s · true memo) (foldPtrConds s q true memo)) true false [])
        | _, _ => pure ()
      throw (p, "init.not-constant", s!"initializer element is not constant: {why}")
    | .error (.divByZero p) => throw (p, "init.not-constant", "division by zero in a constant expression")
  else if t.ty.nonAtomic.isPointer || t.ty.nonAtomic matches .nullptr then
    match ptrEvalF s e false memo with
    | some (pv, free) => noteOvf pv; noteStaticFree free; return foldPtrConds s e true memo
    | none => throw (e.loc, "init.not-constant", "initializer element is not constant")
  else
    throw (e.loc, "init.not-constant", "initializer element is not a constant")

/-- The pointer constant an object's bytes hold for the folded scalar `v`
(`TypedSource.StaticInit.scalar`): that of the operand of a conversion to
`_Bool` or of a pointer to an integer, or of `v` itself; `none` for an
arithmetic constant. -/
def storedPointer (s : State) (v : Ast.Expr) : Option PtrConst :=
  match v.node with
  | .intConst _ | .floatConst _ | .complexConst .. => none
  | .conv .toBool x _ _ _ | .conv .pointerToInt x _ _ _ => ptrConst s (.ofAst x)
  | _ => ptrConst s (.ofAst v)

/-- The folded scalar `v` (of the initialiser `e`) of a bit-field with the
layout `bf` and the type `t`: an integer constant, or for a `_Bool` one a
pointer constant converted to `_Bool`, as it is; an integer-valued pointer
converted to an integer (`(unsigned long)(void *)5`), its value as an
integer constant of the bit-field's type, as for an object (GCC stores its
low bits). An address converted to an integer (`pointerToInt`) is kept
when the bit-field is as wide as a pointer and aligned as one (`struct {
unsigned long b : 64; } s = { (unsigned long)&x };`), as GCC stores it,
with a relocation; GCC refuses one in a narrower bit-field, as not
computable at load time, and in one not aligned as a pointer (in a packed
structure), as an invalid initial value. -/
def staticBitField (s : State) (t : QualType) (bf : Ast.BitFieldLayout) (e : AExpr) (v : Ast.Expr) :
    StaticM Ast.Expr :=
  match v.node with
  | .intConst _ | .conv .toBool .. => pure v
  | _ =>
    match storedPointer s v, intKindOf? s t.ty.nonAtomic with
    | some (.int n), some k => do
      -- Its value replaces the pointer, so it must be computed as C
      -- defines (`PVal.ub`, as `staticScalar` checks a narrower object).
      -- (Of the pointer as written, `e`'s operand: its folded form `v`
      -- may have replaced arithmetic by its value, `(void *)((long)(a + 5)
      -- - (long)(a + 5))` by `(void *)0`, #629.)
      let x : AExpr := match e.node, v.node with
        | .conv .pointerToInt x _ _ _, _ => x
        | _, .conv .pointerToInt x _ _ _ => .ofAst x
        | _, _ => .ofAst v
      if let some why := ((ptrEval s x).run' none).bind (·.ub) then
        throw (e.loc, "init.not-constant", s!"initializer element is not constant: {why}")
      let w := 8 * s.target.pointer.size
      let sv : Int := if n ≥ 2 ^ (w - 1) then n - (2 ^ w : Nat) else n
      pure (.mk (.intConst (wrapTo s.target k sv)) v.ty v.cat v.loc)
    | some (.int _), none | none, _ =>
      throw (e.loc, "init.not-constant", "initializer element is not constant")
    | some _, _ =>
      if bf.width != 8 * s.target.pointer.size then
        throw (e.loc, "init.not-constant", "initializer element is not computable at load time")
      else if (8 * bf.unitOffset + bf.bitPos) % (8 * s.target.pointer.align) != 0 then
        throw (e.loc, "init.not-constant",
          "initializer element is an address, which a bit-field not aligned as a pointer cannot hold")
      else pure v

/-- Type a resolved initialiser of an object of type `t` with static
storage as written (`TypedSource.StaticInit`), folding every scalar
(`staticScalar`, and `staticBitField` for a bit-field, whose layout is
`bf?`): the value of each, from which lowering makes the
object's initialiser (`TypedSource.StaticObjInit.lower`). -/
partial def staticTypedAt (s : State) (t : QualType) (bf? : Option Ast.BitFieldLayout) :
    ITree → StaticM TypedSource.StaticInit
  | .none | .empty _ => return .zero
  | .expr e _ _ =>
    match t.ty.nonAtomic with
    | .composite _ | .array .. => throw (e.loc, "init.not-constant", "initializer element is not constant")
    | _ => do
      let v := (← staticScalar s t e).toAst s.lowerCtx
      let v ← match bf? with
        | some bf => staticBitField s t bf e v
        | none => pure v
      return .scalar e v (storedPointer s v)
  | .string units _ => return .string units
  | .arr entries =>
    match arrayElem t with
    | some (et, _) => return .array (← entries.mapM fun (lo, hi, sub) => return (lo, hi, ← staticTypedAt s et none sub))
    | none => return .zero
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      return .struct (← (members.zip ms).mapM fun (m, mem) => staticTypedAt s mem.type mem.bitField m)
    | _ => return .zero
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => return .union idx (← staticTypedAt s mem.type mem.bitField v)
      | none => return .zero
    | _ => return .zero

/-- `staticTypedAt` of an object (not a bit-field). -/
def staticTyped (s : State) (t : QualType) (tree : ITree) : StaticM TypedSource.StaticInit :=
  staticTypedAt s t none tree

/-- The scalar `e` (of key `k`) that initialises a subobject of type `t`
(a bit-field of the layout `bf?`) of an object with static storage, folded
(`TypedSource.Init.scalar`), with `staticTypedAt`'s diagnostics. -/
def staticScalarInit (s : State) (t : QualType) (bf? : Option Ast.BitFieldLayout) (e : AExpr) (k : Nat) :
    StaticM TypedSource.Init :=
  match t.ty.nonAtomic with
  | .composite _ | .array .. => throw (e.loc, "init.not-constant", "initializer element is not constant")
  | _ => do
    let v := (← staticScalar s t e).toAst s.lowerCtx
    let v ← match bf? with
      | some bf => staticBitField s t bf e v
      | none => pure v
    return .scalar e v (storedPointer s v) k

/-- The scalars of a resolved initialiser folded (`TypedSource.Init.scalar`,
by key, from `k0`, into `vals`), as `staticTypedAt` folds them, in its
order, with its diagnostics: what an initialiser as written records of
them (`staticWritten`). -/
partial def staticValuesAt (s : State) (k0 : Nat) (t : QualType) (bf? : Option Ast.BitFieldLayout)
    (vals : Array TypedSource.Init) : ITree → StaticM (Array TypedSource.Init)
  | .none | .empty _ | .string .. => return vals
  | .expr e _ k => return vals.set! (k - k0) (← staticScalarInit s t bf? e k)
  | .arr entries =>
    match arrayElem t with
    | some (et, _) => entries.foldlM (init := vals) fun vals (_, _, sub) => staticValuesAt s k0 et none vals sub
    | none => return vals
  | .struct members =>
    match t.ty.nonAtomic with
    | .composite c =>
      let ms := (s.composites[c]?.map (·.members)).getD #[]
      (members.zip ms).foldlM (init := vals) fun vals (m, mem) => staticValuesAt s k0 mem.type mem.bitField vals m
    | _ => return vals
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match s.composites[c]?.bind (·.members[idx]?) with
      | some mem => staticValuesAt s k0 mem.type mem.bitField vals v
      | none => return vals
    | _ => return vals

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

/-- The compound literal at the base of `x`, an lvalue made of member
accesses and subscripts of it: the reads into which `splitLiteralRead?`
(in `Body.lean`) splits the read of a literal (`TypedSource.literalReadAst?`
after lowering). -/
partial def literalBase? (x : AExpr) : Option String :=
  match x.node with
  | .compoundLit n _ _ => some n
  -- (The literal lowering makes of it.)
  | .vaListCopy _ d => some d.name
  | .member y _ _ | .bitField y _ _ | .paren y _ => literalBase? y
  | .deref p true =>
    match p.node with
    | .ptrAdd q _ _ _ =>
      match q.node with
      | .conv .arrayDecay y _ _ _ => literalBase? y
      | _ => none
    | _ => none
  | _ => none

/-- The compound literal that `e` reads a part of, or the whole of
(`literalBase?`). -/
def literalRead? (e : AExpr) : Option String :=
  match e.node with
  | .conv .lvalue x _ _ _ => literalBase? x
  | _ => none

/-- The compound literals that the tree's expressions read (`literalRead?`). -/
partial def ITree.literalsRead : ITree → Array String
  | .expr e _ _ => (literalRead? e).toArray
  | .arr es => es.foldl (fun acc (_, _, x) => acc ++ x.literalsRead) #[]
  | .struct es => es.foldl (fun acc x => acc ++ x.literalsRead) #[]
  | .uni _ t => t.literalsRead
  | _ => #[]

/-- Whether every expression of the tree reads a compound literal
(`literalRead?`). -/
partial def ITree.onlyLiteralReads : ITree → Bool
  | .expr e _ _ => (literalRead? e).isSome
  | .arr es => es.all (·.2.2.onlyLiteralReads)
  | .struct es => es.all (·.onlyLiteralReads)
  | .uni _ t => t.onlyLiteralReads
  | _ => true

/-- Whether any expression in a tree may have side effects. -/
partial def ITree.anySideEffects : ITree → Bool
  | .expr e _ _ => hasSideEffects e
  | .arr es => es.any (·.2.2.anySideEffects)
  | .struct es => es.any (·.anySideEffects)
  | .uni _ t => t.anySideEffects
  | _ => false

/-- The most elements an initialised array may have
(`TypedSource.maxInitElements`). -/
def maxInitElements : Nat := TypedSource.maxInitElements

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
  -- (Past the last range, the common case, without the search.)
  if let some (_, hi, _) := es.back? then
    if hi < lo then return es.size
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
    -- (A designator into empty braces initialises the rest implicitly:
    -- the braces are replaced, as the initialisers `gone` reports.)
    let emptied := if let .empty _ := tree then #[tree] else #[]
    let tree := if tree.isNone || !emptied.isEmpty then emptyTree s t else tree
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
    let (tree, lost, gone) ← match tree, aggKind s t with
      | .arr es, _ =>
        let (es', lost, gone) ← updateRange es i hi fun x => x.setAt s ct rest v
        pure (.arr es', lost, gone)
      | .struct es, _ =>
        let (c, lost, gone) ← es[i]!.setAt s ct rest v
        pure (.struct (es.set! i c), lost, gone)
      | .uni j cur, _ =>
        if j == i then
          let (c, lost, gone) ← cur.setAt s ct rest v
          pure (.uni i c, lost, gone)
        else
          let (c, _) ← ITree.none.setAt s ct rest v
          pure (.uni i c, cur.anySideEffects, #[cur])
      | .none, some (.union ..) =>
        let (c, lost, gone) ← ITree.none.setAt s ct rest v
        pure (.uni i c, lost, gone)
      | _, _ =>
        throw "a designator into a subobject that was initialised as a whole is not supported"
    return (tree, lost, if emptied.isEmpty then gone else emptied ++ gone)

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

/-! ## Initialisers as written -/

/-- What typing records while it types an initialiser, for its form as
written (`TypedSource.Init`): the keys its explicit initialisers take,
from `k0` to before `k1` (`State.initKey`), and whether a later one
replaced an earlier one (`State.initOverrides`), without which no item is
overridden. -/
structure InitMarks where
  k0 : Nat
  k1 : Nat
  overrides : Bool
  /-- Whether each item of its lists initialises a subobject after the
  previous item's (`State.initDisorder`). -/
  ordered : Bool := false
  /-- Whether it names no symbol (`State.initSymbols`). -/
  symbolFree : Bool := false

/-- Whether the subobject at `q` is after the one at `p`, in layout order,
neither containing the other. -/
def pathAfter : List (Nat × Nat) → List (Nat × Nat) → Bool
  | (plo, phi) :: ps, (qlo, qhi) :: qs =>
    if qlo > phi then true else if qlo == plo && qhi == phi then pathAfter ps qs else false
  | _, _ => false

/-- `live` with the keys of the explicit initialisers of a resolved tree
(from `k0`) set: those of the initialiser as written that later ones do
not override entirely (`TypedSource.Init.markOverridden`). -/
partial def ITree.liveKeys (k0 : Nat) (live : Array Bool) : ITree → Array Bool
  | .none => live
  | .empty k | .expr _ _ k | .string _ k => live.set! (k - k0) true
  | .arr es => es.foldl (fun live (_, _, x) => x.liveKeys k0 live) live
  | .struct ms => ms.foldl (fun live x => x.liveKeys k0 live) live
  | .uni _ x => x.liveKeys k0 live

/-- The initialiser as written `w` of a resolved tree `t`, with the items
that later ones override entirely marked (`InitItem.overridden`). -/
def markWritten (m : InitMarks) (t : ITree) (w : TypedSource.Init) : TypedSource.Init :=
  if !m.overrides then w else
  let live := t.liveKeys m.k0 (Array.replicate (m.k1 - m.k0) false)
  (w.markOverridden fun k => live[k - m.k0]?.getD false).1

/-- `vals` with each scalar of a resolved static initialiser `t` folded
(`TypedSource.Init.scalar`, by key, from `k0`), from its typed form `si`
(`staticTyped`). -/
partial def ITree.scalarValues (k0 : Nat) (vals : Array TypedSource.Init) :
    ITree → TypedSource.StaticInit → Array TypedSource.Init
  | .expr _ _ k, .scalar e v p => vals.set! (k - k0) (.scalar e v p k)
  | .arr es, .array es' => Id.run do
    let mut vals := vals
    for h : i in [0:min es.size es'.size] do
      vals := es[i]!.2.2.scalarValues k0 vals es'[i]!.2.2
    return vals
  | .struct ms, .struct ms' => Id.run do
    let mut vals := vals
    for h : i in [0:min ms.size ms'.size] do
      vals := ms[i]!.scalarValues k0 vals ms'[i]!
    return vals
  | .uni _ x, .union _ y => x.scalarValues k0 vals y
  | _, _ => vals

/-- The initialiser as written `w` of an object with static storage, with
each scalar that initialises a part of the object folded (`Init.scalar`,
by key, from `k0`, `vals`). -/
partial def withValues (k0 : Nat) (vals : Array TypedSource.Init) :
    TypedSource.Init → TypedSource.Init
  | i@(.expr _ k) => match vals.getD (k - k0) .none with
    | x@(.scalar ..) => x
    | _ => i
  | .list items l sp => .list (items.map fun (.mk ds p x o isp dl) => .mk ds p (withValues k0 vals x) o isp dl) l sp
  | .compound ty l sp i => .compound ty l sp (withValues k0 vals i)
  | i => i

/-- The type and bit-field layout of the subobject at `path` of an object
of type `t` (as `staticValuesAt` descends). -/
def leafAt (s : State) (t : QualType) (path : Array (Nat × Nat)) : Option (QualType × Option Ast.BitFieldLayout) :=
  path.foldlM (init := (t, none)) fun (t, _) (i, _) =>
    match t.ty.nonAtomic with
    | .array e (.fixed _) => some (e, none)
    | .composite c => (s.composites[c]?.bind (·.members[i]?)).map fun m => (m.type, m.bitField)
    | _ => none

/-- The error by which `staticFoldWritten` gives way to `staticValuesAt`. -/
def foldWrittenFallback : String := "internal.fold-written"

/-- The scalars of the initialiser as written `w` of an object with
static storage (of type `t`, a bit-field of the layout `bf?`) none of whose
items is overridden, folded (`TypedSource.Init.scalar`, by key, from `k0`,
into `vals`), in list order: as `staticValuesAt` folds them (in layout
order, which is list order for an initialiser whose items are in order,
`InitMarks.ordered`). Only read, `w` is then given the values
(`withValues`) in place. -/
partial def staticFoldWritten (s : State) (k0 : Nat) (t : QualType) (bf? : Option Ast.BitFieldLayout)
    (vals : Array TypedSource.Init) : TypedSource.Init → StaticM (Array TypedSource.Init)
  | .expr e k => return vals.set! (k - k0) (← staticScalarInit s t bf? e k)
  | .list items _ _ => items.foldlM (init := vals) fun vals (.mk _ p x _ _ _) =>
      match leafAt s t p with
      | some (st, bf) => staticFoldWritten s k0 st bf vals x
      | none => return vals
  | .compound _ _ _ i => staticFoldWritten s k0 t bf? vals i
  -- (A GNU range's value read from a temporary, or steps: not these.)
  | .rangeValue .. | .steps _ => throw (default, foldWrittenFallback, "")
  | _ => return vals

/-- The initialiser as written `w` of an object with static storage, from
its resolved tree `t` (`markWritten`), with the scalars given the values
typing folded them to (`staticValuesAt`, with its diagnostics). -/
def staticWritten (s : State) (m : InitMarks) (ty : QualType) (t : ITree) (w : TypedSource.Init) :
    StaticM TypedSource.Init := do
  match t, w with
  -- (A scalar, the common case.)
  | .expr _ _ k, .expr _ k' =>
    match ← staticValuesAt s k ty none #[.none] t with
    | #[x@(.scalar ..)] => return if k == k' then x else w
    | _ => return w
  | _, _ =>
    -- (In list order, without the tree, when that is layout order.)
    -- (In list order, without the tree, when no item is overridden: the
    -- same result, and the same diagnostics if list order is layout
    -- order or there are none.)
    if !m.overrides then
      let saved ← get
      let vals? ← try
          let vals ← staticFoldWritten s m.k0 ty none (Array.replicate (m.k1 - m.k0) .none) w
          let (overflows, free) ← get
          if m.ordered || (overflows.size == saved.1.size && free == saved.2) then pure (some vals)
          else
            set saved
            pure none
        catch e =>
          if m.ordered && e.2.1 != foldWrittenFallback then throw e
          pure none
      if let some vals := vals? then return withValues m.k0 vals w
    let vals ← staticValuesAt s m.k0 ty none (Array.replicate (m.k1 - m.k0) .none) t
    return markWritten m t (withValues m.k0 vals w)

/-- `staticWritten` from the typed form `si` of `t` (`staticTyped`), which
has folded its scalars. -/
def staticWrittenOf (m : InitMarks) (t : ITree) (si : TypedSource.StaticInit) (w : TypedSource.Init) :
    TypedSource.Init :=
  let vals := t.scalarValues m.k0 (Array.replicate (m.k1 - m.k0) .none) si
  markWritten m t (withValues m.k0 vals w)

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
