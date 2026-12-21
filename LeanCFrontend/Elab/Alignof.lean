/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.StaticInit

/-!
# GNU `__alignof__` of an expression

GCC 14 folds `__alignof__ e` (x86-64 and AArch64) to the alignment of the
declaration `e` designates, as written there, rather than to that of `e`'s
type (#350, #356). The rule, found by black-box tests of GCC (docs/AST.md,
*Operators*, `alignofType`):

- a declared object (`x`): the alignment its declarations give it there
  (`declaredGlobalAlign`, `LocalVar.align`); a function, the largest
  `aligned` its declarations give it there, and at least the target's
  alignment of functions (`Ast.Function.align`);
- a member (`x.m`, `p->m`, whatever `x` and `p` are): the alignment the
  member was placed at (`Member.align`);
- a subscript of an array (`a[i]`, `(*pa)[i]`): the alignment of the
  element type (#459);
- an indirection `*P` (also `P[i]` for a pointer `P`, which is `*(P +
  i)`): GCC strips from
  `P` the conversions that do not change the value (between pointer types,
  and through integer types as wide as a pointer or wider), the runs of
  pointer additions whose offsets add up to 0 (GCC 14 also merges constant
  offsets across a conversion, `(char *)(p + 1) - sizeof *p` is `p`, where
  GCC 15 does not), the address-of operators of indirections (`&*Q` is
  `Q`) and `__builtin_expect` of an address constant (`ptrWalk`). When
  what remains is the address of an lvalue `X` (`&X`, or the array or
  function `X` decayed) whose type is the type `*P` has, `*P` is `X`, and
  the rule applies to `X`. Otherwise the value is the larger of the
  alignment of `*P`'s type and of what the pointer that remains points to
  (`ptrAlignAt`: `*(char *)p`, for `long *p`, is 8; `*(char *)(a + 1)`,
  for an array `a`, is 1);
- any other expression (an rvalue, a compound or string literal): the
  alignment of its type, with the alignment of an aligned type
  (`Quals.align`) that GCC keeps on a value (`valueCandidates`): a read
  has the type of the object, as written (`(0, t)` is 16 for `L16 t`, with
  `typedef long L16 __attribute__((aligned(16)))`, but 8 for `long t
  __attribute__((aligned(16)))`); `+`, `-`, `~` and a shift have that of
  their (left) operand, promoted; the comma operator, that of its right
  operand; an assignment, increment or decrement, that of the object
  assigned; a statement expression, that of its value; a call, the result
  type its function was declared with; `va_arg`, the type named. A cast,
  a comparison, a logical operator or a builtin has a type without one.

The frontend cannot always tell what GCC does with an indirection or a
value; there the elaborator rejects the query (`unsupported.alignof-expr`, or
`profile.alignof-expr` when the profile rejects the class
`ProfileFeature.alignofExpr`), unless every reading gives the same value:

- GCC folds `*(T *)&X` to `X` only when `T` is the same type node as `X`'s
  declared type, which depends on the typedef names each was written with
  (`*(long *)&x` is `x` for `long x`, not for `L x` with `typedef long L`),
  and the AST records them only in part (not for `typeof`);
- an offset that is not an integer constant expression may be one GCC
  folds to a constant (`i & 0`, `i ? 1 : 1`, and `p + i - i`) or not (`0 *
  i`, `i - i`); one that is the value of an object (`(&x)[i]`) it never
  folds;
- what a pointer GCC does not fold points to, when it is not one of the
  cases `ptrAlignAt` covers (`c ? p : 0`);
- the value of an arithmetic or conditional operator has an operand's
  aligned type when GCC finds the operands' types to be the same type
  node, after the promotions, which again depends on the typedef names
  (`t + u` is 16 for `L16 t, u`, `t + 1L` is 8) and on the operands'
  order (`i + j` is 16 for `int i` and `I16 j`, an aligned `int`, and `j
  + i` is 4): every reading of such an expression with an operand of an
  aligned type is rejected when they disagree;
- the function type does not keep the alignment of its result type, so a
  call of a function declared with an aligned result type, or through a
  pointer to a function of a type compatible with one so declared
  (`State.alignedResults`), is rejected.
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
do not depend on `x`'s type). Not through a statement expression that is
the lvalue (`throughStmtExpr`), whose alignment GCC takes as its type's
(#392). -/
def declaredAlign? (st : State) (x : AExpr) : Option Nat :=
  if throughStmtExpr x then none else
  match x.node with
  | .var (.global sym _) =>
    -- A function: the largest alignment its declarations so far give it
    -- with `aligned`, but never less than the target's for functions
    -- (GCC 14 on x86-64, GCC 15 on AArch64: `__alignof__ (g)` is 32 after
    -- `void g (void) __attribute__ ((aligned (32)));`, and with
    -- `aligned (2)` 2 on x86-64 and 4 on AArch64; `__alignof__
    -- (__typeof__ (g))` is the type's).
    if x.ty.ty matches .function _ then
      let byKey := (List.range st.functions.size).find? (linkKey true · == sym)
      let i? := byKey <|> (List.range st.functions.size).find? (fun i => st.functions[i]!.symbol == sym)
      i?.bind fun i => st.functions[i]?.map fun f => max st.target.functionAlign (f.align.getD 1)
    else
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
  /-- The decay of an array `*Q`, which is `Q` converted. -/
  | decay
  /-- `&*Q`, which is `Q`: GCC's folding passes it; for the alignment of a
  pointer that does not fold, the address of an element of an array
  (`&a[i]`, a subscript of an array, `arraySubscript`) is the address of an
  object of the element's type. (A subscript of a pointer, `&q[i]`, is
  `q + i`, as in GCC: `*(char *)&(0, a)[0]` is 1, #458.) -/
  | amp (subscript : Bool)
  /-- A pointer addition: its offset in bytes, modulo 2^64, when it is an
  integer constant expression, whether it is one GCC may fold to a
  constant (`i & 0`) when it is not, and whether GCC moves a side effect
  of the offset out of the addition (`offsetHoists`: `some true` for
  `(i++, 0)`, `none` where the frontend cannot tell). -/
  | add (bytes : Option Int) (mayFold : Bool) (hoists : Option Bool := some false)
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

/-- Whether the integer expression `e` is the value of an object, with
integer conversions and unary arithmetic applied: GCC does not fold it to
a constant. -/
partial def offsetReadsObject (e : AExpr) : Bool :=
  match e.unparen.rawNode with
  | .conv .lvalue _ _ _ _ => true
  | .conv .intPromotion x _ _ _ | .conv .usualArith x _ _ _ | .conv .cast x _ _ _
  | .conv .assign x _ _ _ | .unary _ _ x => x.ty.ty.isInteger && offsetReadsObject x
  | _ => false

/-- `e` without its parentheses and `_Generic` selections, which GCC looks
through (`Expr.unparen` also looks through builtins). -/
partial def stripParens (e : AExpr) : AExpr :=
  match e.rawNode with
  | .paren x _ | .generic _ x _ _ _ => stripParens x
  | _ => e

/-- Whether the integer offset `e` of a pointer addition is a comma
expression, converted or with arithmetic applied: GCC never folds it to a
constant there (black-box tests of GCC 14, #458: `*(char *)(a + (i, 0))`
and `*(char *)(a + (0, 0))` are 1 for an array `a`, as `a + 1` is, and
`*(&x + (0, 0))` is not `x`). -/
partial def offsetComma (e : AExpr) : Bool :=
  match (stripParens e).unparen.rawNode with
  | .comma .. => true
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x => offsetComma x
  | .arith _ _ a b _ | .cmp _ _ a b _ => offsetComma a || offsetComma b
  | _ => false

/-- Whether `s` is a null statement, a pragma or the declaration of an
object no node holds, or a sequence of these. -/
partial def inertStmt : TypedSource.Stmt → Bool
  | .null | .pragma _ | .declare _ => true
  | .seq ss => ss.all inertStmt
  | _ => false

/-- Whether the expression `e` has side effects as GCC 14 counts them for
the comma rules of `__alignof__` (`offsetHoists`, `ptrAlignAt`), where
`hasSideEffects` may say so for an expression GCC finds none in
(black-box tests, Codex review of #457): a call of a function whose
first attribute among those conflicting with `noreturn` is `pure` or
`const` (`FunAux.noreturnFirst`, also GCC's own for a library function)
has none, and `none` is returned for one with another such attribute,
which a later `pure` or `const` might join; a statement expression with a
statement besides its value has some, and one that is only its value has
those of the value (`({ 0; })` has none, `({ i++; })` some; `none` when
its source has items the tree does not show, see below). Otherwise as
`hasSideEffects`. -/
partial def gccEffects (st : State) (e : AExpr) : Option Bool :=
  if !hasSideEffects e then some false else
  if e.ty.quals.volatile then some true else
  let all (xs : List AExpr) : Option Bool :=
    let rs := xs.map (gccEffects st)
    if rs.any (· == some true) then some true
    else if rs.all (· == some false) then some false else none
  match (stripParens e).unparen.rawNode with
  | .conv .lvalue .. => some true
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x => gccEffects st x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .comma a b | .logAnd a b | .logOr a b => all [a, b]
  | .cond c a b => all [c, a, b]
  | .call f args _ _ =>
    let callee : Option Bool := match (stripParens f).unparen.rawNode with
      | .conv .functionDecay g _ _ _ => match (stripParens g).unparen.rawNode with
        | .var (.global sym _) =>
          let byKey := (List.range st.functions.size).find? (linkKey true · == sym)
          let i? := byKey <|> (List.range st.functions.size).find? (st.functions[·]!.symbol == sym)
          match i?.bind (st.funAux[·]?) |>.bind (·.noreturnFirst) with
          | some (some r) => if r == "pure" || r == "const" then some false else none
          | _ => some true
        | _ => some true
      | _ => some true
    if callee == some true then some true else
    match all args.toList with
    | some false => callee
    | r => if r == some true then some true else none
  -- A statement expression: one with a statement besides its value, or
  -- with no value and two statements, has side effects for GCC (`({ 0;
  -- 0; })`, `({ int t = 0; t; })`, `({ L: 0; })`, `({ h (); 0; })` are 1);
  -- one that is only its value or statement has those of that
  -- expression, when its source has nothing else, null statements aside
  -- (`State.aloneStmtExprs`: `({ 0; })` has none), and `none` when it has
  -- other items, which the tree may not show: a declaration gives it side
  -- effects (`({ typedef int T; 0; })`, `({ static int s; 0; })` are 1),
  -- but a static assertion, a pragma or `int;` does not (8; #447
  -- review). (Null statements,
  -- pragmas and the declarations of objects no node holds, which typing
  -- may make for what the value does not evaluate, `({ sizeof ((int){1});
  -- })`, are not statements here.)
  | .stmtExpr _ body v =>
    let alone := st.aloneStmtExprs.contains (stripParens e).unparen.loc
    let real : Array TypedSource.Stmt := body.filter (!inertStmt ·)
    let only (y : AExpr) : Option Bool :=
      match gccEffects st y with
      | some true => some true
      | r => if alone then r else none
    match v with
    | some v => if !real.isEmpty then some true else only v
    | none =>
      if real.size ≥ 2 then some true else
      match real[0]? with
      | some (TypedSource.Stmt.expr y) => only y
      | some _ => some true
      | none => none
  | _ => some true

/-- Whether GCC 14 moves a side effect of the integer offset `e` of a
pointer addition out of the addition, as a comma expression around it,
which makes the alignment of what the pointer points to 1, as for `(f (),
p)` (black-box tests, #458; `ptrAlignAt`): `some true` for a comma
expression whose left operand has side effects (`p + (i++, 0)`, `p + (f (),
i)`; or whose right operand is one, `(0, (i++, 0))`), an assignment of an
integer constant expression (`p + (i = 0)`; not `p + (i = j)`; `none` for
another value of a type other than an integer type, `p + (i = 3.0)`,
which GCC moves out), and a conditional whose condition has side effects and whose arms are
the same integer constant (`p + (i++ ? 0 : 0)`), each converted or not;
`some false` for an offset without side effects, the value of an object
(`vi`, a volatile one), an increment, a compound assignment, a call, a
statement expression, and a product, quotient, left shift, inclusive or,
negation, complement or `&&` of operands with side effects (`p + i++ * 0`
is 8 for `long *p`); `none` for the other operators with operands that have
side effects, which GCC folds in ways the frontend does not follow (`p +
((i++, 0) + 1)` and `p + (i++ & 0)` are 1, `p + (1 + (i++, 0))` and `p +
(i++ & 1)` are 8). -/
partial def offsetHoists (st : State) (e : AExpr) : Option Bool :=
  if !hasSideEffects e then some false else
  let ice (x : AExpr) : Option Int := ((evalIntConstExpr st x.toAstConst).run false).toOption.map (·.1)
  match (stripParens e).unparen.rawNode with
  | .conv .lvalue .. => some false
  | .conv _ x _ _ _ => offsetHoists st x
  | .comma l r =>
    match gccEffects st l with
    | some true => some true
    | some false => offsetHoists st r
    | none => none
  -- (A store to a bit-field is not moved out: `p + (s.f = 1)` is 8.)
  | .assign l r =>
    if (stripParens l).unparen.rawNode matches .bitField .. then some false
    else if (ice r).isSome then some true
    else if (match (stripParens r).unparen.rawNode with
        | .conv _ x _ _ _ => !x.ty.ty.isInteger
        | _ => !r.ty.ty.isInteger) then none
    else some false
  | .cond c a b =>
    if gccEffects st c != some false then
      if gccEffects st c == none then none else
      match ice a, ice b with
      | some u, some v => if u == v then some true else some false
      | _, _ => none
    else if offsetHoists st a == some false && offsetHoists st b == some false then some false
    else none
  | .incDec .. | .compoundAssign .. | .call .. | .stmtExpr .. | .stmtExprValue .. => some false
  | .arith .mul .. | .arith .div .. | .arith .shl .. | .arith .bitOr .. | .unary .. | .logAnd .. =>
    some false
  | _ => none

/-- Whether the address of the subscript of a pointer whose pointer operand
is `q` (a `ptrAdd`) is taken as the pointer plus the index (#458): when the
index has a side effect GCC moves out of the addition, or may have one
(`offsetHoists`), or is a comma expression (`offsetComma`), or the pointer
is a comma expression (`&(0, a)[0]` is 1). Otherwise it is the address of
an object of the element's type, whatever the pointer (`&(p++)[i]` and
`&(c ? p : q)[i]` are 8 for `long *p, *q`). -/
def opensSubscript (s : State) (q : AExpr) : Bool :=
  match (stripParens q).unparen.rawNode with
  | .ptrAdd b i _ _ =>
    offsetHoists s i != some false || offsetComma i ||
      ((stripParens b).unparen.rawNode matches .comma ..)
  | _ => false

/-- Whether the subscript whose pointer operand is `q` (a `ptrAdd`) is a
subscript of an array (`a[i]`, `s.a[i]`, `(*pa)[i]`): GCC keeps the
address of its element as such, where the address of a subscript of a
pointer (`q[i]`, `(0, a)[i]`) is the pointer plus the index (#458). -/
def arraySubscript (q : AExpr) : Bool :=
  match (stripParens q).unparen.rawNode with
  | .ptrAdd b _ _ _ | .vmPtrAdd b _ _ _ =>
    ((stripParens b).unparen.rawNode matches .conv .arrayDecay ..)
  | _ => false

/-- The pointer operand `p` of an indirection, as GCC folds it: the steps
from the top (each with the expression it is), and what remains below them.
GCC looks through `__builtin_expect` of an address constant (`(long) &x`),
not of another value. -/
partial def ptrWalk (s : State) (p : AExpr) (acc : Array (PtrStep × AExpr) := #[]) :
    Array (PtrStep × AExpr) × AExpr :=
  let p := stripParens p
  match p.rawNode with
  | .builtinCall _ as _ (.arg _) =>
    match as[0]? with
    | some a =>
      let (acc', base) := ptrWalk s a acc
      if base.unparen.rawNode matches .addrOf _ | .conv .arrayDecay .. | .conv .functionDecay .. then
        (acc', base)
      else (acc, p)
    | none => (acc, p)
  | .builtinCall .. => (acc, p)
  | _ =>
      let p := p.unparen
      match p.rawNode with
      | .conv kind x _ _ _ =>
        if nopPtrConv s kind x p.ty then ptrWalk s x (acc.push (.conv, p))
        -- `X` decayed, with `X` an indirection `*Q`, is `Q` converted.
        else if kind == .arrayDecay then
          match (stripParens x).unparen.rawNode with
          | .deref q _ => ptrWalk s q (acc.push (.decay, p))
          | _ => (acc, p)
        else (acc, p)
      | .ptrAdd q i sz sub =>
        -- (An offset that is a comma expression is never a constant, nor
        -- one GCC folds, `offsetComma`; nor is one GCC moves a side effect
        -- out of, `offsetHoists`.)
        let comma := offsetComma i
        let hoists := offsetHoists s i
        let bytes := if comma then none else match (evalIntConstExpr s i.toAstConst).run false with
          | .ok (v, _) => some ((if sub then -v else v) * sz % 2 ^ 64)
          | .error _ => none
        let mayFold := !offsetReadsObject i && !comma && hoists != some true
        ptrWalk s q (acc.push (.add bytes mayFold hoists, p))
      -- `&*Q` is `Q`.
      | .addrOf x =>
        match (stripParens x).unparen.rawNode with
        | .deref q sub => ptrWalk s q (acc.push (.amp (sub && (arraySubscript q || !opensSubscript s q)), p))
        | _ => (acc, p)
      -- What remains: also an addition to a pointer to a variable length
      -- array, which GCC does not fold (`*(&a + 0)` is not `a`), and a cast to
      -- a variably modified type (`vmTypeName`, which evaluates its bounds),
      -- which it does not strip (`*(char *)(long (*)[n])p` is 8 for any `p`).
      | _ => (acc, p)

/-- Whether the walk passes the step `k` (`ptrStopFrom`): the conversions,
the decays and `&*`, but for the alignment of the pointer (`forAlign`) the
address of an element. -/
def passes (forAlign : Bool) : PtrStep → Bool
  | .conv | .decay => true
  | .amp sub => !(forAlign && sub)
  | .add .. => false

/-- The number of additions at the head of `l` (a run), the sum of those
that are constants (`none` if one is not), and whether one that is not
may be folded (by GCC, to any constant, `(i ? 1 : 1)`). -/
def addRun₀ : List PtrStep → Nat × Option Int × Bool
  | .add b m h :: r =>
    let (n, t, w) := addRun₀ r
    -- Two that are not may also cancel (`+ i - i`), but not one GCC moves
    -- a side effect out of (`offsetHoists`), which it never folds.
    let other (k : PtrStep) : Bool := k matches .add none _ (some false) | .add none _ none
    let w' := w || (b.isNone && h != some true && (m || (r.takeWhile (· matches .add ..)).any other))
    (n + 1, t.bind fun a => b.map (a + ·), w')
  | _ => (0, some 0, false)

/-- `addRun₀`, but a run with an offset GCC moves a side effect out of
(`offsetHoists`) never cancels, whatever its other offsets (`p + (i++, 0)
+ i + j` is 1): GCC makes the run a comma expression. -/
def addRun (l : List PtrStep) : Nat × Option Int × Bool :=
  let (n, t, w) := addRun₀ l
  (n, t, w && !(l.take n).any (· matches .add _ _ (some true)))

/-- Whether some run of additions of `l` has an offset GCC may fold
(`addRun`). -/
partial def addRun' : List PtrStep → Bool
  | [] => false
  | l@(.add .. :: _) => (addRun l).2.2 || addRun' (l.drop (addRun l).1)
  | _ :: r => addRun' r

/-- Whether a known sum of offsets is 0, modulo 2^64. -/
def offsetZero (o : Option Int) : Bool := o.map (· % 2 ^ 64 == 0) == some true

/-- GCC 14's merging of the constant additions on either side of
conversions (`(char *)(p + 1) - 8` is `p` converted, `(char *)(p + 1) + 8`
is `p + 2` converted): from the steps `l` after a run of additions of known
sum `t` that starts at the index `start`, with `l` at the index `i`. Either
everything merged adds up to 0, and the folding goes on at the index it
returns (`.inl`), or it stops at the start of the last run merged (`.inr`),
whose pointer type the merged addition has. With `wild`, an offset GCC may
fold counts as the one that makes the sum 0. -/
partial def mergeRuns (wild forAlign : Bool) (l : List PtrStep) (i : Nat) (t : Int) (start : Nat) :
    Nat ⊕ Nat :=
  let convs := (l.takeWhile (passes forAlign)).length
  let rest := l.drop convs
  match rest with
  | .add .. :: _ =>
    let (n, u, w) := addRun rest
    if wild && w then .inl (i + convs + n) else
    match u with
    | some u =>
      let t' := t + u
      if offsetZero (some t') then .inl (i + convs + n)
      else mergeRuns wild forAlign (rest.drop n) (i + convs + n) t' (i + convs)
    | none => .inr start
  | _ => .inr start

/-- Where GCC 14's folding of the steps `l` stops, counted from `i`, the
index of the head of `l` (the total number of steps for the expression
below them all): it passes conversions (`passes`), and runs of additions
(consecutive, with no conversion between) whose offsets add up to 0, and
merges constant additions on either side of conversions (`mergeRuns`).
With `wild`, an offset that is not a constant but that GCC may fold counts
as the one that makes the sum 0. -/
partial def ptrStopFrom (wild forAlign : Bool) : List PtrStep → Nat → Nat
  | [], i => i
  | l@(.add .. :: _), i =>
    let (n, t, w) := addRun l
    if (wild && w) || offsetZero t then ptrStopFrom wild forAlign (l.drop n) (i + n)
    else match t with
      | some t =>
        match mergeRuns wild forAlign (l.drop n) (i + n) t i with
        | .inl j => ptrStopFrom wild forAlign (l.drop (j - i)) j
        | .inr k => k
      | none => i
  | k :: r, i => if passes forAlign k then ptrStopFrom wild forAlign r (i + 1) else i

/-- `ptrStopFrom` of all the steps `st`. -/
def ptrStop (st : Array PtrStep) (wild forAlign : Bool) : Nat :=
  ptrStopFrom wild forAlign st.toList 0

/-- The type of the atomic object an atomic operation that lowering
expands (`atomicOp`) reads or writes, if it is one. -/
partial def atomicObjType? : TypedSource.AtomicLowering → Option QualType
  | .load _ p .. | .store _ p .. | .exchange _ p .. | .compareExchange _ p .. =>
    match p.ty.ty with
    | .pointer t => some t
    | _ => none
  | .rmwLoop _ _ _ obj .. => some obj.ty
  | .unseq _ inner | .withPre _ inner => atomicObjType? inner
  | .native e => match e.unparen.rawNode with
    | .atomicLoad y .. | .atomicStore y .. | .atomicExchange y .. | .atomicRMW _ y .. => some y.ty
    | _ => none
  | _ => none

/-- The alignment of the value read from an object of type `q`: that of
its type without `_Atomic`, with the alignment of an aligned type. -/
def readAlign (q : QualType) (pos : SrcPos) : ElabM Nat :=
  alignOfType (.mk q.ty.nonAtomic { align := q.quals.align } none) pos

/-- Whether the steps `l` of a pointer's walk (`ptrWalk`), as far as an
addition's alignment looks through them (additions, conversions and
`&*`), have an addition with a conversion to another type below it (not a
cast to the pointer's own type: `(long *)p + 1` is `p + 1` in GCC 14 for
`long *p`, but `(const long *)p + 1` is not). -/
def addOverConv (l : List (PtrStep × AExpr)) : Bool :=
  let run := l.takeWhile (·.1 matches .add .. | .conv | .amp false)
  (run.dropWhile (!·.1 matches .add ..)).any fun (k, p) => k matches .conv && match p.rawNode with
    | .conv _ x _ _ _ => !CType.same x.ty.ty p.ty.ty
    | _ => true

mutual

/-- Whether GCC 14 folds the value `r` assigned to a pointer (`p = r`) to
a constant, which makes the alignment of what the assignment's value points
to 1 (black-box tests, at `-O0` and `-O2`: `*(char *)(p = q)` is 8 for
`long *p, *q`, `*(char *)(p = &x)`, `*(char *)(p = 0)` and `*(char *)(p =
(long *)16)` are 1): `some true` for an address constant or an
integer-valued pointer constant (`ptrConst`, a C23 `constexpr` object's
value included), `some false` for a value that is none: the read of an
object that is not `const` (one that is GCC folds at `-O1` and up, not at
`-O0`), a call, an assignment, an increment or decrement, a comma operator
(`(0, &x)`), a statement expression with statements before its value
(one with none is its value), and the address of an automatic
object, each converted or not, and the atomic read of an object; `none`
when the frontend cannot tell, as for an operand GCC may fold to a
constant (`&x + i - i`, `(long *) (i & 0)`, `q + (a - q)`). -/
partial def assignedConstant? (st : State) (r : AExpr) : Option Bool :=
  if (ptrConst st r).isSome then some true else
  match (stripParens r).unparen.rawNode with
  | .conv .lvalue y _ _ _ => if y.ty.quals.const then none else some false
  | .conv .arrayDecay y _ _ _ | .conv .functionDecay y _ _ _ | .addrOf y => addressConstant? st y
  | .conv _ x _ _ _ => assignedConstant? st x
  -- What is not a constant stepped by an offset that cannot cancel it: an
  -- integer constant expression (`q + 1`), or the value of an object
  -- (`q + i`; but `q + (a - q)` is `a`, a constant, in GCC 14).
  | .ptrAdd q i _ _ =>
    let fixed := ((evalIntConstExpr st i.toAstConst).run false).toOption.isSome || offsetReadsObject i
    if fixed && assignedConstant? st q == some false then some false else none
  -- A conditional with arms that are not constants.
  | .cond _ a b =>
    if assignedConstant? st a == some false && assignedConstant? st b == some false then some false
    else none
  -- A statement expression that is only its value is that value (`({ &x;
  -- })` is a constant); one with statements before it is not (`({ 0; &x;
  -- })`).
  | .stmtExpr _ body (some v) => if body.isEmpty then assignedConstant? st v else some false
  | .call ..| .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .vmPtrCompoundAssign ..
  | .intPtrAddAssign .. | .incDec .. | .ptrIncDec .. | .vmPtrIncDec .. | .comma ..
  | .stmtExprValue .. | .atomicLoad .. | .atomicExchange .. | .atomicRMW .. | .atomicOp _ => some false
  | _ => none

/-- `assignedConstant?` of the address of the lvalue `y`, when it is not
an address constant (`ptrConst`): not one when `y` is an automatic object,
a thread-local one (C11 6.6p9), or what a pointer that is not a constant
designates (`&*q`, `&q[1]`, `&q->m`), or a member or element of one of
these; `none` otherwise (`&a[i]`). -/
partial def addressConstant? (st : State) (y : AExpr) : Option Bool :=
  match (stripParens y).unparen.rawNode with
  | .var (.local _) => some false
  | .var (.global sym _) =>
    let idx := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
      else match st.symbols[sym]? with
        | some (.global idx) => some idx
        | _ => none
    if ((idx.bind (st.globals[·]?)).map (·.threadLocal)).getD false then some false else none
  | .member x .. => addressConstant? st x
  | .deref p _ => if assignedConstant? st p == some false then some false else none
  | _ => none

end

mutual

/-- The values GCC may give `__alignof__ x` (the rule of the module
docstring), for the expression `x` (an rvalue by `valueCandidates`), without the bit-field rules: one value
when the frontend can tell, otherwise each value a reading gives. -/
partial def alignofCandidates (x : AExpr) (pos : SrcPos) : ElabM (Array Nat) := do
  if x.cat == .rvalue then return ← valueCandidates x pos
  -- A statement expression that is the lvalue: its type's (#392).
  if throughStmtExpr x then return #[← typeAlignment x.ty pos]
  let x := x.unparen
  let st ← get
  if let some a := declaredAlign? st x then return #[a]
  match x.rawNode with
  -- A subscript of an array (`a[i]`, `(*pa)[0]`, `s.m[0]`) has the
  -- alignment of its element type, as GCC 14 gives an element of an array
  -- (black-box tests, #459: `(*pa)[0]` is 8 for `A16 *pa`, with `typedef long
  -- A16[2] __attribute__ ((aligned (16)))`, where `**pa` is 16, and
  -- `(*(char (*)[8]) p)[0]` is 1 for `long *p`); the element of a pointer
  -- (`q[i]`) is an indirection.
  | .deref p sub =>
    if sub && arraySubscript p then return #[← typeAlignment x.ty pos]
    derefCandidates p x.ty pos
  | _ => return #[← typeAlignment x.ty pos]

/-- The values GCC may give `__alignof__ *p`, of type `ety`. -/
partial def derefCandidates (p : AExpr) (ety : QualType) (pos : SrcPos) : ElabM (Array Nat) := do
  let st ← get
  let outer ← typeAlignment ety pos
  let (steps, base) := ptrWalk st p
  let kinds := steps.map (·.1)
  let mut out : Array Nat := #[]
  let push (out : Array Nat) (v : Nat) : Array Nat := if out.contains v then out else out.push v
  -- GCC folds some offsets that are not constants (`i & 0`, `i ? 1 : 1`,
  -- and `+ i - i` across two additions) to constants, never one that reads
  -- an object (`(&x)[i]`, with conversions or `-` applied): each reading.
  for wild in (if (addRun' kinds.toList) then [false, true] else [false]) do
    let j := ptrStop kinds wild false
    let mut folded := false
    if j == steps.size then
      let target? : Option AExpr := match (stripParens base).unparen.rawNode with
        | .addrOf y => some y
        | .conv .arrayDecay y _ _ _ | .conv .functionDecay y _ _ _ => some y
        | _ => none
      if let some y := target? then
        if QualType.same ety y.ty then
          -- `*P` is `y`; through a cast, only if the cast names the type
          -- with the typedef names of `y`'s declaration, which GCC
          -- requires and the AST does not record.
          for v in ← alignofCandidates y pos do out := push out v
          folded := !kinds.any (· == .conv)
    if !folded then
      for v in ← ptrAlignAt steps base (ptrStop kinds wild true) pos do
        out := push out (max outer v)
  return out

/-- The values GCC may give the alignment of what the pointer `p` points
to, when an indirection does not fold (the larger of it and the alignment
of the indirection's type is the indirection's): `p` as its walk
(`ptrWalk`) stops for it (`ptrStop … (forAlign := true)`). -/
partial def ptrAlign (p : AExpr) (pos : SrcPos) : ElabM (Array Nat) := do
  let (steps, base) := ptrWalk (← get) p
  let kinds := steps.map (·.1)
  let mut out : Array Nat := #[]
  for wild in (if (addRun' kinds.toList) then [false, true] else [false]) do
    for v in ← ptrAlignAt steps base (ptrStop kinds wild true) pos do
      if !out.contains v then out := out.push v
  return out

/-- `ptrAlign` of the pointer whose walk is `steps` and `base`, stopped at
the index `j`. As black-box tests of GCC 14 find it, and otherwise each
value it may be (1, or the alignment of the target of the pointer's type):
- the value of a pointer object, or of a call, or a pointer stepped
  (`p + 1`, `p++`): the alignment of the target of its type (`*(char *)p`
  is 8 for `long *p`, `*(char *)((char *)p + 1)` is 1);
- the address of an object or an element, `&x`, `&a[i]`: the alignment of
  its type (`&g` is 8 for `_Alignas(32) long g`); an array or a function
  decayed, that of the array's type (its element's, with the alignment of
  an aligned array type, #459) or the function's;
- an array decayed plus an offset that does not fold (`a + 1`, `s.a + i`):
  1;
- an assignment, a compound assignment: the alignment of the target of
  its type (`*(char *)(p = q)` and `*(char *)(p += 1)` are 8), but 1 for
  an assignment of a constant (`assignedConstant?`: `p = &x`, `p = 0`);
- a statement expression that is not an lvalue: the alignment of the
  target of its type (`*(char *)({ (short *)p; })` is 2);
- a comma expression whose left operand GCC takes as having side effects
  (`gccEffects`) or whose right operand is an address constant, a null
  pointer, an integer converted, `__builtin_expect` of a value that is not
  an address constant: 1;
- a pointer whose walk below `j` (through conversions, decays, additions
  and `&*`, but not the address of an element of an array) has an
  offset GCC moves a side effect out of (`offsetHoists`: `p + (i++, 0)`,
  `&q[i = 0]`, `(char *)(p + (f (), 0)) + 1`), or ends at a comma
  expression whose left operand has side effects (`&(i++, q)[0] + 1`): 1,
  as GCC makes it such a comma expression (#458; but `&a[(i++, 0)]` is
  the address of an element);
- an addition to a pointer converted to another pointer type
  (`addOverConv`): each value. -/
partial def ptrAlignAt (steps : Array (PtrStep × AExpr)) (base : AExpr) (j : Nat) (pos : SrcPos) :
    ElabM (Array Nat) := do
  let st ← get
  let belowE (j : Nat) : List (PtrStep × AExpr) := steps.toList.drop (j + 1)
  let below (j : Nat) : List PtrStep := (belowE j).map (·.1)
  let e : AExpr := if h : j < steps.size then steps[j].2 else base
  let target : Nat := match e.ty.ty with
    | .pointer t => pointeeAlign st t
    | _ => 1
  let unsure : Array Nat := if target == 1 then #[1] else #[1, target]
  -- A side effect GCC moves out of an offset below (#458).
  let mut hoisted : Option Bool := some false
  let mut reachesBase := true
  for k in [j:steps.size] do
    match steps[k]!.1 with
    | .amp true =>
      reachesBase := false
      break
    | .add _ _ hs =>
      if hs == some true then
        hoisted := some true
        break
      if hs.isNone then hoisted := none
    | _ => pure ()
  if hoisted != some true && reachesBase then
    if let .comma l _ := (stripParens base).unparen.rawNode then
      match gccEffects st l with
      | some true => hoisted := some true
      | none => hoisted := none
      | some false => pure ()
  match hoisted with
  | some true => return #[1]
  | none => return unsure
  | some false => pure ()
  if h : j < steps.size then
    match steps[j].1 with
    | .amp _ =>
      match (stripParens e).unparen.rawNode with
      | .addrOf x =>
        -- (Not of an addition to a pointer converted: `&((short *)p)[4]`
        -- is 1 and `&((short *)p)[0]` 8 in GCC 14 for `long *p`.)
        if addOverConv (belowE j) then return unsure
        return #[← typeAlignment x.ty pos]
      | _ => return unsure
    | .add .. =>
      -- What the addition is to: a decayed array gives 1, other pointers
      -- the alignment of the target of the addition's type, but for an
      -- addition to a pointer converted to another pointer type, which
      -- GCC folds by rules not modelled here (`(short *)p + 4` and `(const
      -- long *)p + 1` are 1 in GCC 14 for `long *p`, `(short *)(p + i) +
      -- 1` is 8).
      let converted := addOverConv (steps.toList.drop j)
      let ofTarget : Array Nat := if converted then unsure else #[target]
      match (below j).find? (fun k => !(k matches .add .. | .conv | .amp false)) with
      | some PtrStep.decay => return #[1]
      | some (PtrStep.amp true) => return ofTarget
      | some _ => return unsure
      | none =>
        match (stripParens base).unparen.rawNode with
        | .conv .arrayDecay .. => return #[1]
        | .conv .lvalue .. | .call .. | .addrOf _ | .conv .functionDecay .. => return ofTarget
        -- An assignment stepped, whatever it assigns (`(p = &x) + 1` is 8
        -- for `long *p`).
        | .assign .. | .ptrCompoundAssign .. | .vmPtrCompoundAssign .. => return ofTarget
        | _ => return unsure
    | _ => return unsure
  else
    match (stripParens e).rawNode with
    | .builtinCall _ _ _ (.arg _) => return #[1]
    | .builtinCall .. => return unsure
    | _ =>
    match e.unparen.rawNode with
    -- An array decayed: the alignment of the array's type, with that of an
    -- aligned array type (`*a` is 16 for `A16 a`, `typedef long A16[2]
    -- __attribute__ ((aligned (16)))`, as `*s.m` for a member `A16 m`,
    -- #459), not of the type of the pointer, `long *`.
    | .conv .arrayDecay y _ _ _ => return #[max target (pointeeAlign st y.ty)]
    | .conv .lvalue .. | .call .. | .conv .functionDecay .. | .vmTypeName ..
    | .ptrIncDec .. | .vmPtrIncDec .. | .vmPtrAdd .. => return #[target]
    -- A statement expression's value, as that of a call (`({ (short *)p;
    -- })` is 2 in GCC 14, `({ &x; })` 8 for `long x`).
    | .stmtExpr .. => return #[target]
    | .addrOf x => return #[← typeAlignment x.ty pos]
    -- An assignment: as the object assigned, unless what it assigns is a
    -- constant (`assignedConstant?`); a compound assignment, as the
    -- object assigned (`*(char *)(p += 1)` is 8).
    | .assign _ r =>
      return match assignedConstant? st r with
        | some true => #[1]
        | some false => #[target]
        | none => unsure
    | .ptrCompoundAssign .. | .vmPtrCompoundAssign .. => return #[target]
    | .intConst _ => return #[1]
    | .conv _ x _ _ _ => return (if x.ty.ty.isPointer then unsure else #[1])
    -- A comma expression whose left operand GCC takes as having side
    -- effects (`gccEffects`: a call of a function that is not `const`
    -- or `pure`, an assignment, an increment, a volatile read) is 1 (GCC
    -- 14 and 15, at `-O0` and `-O2`: `*(char *)(f (), p)` is 1, `*(short
    -- *)(f (), p)` 2), and so is one whose right operand is an address
    -- constant (`(0, &x)`, `(0, a)`, `(0, &x + 1)`; but `(0, &a[i] + 1)`
    -- is 8). One whose left operand the frontend cannot classify so is
    -- either (`(({ 0; }), p)` is 8 in GCC 14, `(({ static int s; 0; }),
    -- p)` 1).
    -- Otherwise it is its right operand: `(0, p)` is `p`, `(0, p = q)` is
    -- `p = q`, `(0, p + 1)` is `p + 1`, `(0, (f (), p))` is `(f (), p)`.
    | .comma l r =>
      let effects := gccEffects st l
      -- (A statement expression is not taken as its value there: `(0, ({
      -- &x; }))` is 8 for `long x`, `(0, ({ (short *)p; }))` 2, as for
      -- what an indirection of a value would give, `(0, ({ 0; (char *)p;
      -- }))` 1.)
      let stmtExprRhs := (stripParens r).unparen.rawNode matches .stmtExpr ..
      if effects == some true || (!stmtExprRhs && assignedConstant? st r == some true) then
        return #[1]
      let rhs ← match (stripParens r).unparen.rawNode with
        | .conv .lvalue .. | .call .. | .stmtExpr .. => pure #[target]
        | .assign .. | .ptrCompoundAssign .. | .vmPtrCompoundAssign .. | .comma .. =>
          ptrAlignAt #[] r 0 pos
        | .ptrAdd .. => ptrAlign r pos
        | .addrOf _ => pure #[1]
        | _ => pure unsure
      -- (With a left operand that may have side effects or not: 1, or the
      -- right operand's.)
      return if effects.isNone && !rhs.contains 1 then #[1] ++ rhs else rhs
    | .cond _ a b =>
      let mut out := unsure
      for v in (← ptrAlign a pos) ++ (← ptrAlign b pos) do
        if !out.contains v then out := out.push v
      return out
    | _ => return unsure

/-- The alignment of the type `t` (`alignOfType`). -/
partial def typeAlignment (t : QualType) (pos : SrcPos) : ElabM Nat := alignOfType t pos

/-- The values GCC may give `__alignof__ e`, for the rvalue `e` (the
module docstring, *any other expression*): the alignment of the type GCC
gives the value, which keeps an aligned type (`Quals.align`, a typedef's
`aligned`) where the value's type is an operand's, as written. One value
when the frontend can tell, otherwise each value a reading gives. -/
partial def valueCandidates (e : AExpr) (pos : SrcPos) : ElabM (Array Nat) := do
  match e.rawNode with
  | .paren x _ | .generic _ x _ _ _ => return ← valueCandidates x pos
  -- A builtin's value has the builtin's type (`__builtin_expect (t, 0)`
  -- and `__atomic_load_n (&t, 0)` are 8 for `L16 t`), whatever value
  -- lowering gives it.
  | .builtinCall .. => return #[← typeAlignment e.ty pos]
  | .atomicCompound _ lhs _ _ => return #[← readAlign lhs.ty pos]
  | _ => pure ()
  let e := e.unparen
  let st ← get
  -- A member of an rvalue, `(0, s).m`, as of an lvalue.
  if let some a := declaredAlign? st e then return #[a]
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
  | .conv .lvalue y _ _ _ | .atomicLoad y .. | .atomicStore y .. | .atomicExchange y ..
  | .atomicRMW _ y .. => return #[← readAlign y.ty pos]
  | .atomicOp a => return #[← match atomicObjType? a with
    | some q => readAlign q pos
    | none => pure natural]
  -- A `va_arg` of an aligned type, and the read of a named constant of
  -- one, whose nodes' types do not keep it (`State.valueAligns`).
  | .vaArg _ | .intConst _ | .floatConst _ | .complexConst .. =>
    return #[(st.valueAligns[e.loc]?).getD natural]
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
  | .call f _ ft _ =>
    -- A function named in the call has its own declarations; one called
    -- through a pointer may be any of a compatible type.
    let name? : Option String := match (stripParens f).unparen.rawNode with
      | .conv .functionDecay g _ _ _ => match (stripParens g).unparen.rawNode with
        | .var (.global sym n?) =>
          let byKey := (List.range st.functions.size).find? (linkKey true · == sym)
          let i? := byKey <|> (List.range st.functions.size).find? (st.functions[·]!.symbol == sym)
          n? <|> i?.bind fun i => st.functions[i]?.map (·.name)
        | _ => none
      | _ => none
    let mut out : Array Nat := #[natural]
    for (g, a, n?) in st.alignedResults do
      -- (A declaration that declares no function of its name, a
      -- typedef's, gives any function of a compatible type.)
      let applies := match name?, n? with
        | some n, some m => n == m || (!st.functions.any (·.name == m) && compatibleFun st ft g)
        | _, _ => compatibleFun st ft g
      if applies && !out.contains a then out := out.push a
    return out
  -- A shift has the type of its left operand, promoted.
  | .arith .shl _ l _ _ | .arith .shr _ l _ _ => valueCandidates l pos
  | .arith _ _ l r _ | .cond _ l r => mixed [l, r]
  -- A pointer addition has the type of the pointer, as written, or not.
  | .ptrAdd l _ _ _ | .vmPtrAdd l _ _ _ => mixed [l]
  -- A statement expression has its value's type.
  | .stmtExpr _ _ (some v) =>
    if v.cat == .lvalue then return #[← readAlign v.ty pos] else valueCandidates v pos
  -- A value held in a temporary: the read of it.
  | .stmtExprValue _ d _ => return #[← readAlign d.var.type pos]
  -- A conversion, a cast (to the type without its alignment), a comparison
  -- and the rest: the alignment of the value's type.
  | _ => return #[natural]

end

end LeanCFrontend.Elab
