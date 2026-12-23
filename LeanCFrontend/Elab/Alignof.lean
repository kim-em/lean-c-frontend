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
  for an array `a`, is 1), where GCC moves conversions over an addition to
  a pointer converted into it (`convOverAdd`: `*(char *)(long *)((char *)p
  + 8)` is 8, `*(char *)(int *)((char *)p + 8)` 1, #462);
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
      let byKey := linkKeyIdx? true st.functions.size sym
      let i? := byKey <|> (List.range st.functions.size).find? (fun i => st.functions[i]!.symbol == sym)
      i?.bind fun i => st.functions[i]?.map fun f => max st.target.functionAlign (f.align.getD 1)
    else
    let byKey := linkKeyIdx? false st.globals.size sym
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
  if !hasSideEffects e (gcc := true) then some false else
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
          let byKey := linkKeyIdx? true st.functions.size sym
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

/-- The width and signedness of the integer type `t` on the target (an
enumerated type's are those of its compatible type), if it is one, but for
the type of a bit-field of a width no standard type has. -/
def intInfo? (s : State) (t : CType) : Option (Nat × Bool) :=
  match intKindOf? s t with
  | some (.bits ..) | none => none
  | some k => some (s.target.intWidth k, s.target.isSigned k)

/-- Whether `t` is an unsigned integer type as wide as a pointer
(`unsigned long`, `unsigned long long`, `size_t`): the type GCC computes
the offset of a pointer addition in, which it does not convert. -/
def sizeLike? (s : State) (t : CType) : Option Bool :=
  (intInfo? s t).map fun (w, sg) => !sg && w == 8 * s.target.pointer.size

/-- The integer conversions at the top of `e` (through parentheses and
`_Generic` selections), from the innermost, each as its kind and the types
of its operand and its result, and the expression below them. -/
partial def intConvs (e : AExpr) (acc : List (ConvKind × CType × CType) := []) :
    List (ConvKind × CType × CType) × AExpr :=
  let e := (stripParens e).unparen
  match e.rawNode with
  | .conv k x _ _ _ =>
    if !(k matches .lvalue) && x.ty.ty.isInteger && e.ty.ty.isInteger then
      intConvs x ((k, x.ty.ty, e.ty.ty) :: acc)
    else (acc, e)
  | _ => (acc, e)

/-- Whether every side effect of the integer expression `e`, as GCC counts
them, is one no folding of GCC moves out of it (`offsetHoists`): the value of
an object, an increment, a compound assignment, a call, a statement
expression, `sizeof` of a variable length array, and integer conversions,
arithmetic and comparisons of these, with no operand of the arithmetic an
integer constant expression of value 0 (`i++ * 2`, not `i++ * 0`); not a
comma expression, an assignment or a conditional. -/
partial def offsetInert (st : State) (e : AExpr) : Bool :=
  if !hasSideEffects e (gcc := true) then true else
  let ice (x : AExpr) : Option Int := ((evalIntConstExpr st x.toAstConst).run false).toOption.map (·.1)
  match (stripParens e).unparen.rawNode with
  | .conv .lvalue .. | .incDec .. | .compoundAssign .. | .call .. | .stmtExpr .. | .stmtExprValue ..
  | .vlaSizeof .. | .vlaSizeofExpr .. => true
  | .conv _ x _ _ _ | .unary _ _ x => x.ty.ty.isInteger && offsetInert st x
  | .arith _ _ a b _ => ice a != some 0 && ice b != some 0 && offsetInert st a && offsetInert st b
  | .cmp _ _ a b _ | .logAnd a b => offsetInert st a && offsetInert st b
  | _ => false

/-- Whether the integer expression `e` has no conditional and no logical
operator, through conversions and arithmetic (`offsetHoists`). -/
partial def shortCircuitFree (e : AExpr) : Bool :=
  match (stripParens e).unparen.rawNode with
  | .cond .. | .logAnd .. | .logOr .. => false
  | .conv .lvalue .. => true
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x => shortCircuitFree x
  | .arith _ _ a b _ | .cmp _ _ a b _ => shortCircuitFree a && shortCircuitFree b
  | _ => true

/-- An offset with side effects that GCC 14 folds to a comma expression,
moving them out of the pointer addition, when a conversion or the product
by the size of the pointer's target reaches it (`offsetHoists`). -/
inductive ZeroForm where
  /-- `a & 0`, with `a` having side effects. -/
  | and (a : AExpr)
  /-- `a * 0` or `0 * a`, with `a` having side effects. -/
  | mul (a : AExpr)
  /-- An assignment of an integer constant expression, of value `v`, not to
  a bit-field. -/
  | assign (v : Int)

/-- Whether `e`, below its integer conversions, is a comparison or a logical
operator, whose value GCC computes in a type of its own (`p + ((i++ == 1) &
0UL)` is 8, `p + ((i++ == 1) & 0)` 1; Codex review). -/
def compareLike (e : AExpr) : Bool :=
  (intConvs e).2.rawNode matches .cmp .. | .logNot .. | .logAnd .. | .logOr ..

/-- For `a & 0` (`ZeroForm.and`) in an unsigned type as wide as a pointer:
whether `a`, below its integer conversions, has a type as wide as a
pointer, and each of the conversions converts to one (`(unsigned long){0}
& 0`, `ul++ & 0`, `(long){0} & 0UL` and `(unsigned long){0} & 0LL` are 8
for `long *p`, `(int){0} & 0UL` and `(unsigned){0} & 0UL` 1); `none` for
an operand GCC might fold (`offsetInert`) and below the conversions of a
type other than a standard integer type. -/
def andSourceSizeLike (st : State) (a : AExpr) : Option Bool :=
  if !offsetInert st a then none else
  let (cs, b) := intConvs a
  if !(b.ty.ty matches .int _) || compareLike b then none else
  let ws := (b.ty.ty :: cs.map (·.2.2)).map fun t => (intInfo? st t).map (·.1)
  if ws.any (· == none) then none else some (ws.all (· == some (8 * st.target.pointer.size)))

/-- `offsetHoists` for an offset `c` of the form `z` under the integer
conversions `convs` (from the innermost), in a pointer addition whose
target has the size `sz` (`none` for a variable length array). GCC 14 (and
15, on both targets) converts the offset to the unsigned type as wide as a
pointer and multiplies it by `sz`, folding as it goes (C17 6.3.1.8,
6.5.10: the arithmetic is in the type the operands are converted to); the
values are for `long *p` (black-box tests, #555):
- `a & 0` and an assignment of a constant are moved out by the first
  conversion that changes the type, the operand's (a cast, a promotion; or
  the final one to the type of the offset's computation), but are not
  when it is to `_Bool` (`p + (_Bool)(i = 0)` and `p + (long)(_Bool)((int){0}
  & 0)` are 8; refused for a mask whose operand is converted and an
  assignment narrower than `int`: `p + (_Bool)((short){0} & 0)` is 1), nor
  when the offset already has that type, unsigned and as wide as a
  pointer, and so does the operand of `&` (`andSourceSizeLike`): `p +
  ((unsigned long){0} & 0)`, `p + (ul = 0)`, `p + (sizeof (vla) & 0)` are 8
  (2 for `short *p`), where `p + ((long){0} & 0)`, `p + ((int){0} & 0)`, `p +
  ((__int128){0} & 0)`, `p + (l = 0)`, `p + (long)((unsigned long){0} & 0)`
  and `p + (unsigned long long)((unsigned long){0} & 0)` are 1. Below a
  cast to the type the operand has, when that type is such a type, it is
  refused: GCC tells `size_t` from `unsigned long` there (`p +
  (size_t)((size_t){0} & 0)` is 1, `p + (unsigned long)((unsigned long){0} &
  0)` 8). The kept mask needs its operand `offsetInert`;
- `a * 0` is moved out by a conversion to `_Bool` or to a type narrower
  than its operand's (`p + (char)((int){0} * 0)`; refused after a widening
  one: `p + (int)(long)((int){0} * 0)` is 1, `p + (int)(long)((unsigned){0}
  * 0)` 8), or by the product when it is computed in a type at least as
  wide as a pointer, for an operand that is `offsetInert` and not itself
  arithmetic (`p + (l++ * 0)`, `p + ((unsigned long){0} * 0)`, `p +
  ((int){0} * 0UL)`, `p + (unsigned __int128)((long){0} * 0)` are 1, `p +
  (((long){0} * 2) * 0)` 8, `p + (((unsigned long){0} * 2) * 0)` 1), but
  not in a narrower one, converted to a wider one or not (`p + i++ * 0`
  and `p + (unsigned long)((int){0} * 0)` are 8).
Where the size of the target is 1, there is no product: an offset that
would be kept is moved out, as before, and one that the product would
move out is kept (GCC's alignments are the same either way there, and
`ptrWalk` refuses such an offset beside another addition). -/
def zeroHoists (st : State) (sz : Option Nat) (convs : List (ConvKind × CType × CType)) (c : AExpr)
    (z : ZeroForm) : Option Bool :=
  let ptrBits := 8 * st.target.pointer.size
  match z with
  | .mul a =>
    -- (The product moves out only side effects of an operand that is not
    -- itself arithmetic: `p + (((long){0} * 2) * 0)` is 8, `p + (((unsigned
    -- long){0} * 2) * 0)` 1.)
    let atom : Bool := offsetInert st a && !((intConvs a).2.rawNode matches .arith .. | .unary ..)
    let rec go (widened : Bool) : List (ConvKind × CType × CType) → Option Bool
      | [] =>
        match intInfo? st c.ty.ty with
        | none => none
        | some (w, _) =>
          if w < ptrBits then some false
          else if !atom || sz.isNone then none
          else if sz == some 1 then some false else some true
      | (k, f, t) :: r =>
        if k matches .toBool then some true else
        match intInfo? st f, intInfo? st t with
        | some (wf, _), some (wt, _) =>
          if wt < wf then (if widened then none else some true) else go (widened || wt > wf) r
        | _, _ => none
    go false convs
  | _ =>
    -- (`amb`: below a cast to the type of its operand, an unsigned type as
    -- wide as a pointer, which GCC may tell from it.)
    let rec go' (amb : Bool) : List (ConvKind × CType × CType) → Option Bool
      | [] =>
        if amb then none else
        match sizeLike? st c.ty.ty with
        | none => none
        | some false => some true
        | some true =>
          let src : Option Bool := match z with
            | .and a => andSourceSizeLike st a
            | _ => some true
          match src, sz with
          | none, _ | _, none => none
          | some false, _ | _, some 1 => some true
          | some true, some _ => some false
      | (k, f, t) :: r =>
        if k matches .toBool then
          -- (Not through a promotion: `p + (_Bool)((short){0} & 0)` is 1.)
          if amb then none else
          match z with
          | .and a =>
            -- (Nor a comparison: `p + (_Bool)((i++ < 1) & 0)` is 1; Codex
            -- review.)
            if (intConvs a).1.isEmpty && !(compareLike a) then some false else none
          -- (An assignment of another value is moved out: `p + (_Bool)(i =
          -- 1)` is 1; Codex review.)
          | .assign v =>
            if (intInfo? st f).any (·.1 ≥ st.target.intWidth .int) then some (v != 0) else none
          | .mul _ => none
        else if f == t then
          match sizeLike? st f with
          | some false => go' amb r
          | some true => go' true r
          | none => none
        else some true
    go' false convs

/-- Whether GCC 14 moves a side effect of the integer offset `e` of a
pointer addition out of the addition, as a comma expression around it,
which makes the alignment of what the pointer points to 1, as for `(f (),
p)` (black-box tests, #458; `ptrAlignAt`), with `sz` the size of the
pointer's target (`none` for a variable length array) and `outer` the
integer conversions above `e` (from the innermost): `some true` for a
comma expression whose left operand has side effects (`p + (i++, 0)`, `p +
(f (), i)`; or whose right operand is one, `(0, (i++, 0))`), and a
conditional whose condition has side effects and whose arms are the same
integer constant (`p + (i++ ? 0 : 0)`), each converted or not, in any
type; for `a & 0`, `a * 0` and an assignment of a constant, as the types
of the operands and the conversions above them say (`zeroHoists`, #555:
`p + (i = 0)`, `p + (i++ & 0)` and `p + ((long){0} * 0)` are 1, `p + (ul =
0)`, `p + ((unsigned long){0} & 0)` and `p + i++ * 0` are 8; `none` for
another value of a type other than an integer type assigned, `p + (i =
3.0)`, which GCC moves out); `some false` for an offset without side
effects, the value of an object (`vi`, a volatile one), an increment, a
compound assignment, a call, a statement expression, an assignment of
another value, a product, quotient, left shift, inclusive or, negation,
complement or `&&` of operands whose side effects no folding moves out
(`offsetInert`), and, of other operands, not converted, `&&`, an inclusive
or or a complement in a type as wide as a pointer or narrower, and a
product, quotient, left shift or negation in a narrower type (`p + ((i++,
0) * 2)`, `p + -(i = 0)`, `p + ((int){0} & 0) * 2`, `p + ((l = 0) | 0)`, `p
+ ~((long){0} & 0)` are 8, but `p + ((l = 0) * 2)`, `p + -((long){0} & 0)`
and `p + (char)((i = 0) * 2)` are 1); `none` for the other operators with
operands that have side effects, which GCC folds in ways the frontend does
not follow (`p + ((i++, 0) + 1)` is 1, `p + (1 + (i++, 0))` and `p + (i++
& 1)` are 8). An offset whose only side effects are those GCC alone counts
(a compound literal, `sizeof` of a variable length array) is not moved
out, but for the forms above: `p + sizeof (vla)`, `p + ((int){0} + 1)`, `p
+ ((int){0} == 0)` and `p + ((int){0} & 1)` are 8, and arithmetic with an
operand that GCC may fold is `none` (`p + ((sizeof (vla) & 0) + 1)` and `p +
(0 & (__int128){0})` are 1, `p + (((unsigned long){0} & 0) + 0)` and `p +
(0 & (int){0})` 8; Codex review). -/
partial def offsetHoistsIn (st : State) (sz : Option Nat) (outer : List (ConvKind × CType × CType))
    (e : AExpr) : Option Bool :=
  if !hasSideEffects e (gcc := true) then some false else
  let plain := hasSideEffects e
  let ice (x : AExpr) : Option Int := ((evalIntConstExpr st x.toAstConst).run false).toOption.map (·.1)
  let effects (x : AExpr) : Bool := hasSideEffects x (gcc := true)
  let (own, c) := intConvs e
  let convs := own ++ outer
  let narrow : Bool := (intInfo? st c.ty.ty).any (·.1 < 8 * st.target.pointer.size)
  let ptrWide : Bool := (intInfo? st c.ty.ty).any (·.1 == 8 * st.target.pointer.size)
  -- The operand of a mask or a product by 0: its side effects as GCC counts
  -- them (`gccEffects`: none for a call of a `const` function, which GCC
  -- folds away with the operation, `p + (cf () & 0)` being 8), and `none`
  -- for one with a conditional or a logical operator, whose arms GCC may
  -- discard (`p + ((0 ? i++ : 0) & 0)` is 8; Codex review).
  let zeroOp (a : AExpr) (z : ZeroForm) : Option Bool :=
    if !shortCircuitFree a then none else
    match gccEffects st a with
    | some true => zeroHoists st sz convs c z
    | some false => some false
    | none => none
  let zero : Option (Option Bool) := match c.rawNode with
    | .arith .bitAnd _ a b _ => if ice b == some 0 && effects a then some (zeroOp a (.and a)) else none
    | .arith .mul _ a b _ =>
      if ice b == some 0 && effects a then some (zeroOp a (.mul a))
      else if ice a == some 0 && effects b then some (zeroOp b (.mul b)) else none
    | .assign l r =>
      if (stripParens l).unparen.rawNode matches .bitField .. then none
      else (ice r).map fun v => zeroHoists st sz convs c (.assign v)
    | _ => none
  match zero with
  | some r => r
  | none =>
  match c.rawNode with
  | .conv .lvalue .. => some false
  -- A conversion from a type other than an integer type.
  | .conv _ x _ _ _ => offsetHoistsIn st sz [] x
  | .comma l r =>
    match gccEffects st l with
    | some true => some true
    | some false => offsetHoistsIn st sz convs r
    | none => none
  -- (A store to a bit-field is not moved out: `p + (s.f = 1)` is 8.)
  | .assign l r =>
    if (stripParens l).unparen.rawNode matches .bitField .. then some false
    else if (match (stripParens r).unparen.rawNode with
        | .conv _ x _ _ _ => !x.ty.ty.isInteger
        | _ => !r.ty.ty.isInteger) then none
    else some false
  | .cond c' a b =>
    if gccEffects st c' != some false then
      if gccEffects st c' == none then none else
      match ice a, ice b with
      | some u, some v => if u == v then some true else some false
      | _, _ => none
    else if offsetHoistsIn st sz convs a == some false && offsetHoistsIn st sz convs b == some false then
      some false
    else none
  | .incDec .. | .compoundAssign .. | .call .. | .stmtExpr .. | .stmtExprValue .. => some false
  | .arith .mul _ a b _ | .arith .div _ a b _ | .arith .shl _ a b _ | .arith .bitOr _ a b _ =>
    if offsetInert st a && offsetInert st b then some false
    else if convs.isEmpty && (narrow || ((c.rawNode matches .arith .bitOr ..) && ptrWide)) then some false
    else none
  | .unary op _ x =>
    if offsetInert st x then some false
    else if convs.isEmpty && (narrow || (op == .bitNot && ptrWide)) then some false else none
  | .logAnd a b =>
    if offsetInert st a && offsetInert st b then some false
    else if convs.isEmpty then some false else none
  -- Side effects only GCC counts (`hasSideEffects`' `gcc`): those of a
  -- compound literal or of `sizeof` of a variable length array.
  | .vlaSizeof .. | .vlaSizeofExpr .. => if plain then none else some false
  -- (Not `0 & (__int128){0}`, which is 1, where `0 & (int){0}` is 8.)
  | .arith .. | .cmp .. => if plain then none else if offsetInert st c then some false else none
  | _ => none

/-- `offsetHoistsIn` for the offset `e` of a pointer addition whose target
has the size `sz` (`none` for a variable length array). -/
def offsetHoists (st : State) (sz : Option Nat) (e : AExpr) : Option Bool :=
  offsetHoistsIn st sz [] e

/-- Whether the pointer `b` is, or may be, one GCC makes a comma expression
whose left operand has side effects (#541): such a comma expression (or
one whose right operand is), a compound assignment whose offset has side
effects (`p += (i = 0)`, `ptrAlignAt`), either converted (`(long *)`,
`(char *)`) or with an offset added that GCC may move out
(`offsetHoists`) or not (`&((p += (i = 0)) + 1)[1]` and `&((p + (i = 0))
+ 1)[1]` are 1 for `long *p` in GCC 14 and 11), or a conditional with such
an arm, whose folding the frontend does not follow (`&(c ? (i++, p) :
q)[0]` and `&(1 ? (i++, p) : q)[0]` are 1); of a conditional whose
condition is an integer constant expression, only the arm it selects
counts (`&(0 ? (i++, p) : q)[0]` is 8; Codex review). An offset kept in
place only because GCC does not convert it counts (`offsetHoists` without
the size of the target: `&(p + (ul = 0))[1]` is 1; #555), as GCC merges it
with the subscript's addition. `opensSubscript` then leaves each value. -/
partial def effectsMoved (s : State) (b : AExpr) : Bool :=
  let ice (x : AExpr) : Option Int := ((evalIntConstExpr s x.toAstConst).run false).toOption.map (·.1)
  match (stripParens b).unparen.rawNode with
  | .comma l r => gccEffects s l != some false || effectsMoved s r
  | .ptrCompoundAssign _ o .. | .vmPtrCompoundAssign _ o .. => gccEffects s o != some false
  | .conv k x _ _ _ => !(k matches .lvalue) && effectsMoved s x
  | .ptrAdd q i _ _ | .vmPtrAdd q i _ _ => effectsMoved s q || offsetHoists s none i != some false
  | .cond c x y =>
    match ice c with
    | some v => effectsMoved s (if v != 0 then x else y)
    | none => effectsMoved s x || effectsMoved s y
  | _ => false

/-- Whether the address of the subscript of a pointer whose pointer operand
is `q` (a `ptrAdd`) is taken as the pointer plus the index (#458): when the
index has a side effect GCC moves out of the addition, or may have one
(`offsetHoists`, without the size of the target, so that an index kept
in place only because GCC does not convert it opens the subscript,
whose addition GCC may merge with another: `&p[ul = 0] + 1` is 1; #555),
or is a comma expression (`offsetComma`), or the pointer is a comma
expression (`&(0, a)[0]` is 1). Otherwise it is the address of
an object of the element's type, whatever the pointer (`&(p++)[i]` and
`&(c ? p : q)[i]` are 8 for `long *p, *q`), but where GCC makes the
pointer a comma expression with side effects (`effectsMoved`). -/
def opensSubscript (s : State) (q : AExpr) : Bool :=
  match (stripParens q).unparen.rawNode with
  | .ptrAdd b i _ _ =>
    offsetHoists s none i != some false || offsetComma i ||
      (stripParens b).unparen.rawNode matches .comma .. || effectsMoved s b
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
        let hoists := offsetHoists s (some sz) i
        -- An offset kept in place only because GCC does not convert it, or
        -- because the target's size is 1 (`zeroHoists`: `p + ((unsigned
        -- long){0} & 0)` and `p + (ul = 0)` are 8), may be moved out when
        -- GCC merges the addition with another one beside it, which is
        -- refused, but for one of 0 (`p + (ul = 0) + 1`, `p + i + (ul = 0)`,
        -- `&p[ul = 0] + 1` and `&(p + 1)[ul = 0]` are 1, `p + (ul = 0) - 1`
        -- and `p + (ul = 0) + 0` 8; #555). Additions of 0 between are looked
        -- through (`p + (ul = 0) + 0 + 1` is 1; Codex review), and one below
        -- is refused whatever its offset.
        let hoists :=
          if hoists != some false || offsetHoists s none i != none then hoists else
          let parent := match (acc.toList.reverse.dropWhile
              (·.1 matches .amp false | .add (some 0) _ _)).head? with
            | some (.add .., _) => true
            | _ => false
          let child : Bool := match (stripParens q).unparen.rawNode with
            | .ptrAdd .. | .vmPtrAdd .. => true
            | .addrOf x => match (stripParens x).unparen.rawNode with
              | .deref r _ => ((stripParens r).unparen.rawNode matches .ptrAdd .. | .vmPtrAdd ..)
              | _ => false
            | _ => false
          if parent || child then none else hoists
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
      -- (A run whose offsets add up to 0 is gone before GCC merges: the
      -- merged addition keeps the type of the one above it, `*(char *)
      -- ((char *)(p + 0) + 1)` is 1 for `long *p`, #462.)
      else mergeRuns wild forAlign (rest.drop n) (i + convs + n) t'
        (if offsetZero (some u) then start else i + convs)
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

/-- Whether the step `k` of a walk is the address of a subscript of a
pointer, `&q[i]`, which GCC takes as `q + i`. -/
def ptrSubStep (k : PtrStep × AExpr) : Bool :=
  k.1 matches .amp true && match (stripParens k.2).unparen.rawNode with
    | .addrOf x => match (stripParens x).unparen.rawNode with
      | .deref q true => !arraySubscript q
      | _ => false
    | _ => false

/-- Whether the steps `l` (from where a walk stops) have, in a chain of
additions, addresses of subscripts of pointers, conversions, decays and
`&*`, a conversion to another type or a decay with an addition both above
and below it, which GCC merges across it (`*((short *)(p + i) + 1)` is 8
for `long *p`, #462), by rules the frontend follows only for constant
offsets (`mergeRuns`). -/
def convBetweenAdds (l : List (PtrStep × AExpr)) : Bool :=
  let chain := l.takeWhile fun k => k.1 matches .add .. | .conv | .decay | .amp false || ptrSubStep k
  let isAdd (k : PtrStep × AExpr) : Bool := k.1 matches .add .. || ptrSubStep k
  let isConv (k : PtrStep × AExpr) : Bool := k.1 matches .decay || (k.1 matches .conv && match k.2.rawNode with
    | .conv _ x _ _ _ => !CType.same x.ty.ty k.2.ty.ty
    | _ => true)
  let rest := chain.dropWhile (!isAdd ·)
  let rest := rest.dropWhile (!isConv ·)
  !rest.isEmpty && rest.any isAdd

/-- Whether the step `k` is a conversion to another type (`CType.same`) or
a decay. -/
def realConvStep (k : PtrStep × AExpr) : Bool :=
  k.1 matches .decay || (k.1 matches .conv && match k.2.rawNode with
    | .conv _ x _ _ _ => !CType.same x.ty.ty k.2.ty.ty
    | _ => true)

/-- Whether a walk has the address of a subscript of a pointer (`&q[i]`,
which GCC takes as `q + i`, but the walk as the address of an element) in
a run of additions (with `&*` and casts to the same type) whose offsets
add up to 0, or may (`addRun`), next to a conversion GCC then folds with
what is on its other side: one below the run (`*(char *)&((char *)pa)[-1]
+ 1` is 8 for `long (*pa)[2]`), or one above it with an addition above
it (`((short *)(&p[1] - 1))[4]` is 2 for `long *p`), #462; below one at
the index `j`, where the walk stops, `convOverAdd` follows. -/
def subRunCancels (steps : Array (PtrStep × AExpr)) (base : AExpr) (j : Nat) : Bool := Id.run do
  let l := steps.toList
  let inRun (k : PtrStep × AExpr) : Bool :=
    k.1 matches .add .. | .amp false || ptrSubStep k || (k.1 matches .conv && !realConvStep k)
  for h : s in [0:l.length] do
    if !ptrSubStep l[s] then continue
    -- The run around it.
    let mut lo := s
    while lo > 0 && inRun l[lo - 1]! do lo := lo - 1
    let mut hi := s
    while hi + 1 < l.length && inRun l[hi + 1]! do hi := hi + 1
    let run := ((l.drop lo).take (hi + 1 - lo)).map (·.1)
    let adds := run.filter (· matches .add ..)
    let (_, t, w) := addRun adds
    if !(offsetZero t || w) then continue
    let below : Bool := match l[hi + 1]? with
      | some k => realConvStep k
      | none => (stripParens base).unparen.rawNode matches .conv .arrayDecay .. ||
        match (stripParens base).unparen.rawNode with
        | .conv .lvalue y _ _ _ => !y.ty.quals.isNone
        | _ => false
    let above : Bool := lo > 0 && realConvStep l[lo - 1]! &&
      ((l.take (lo - 1)).reverse.takeWhile (fun k => inRun k || realConvStep k)).any (·.1 matches .add ..)
    -- (One where the walk stops, `convOverAdd` follows below it.)
    if (below && s != j) || above then return true
  return false

/-- Whether a typedef name (`QualType.written`) appears anywhere in `q`. -/
partial def anyWritten (q : QualType) : Bool :=
  q.written.isSome || match q.ty with
    | .pointer t | .array t _ => anyWritten t
    | .function (.mk r ps _ _) => anyWritten r || ps.any anyWritten
    | _ => false

/-- Whether the types `a` and `b`, which are the same type (`CType.same`),
are the same type for GCC, which tells typedef names apart at every level
(`L *` and `long *` differ, for `typedef long L`): `some false` where a
level has a typedef name in one and not the other, or two different ones;
`none` where both have the same name (a typedef of that name in another
scope is another type) or a function type has one; otherwise `some true`. -/
partial def namesAgree (a b : QualType) : Option Bool :=
  match a.written, b.written with
  | some x, some y => if x == y then none else some false
  | none, none =>
    match a.ty, b.ty with
    | .pointer x, .pointer y | .array x _, .array y _ => namesAgree x y
    | .function _, .function _ => if anyWritten a || anyWritten b then none else some true
    | .atomic .., _ | _, .atomic .. => none
    | _, _ => some true
  | _, _ => some false

/-- Whether GCC 14 takes the pointer type `c` (the type of a conversion) as
the type `ty` of the pointer `Y` a converted addition steps, in moving the
conversion into the addition (`convOverAdd`), as black-box tests of GCC 14
find it (#462): `(long *)((char *)p + 8)` is `p + 1` for `long *p`, not for
`L *p` or `long *restrict p` (`typedef long L`), nor `(L *)` for `long *p`
(but `(LP)`, for `typedef long *LP`, is, and `(LP)` is not for `LP p`): the
type of `Y` must have no qualifier and no typedef name at the top, and be
`c` with the typedef names below the top. `none` where the frontend cannot
tell: a typedef name at the top of `ty` (which the parameter adjustment
gives a pointer GCC does not name, `A a` for an array type `A`), the same
typedef name in both, an atomic type, and every case after a `typeof` of
an expression has been typed (`State.typeofExprSeen`), whose type drops the
name at the top. -/
def gccSameType? (st : State) (c ty : QualType) : Option Bool :=
  if !c.ty.isPointer then some false
  else if ty.ty.isAtomic then none
  else if !CType.same c.ty ty.ty then some false
  else if !ty.quals.isNone || ty.quals.align != 0 then some false
  else if st.typeofExprSeen || ty.written.isSome then none
  else match c.ty, ty.ty with
    | .pointer x, .pointer y => namesAgree x y
    | _, _ => none

/-- The pointer `Y` a converted addition steps (`convOverAdd`), at the
bottom of a walk (`ptrWalk`): its type as GCC has it, and the alignment
of what it points to; `none` for a pointer whose type the frontend cannot
tell so. The value of an object, its declared type (with its qualifiers
and typedef name: `long *restrict p` is not a `long *` there); a call, its
result type; `&x`, a pointer to `x`'s type; an array `a` decayed, which
GCC takes as `&a` converted, a pointer to the array's type
(`(long (*)[4])((char *)a + 8)` is `&a + 8` for `long a[4]`); an
assignment, a compound assignment, an increment or a decrement of an
unqualified object, its declared type (`*(char *)(long *)((char *)(p = q)
+ 8)` is 8), with 1 for an assignment of a constant (`isConst`, as
`assignedConstant?`: `*(char *)(long *)((char *)(p = a) + 8)` is 1; but
not converted, the caller refuses it, `*(char *)((long *)(p = &x) - 4)` is
8), and none where the frontend cannot tell whether it is one, `p = a + i -
i`). -/
def convAddBase? (st : State) (isConst : AExpr → Option Bool) (base : AExpr) : Option (QualType × Nat) :=
  let b := (stripParens base).unparen
  let ofType (t : QualType) : Option (QualType × Nat) := match t.ty with
    | .pointer q => some (t, pointeeAlign st q)
    | _ => none
  let unqual (l : AExpr) : Bool := l.ty.quals.isNone && l.ty.quals.align == 0
  match b.rawNode with
  | .conv .lvalue y _ _ _ =>
    match (stripParens y).unparen.rawNode with
    | .var _ | .member .. | .deref .. => ofType y.ty
    | _ => none
  -- (The declared result type, with its typedef name, which the call's
  -- type drops: `*(char *)(long *)((char *)f () + 1)` is 1 for `LP f
  -- (void)`, `typedef long *LP`.)
  | .call _ _ (.mk ret ..) _ =>
    if b.ty.quals.isNone && b.ty.quals.align == 0 && CType.same ret.ty b.ty.ty then
      ofType (.mk ret.ty {} ret.written)
    else none
  | .addrOf _ => ofType b.ty
  | .conv .arrayDecay y _ _ _ =>
    match (stripParens y).unparen.rawNode with
    | .var _ | .member .. => some (.mk (.pointer y.ty) {} none, pointeeAlign st y.ty)
    | _ => none
  | .assign l r =>
    if !unqual l then none else match isConst r with
      | some c => (ofType l.ty).map fun (t, v) => (t, if c then 1 else v)
      | none => none
  | .ptrCompoundAssign l .. | .ptrIncDec _ _ l _ => if unqual l then ofType l.ty else none
  | _ => none

/-- Every alignment GCC may give what the pointer whose walk is `steps` and
`base` points to, in a fold the frontend does not follow: 1, and that of
the target of each pointer type along the walk (`unsure`, widened). -/
partial def walkAligns (st : State) (steps : Array (PtrStep × AExpr)) (base : AExpr) : Array Nat := Id.run do
  let mut out : Array Nat := #[1]
  let push (out : Array Nat) (v : Nat) : Array Nat := if out.contains v then out else out.push v
  for (_, e) in steps do
    if let .pointer t := e.ty.ty then out := push out (pointeeAlign st t)
  if let .pointer t := base.ty.ty then out := push out (pointeeAlign st t)
  let b := (stripParens base).unparen
  match b.rawNode with
  | .conv .lvalue y _ _ _ =>
    if let .pointer t := y.ty.ty then out := push out (pointeeAlign st t)
  | .conv .arrayDecay y _ _ _ => out := push out (pointeeAlign st y.ty)
  -- (A comma expression's right operand, which GCC may look into.)
  | .comma _ r =>
    let (rs, rb) := ptrWalk st r
    for v in walkAligns st rs rb do out := push out v
  | _ => pure ()
  return out

/-- Whether `a` is the address of a subscript of a pointer (`&Q[i]`, not of
an array) whose pointer `Q`'s walk (`ptrWalk`) ends at a comma expression
whose right operand is an addition or an address, of another type
(`(char *)(0, p + 1)`, `(char *)(0, &p[1])` for `long *p`) but not an
address constant (`isConst`: `(char *)(0, &x)` is 1), which GCC moves the
conversions into (#462). -/
def subOfCommaAdd (st : State) (isConst : AExpr → Bool) (a : AExpr) : Bool :=
  let addOrAddr (r : AExpr) : Bool :=
    match (stripParens r).unparen.rawNode with
    | .ptrAdd .. | .addrOf _ => true
    | _ => false
  let ofBase (b : AExpr) : Bool :=
    let c := (ptrWalk st b).2.unparen
    match c.rawNode with
    | .comma _ r => !CType.same b.ty.ty c.ty.ty && addOrAddr r && !isConst r
    | _ => false
  match (stripParens a).unparen.rawNode with
  | .addrOf x =>
    match (stripParens x).unparen.rawNode with
    | .deref q _ =>
      match (stripParens q).unparen.rawNode with
      | .ptrAdd b .. => !arraySubscript q && ofBase b
      | _ => false
    | _ => false
  | _ => false

/-- Whether the steps `steps` of a walk that ends at an assignment end with
an addition to it, and a conversion GCC does not strip (to another pointer
type) lies between two additions that are not 0, which GCC merges across
it (`mergeRuns`, #462). -/
def mergedOverAssign (steps : Array (PtrStep × AExpr)) : Bool := Id.run do
  let some (.add .., _) := steps.back? | return false
  let nonzero (k : PtrStep) : Bool := match k with
    | .add b _ _ => !offsetZero b
    | _ => false
  let realConv (e : AExpr) : Bool := match e.unparen.rawNode with
    | .conv _ x _ _ _ => !CType.same e.ty.ty x.ty.ty
    | _ => false
  let l := steps.toList
  for h : k in [0:l.length] do
    if l[k]!.1 matches .conv && realConv l[k]!.2 then
      if (l.take k).any (nonzero ·.1) && (l.drop (k + 1)).any (nonzero ·.1) then return true
  return false

/-- GCC 14's folding of conversions over a pointer addition whose pointer is
itself converted (black-box tests of GCC 14 at `-O0` and `-O2`, #462), for
the alignment of what the pointer points to: the run of additions at the
index `start` of `steps` (an addition, or the address of a subscript of a
pointer, `&q[i]`, which is `q + i`), with the conversions `upper` above it
(their types, from the bottom up). GCC moves each conversion over the
addition into it, onto the pointer `Y` the conversions below the run
convert (the decay of an array `*Q` is `Q` converted, and an array `a`
decayed is `&a` converted), until one converts to the type of `Y`
(`gccSameType?`), where the addition becomes one to `Y`: the alignment of
what `Y` points to (`*(char *)(long *)((char *)p + 8)` is 8 for `long *p`,
as `*(char *)(long *)(short *)((char *)p + 8)` and `*(char *)(void *)(long
*)((char *)p + i)` are). Otherwise the addition has the type of the
topmost conversion, whose target's alignment it gives
(`*(char *)(int *)((char *)p + 8)` is 1). A run whose offsets add up to 0
is `Y` (`*(char *)(int *)&((char *)p)[0]` is 8); with `zero`, a run that
may be folded to one (`addRun`) is either. `none` when the run's pointer is
not converted, which the caller follows as before; every value
(`walkAligns`) when what is below the conversions is not a pointer whose
type the frontend knows (`convAddBase?`; another addition, `(char *)(p +
i) + 1`, which GCC merges, or `&a[1]`). -/
def convOverAdd (st : State) (isConst : AExpr → Option Bool) (steps : Array (PtrStep × AExpr)) (base : AExpr)
    (upper : List QualType) (start : Nat) (zero : Bool) : Option (Array Nat) := Id.run do
  let wide := walkAligns st steps base
  -- The run: additions, and the addresses of subscripts of pointers
  -- (`&q[i]`, `q + i`) and `&*` between them.
  let ptrSub := ptrSubStep
  let l := steps.toList.drop start
  let run := l.takeWhile fun k => k.1 matches .add .. | .amp false || ptrSub k
  -- (Without the `&*` at its end, which belong below it.)
  let run := (run.reverse.dropWhile (·.1 matches .amp false)).reverse
  let n := run.length
  let kinds := (run.filter (·.1 matches .add ..)).map (·.1)
  if kinds.isEmpty then return none
  -- Below it: conversions, decays, `&*`, and additions of 0, which GCC
  -- drops (`(char *)(pa + 0) + 8`).
  let lower := (l.drop n).takeWhile fun k => k.1 matches .conv | .decay | .amp false | .add (some 0) _ (some false)
  let atBase := start + n + lower.length == steps.size
  -- GCC converts an array decayed (`&a`), and the value of a qualified
  -- pointer object to the unqualified type: `*(char *)(rp + 1)` is 1 for
  -- `long *restrict rp`, as `*(char *)(lcp + 1)` for `long *const lcp`
  -- (but `*(char *)&rp[1]` is 8: a subscript does not convert it, and a
  -- run with one is not followed).
  let b := (stripParens base).unparen
  let qualRead := lower.all (·.1 matches .amp false | .add ..) && match b.rawNode with
    | .conv .lvalue y _ _ _ => !y.ty.quals.isNone
    | _ => false
  let viaSub := match start, steps[start - 1]? with
    | 0, _ => false
    | _, some k => ptrSub k
    | _, none => false
  -- (A run that cancels, with subscripts in it, which the caller has not
  -- passed: what is above it is not followed, `((int *)(&p[1] - 1))[1]`
  -- is 4 for `long *p`.)
  if offsetZero (addRun kinds).2.1 && !zero then return some wide
  if qualRead && (viaSub || run.any ptrSub) then
    return if viaSub && n == 1 then none else some wide
  let implicit := atBase && (qualRead || b.rawNode matches .conv .arrayDecay ..)
  if !(implicit || lower.any (·.1 matches .conv | .decay)) then return none
  if !atBase then return some wide
  let some (ty, val) := convAddBase? st isConst base | return some wide
  -- Whether the conversions below convert `Y` to another type for GCC, as
  -- GCC folds them into one: none that ends at `Y`'s type (`(long *)p`, or
  -- `(long *)(char *)p`, for `long *p`, is `p`), and where the frontend
  -- cannot tell (`(L *)p`), every value.
  let real : Option Bool := match lower.head? with
    | none => some true
    | some (_, e) =>
      if !CType.same e.ty.ty ty.ty then some true
      else match gccSameType? st e.ty ty with
        | some true => some false
        | _ => none
  match real with
  | none => return some wide
  -- An addition to `Y` itself; but not to an assignment of a constant,
  -- `*(char *)((long *)(p = &x) - 4)` is 8 where `*(char *)(p = &x)` is 1.
  | some false =>
    return some (match b.rawNode with
      | .assign _ r => if isConst r != some false then wide else #[val]
      | _ => #[val])
  | some true => pure ()
  let (_, t, w) := addRun kinds
  let mut out : Array Nat := #[]
  let push (out : Array Nat) (v : Nat) : Array Nat := if out.contains v then out else out.push v
  if !offsetZero t then
    match upper with
    | [] =>
      -- No conversion over the addition: it keeps its type.
      let addTy : Option CType := steps[start]?.map (·.2.ty.ty)
      match addTy with
      | some (CType.pointer q) => out := push out (pointeeAlign st q)
      | _ => return some wide
    | _ =>
      let topTy : Option CType := (upper.reverse.find? (·.ty.isPointer)).map (·.ty)
      let top : Nat := match topTy with
        | some (CType.pointer q) => pointeeAlign st q
        | _ => 1
      let rs := upper.map (gccSameType? st · ty)
      if rs.any (· == some true) then out := push out val
      else if rs.any (·.isNone) then
        out := push out val
        out := push out top
      else out := push out top
  if zero && (offsetZero t || w) then out := push out val
  return some out

/-- Whether the integer expression `e` is an integer constant expression
once a comma expression in it is taken as its right operand, where GCC 14
moves the comma expression out of an offset (`ptrAlignAt`): a comma
expression whose right operand is one (`(i, 0)`, `(i, (j, 0))`), converted
to an integer type or not (`(long) (i, 1)`), or such a one plus or minus an
integer constant expression (`(i, 0) + 1`). Not otherwise (black-box tests
of GCC 14, #462: `*(char *)(long *)(&x + O)` is 1 for a static `long x`
with `O` `(i, 0) + 1`, `(long) (i, 1) + 1` or `(i, 1) - 1`, but 8 with
`1 + (i, 0)`, `(i, 1) * 1`, `-(i, 1)`, `~(i, 1)`, `(long) ((i, 1) + 1)` or
`(i, 1) + 1 + 1`). -/
partial def iceModuloCommas (st : State) (e : AExpr) : Bool :=
  let ice (e : AExpr) : Bool := ((evalIntConstExpr st e.toAstConst).run false).toOption.isSome
  let rec commaICE (e : AExpr) : Bool := match (stripParens e).unparen.rawNode with
    | .comma _ r => ice r || commaICE r
    | .conv _ x _ _ _ => x.ty.ty.isInteger && commaICE x
    | _ => false
  let sum (e : AExpr) : Bool := match (stripParens e).unparen.rawNode with
    | .arith .add _ a b _ | .arith .sub _ a b _ => commaICE a && ice b
    | _ => false
  ice e || commaICE e || sum e || match (stripParens e).unparen.rawNode with
    -- (The offset's own conversion, which no cast wrote.)
    | .conv _ x false _ _ => x.ty.ty.isInteger && sum x
    | _ => false

/-- Whether, above the run of additions at the index `j` of `steps` (with
constant offsets), a constant addition across a conversion makes the sum
0 with additions still above it (`ptrAlignAt`). -/
def mergeCancels (steps : Array (PtrStep × AExpr)) (j : Nat) : Bool := Id.run do
  let (_, t, _) := addRun ((steps.toList.drop j).map (·.1))
  let some t := t | return false
  let mut acc := t
  let mut k := j
  while k > 0 do
    k := k - 1
    match steps[k]!.1 with
    | .conv | .decay | .amp false => pure ()
    | .add (some b) _ _ =>
      acc := acc + b
      if offsetZero (some acc) && (steps.toList.take k).any (·.1 matches .add ..) then return true
    | _ => return false
  return false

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

/-- The function a call's callee `f` names (`f`, `(f)`, decayed), with its
index if found: its name. -/
def namedCallee? (st : State) (f : AExpr) : Option (Option Nat × String) :=
  match (stripParens f).unparen.rawNode with
  | .conv .functionDecay g _ _ _ => match (stripParens g).unparen.rawNode with
    | .var (.global sym n?) =>
      let byKey := linkKeyIdx? true st.functions.size sym
      let i? := byKey <|> (List.range st.functions.size).find? (st.functions[·]!.symbol == sym)
      (n? <|> i?.bind fun i => st.functions[i]?.map (·.name)).map (i?, ·)
    | _ => none
  | _ => none

/-- Record, for the call `r` just typed, the alignment of its value that
the visible declarations of the function it names give
(`State.callResultAligns`, `Scope.resultAligns`; #548), while they are
visible. -/
def noteCallResultAlign (r : AExpr) : ElabM Unit := do
  let e := r.unparen
  let .call f .. := e.rawNode | return
  let st ← get
  let some (some i, n) := namedCallee? st f | return
  if let some a ← visibleResultAlign? n i then
    modify fun s => { s with callResultAligns := s.callResultAligns.insert e.loc a }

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
  an assignment of a constant (`assignedConstant?`: `p = &x`, `p = 0`)
  and for a compound assignment whose offset has side effects
  (`gccEffects`: `*(char *)(p += (i = 0))`, which GCC makes a comma
  expression, below; #541);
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
- conversions over an addition to a pointer converted, which GCC moves
  into the addition (`convOverAdd`, #462), also above a comma expression
  without side effects, onto its right operand; an addition to a pointer
  converted from another addition (`convBetweenAdds`), an offset that is a
  comma expression without side effects, and constant additions that
  cancel part of the way across a conversion (`mergeCancels`), which GCC
  folds by rules the frontend follows only in part: each value
  (`walkAligns`), but where noted. -/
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
    -- (A compound assignment to a pointer whose offset has side effects is
    -- one too: GCC 14 and 11 make it a comma expression, `*(char *)(p +=
    -- (i = 0))` and `*(char *)((p += f ()) + 1)` are 1 for `long *p`, #541.)
    let effects? : Option AExpr := match (stripParens base).unparen.rawNode with
      | .comma l _ | .ptrCompoundAssign _ l .. | .vmPtrCompoundAssign _ l .. => some l
      | _ => none
    if let some l := effects? then
      match gccEffects st l with
      | some true => hoisted := some true
      | none => hoisted := none
      | some false => pure ()
  match hoisted with
  | some true => return #[1]
  | none => return unsure
  | some false => pure ()
  -- An offset that is a comma expression without side effects, which GCC
  -- moves out of the addition (`p + (i, 0)` is `(i, p + 0)`, #462): as
  -- before (an offset that does not fold) where that gives what GCC does,
  -- for the value of an object or of a call stepped with no conversion
  -- below; 1 for an address constant stepped by constants (`*(char *)(&x
  -- + (i, 0))` is 1 for a static `x`, as `*(char *)(a + (i, 1))` for a
  -- static array); otherwise every value (`*(char *)(la + (i, 0))` is 8
  -- for an automatic array `la`).
  let region := (steps.toList.drop j).takeWhile (fun k => !(k.1 matches .amp true) || ptrSubStep k)
  let offsetOf (e : AExpr) : Option AExpr := match (stripParens e).unparen.rawNode with
    | .ptrAdd _ i _ _ => some i
    | _ => none
  let commaAdd (k : PtrStep × AExpr) : Bool := k.1 matches .add .. && (offsetOf k.2).any offsetComma
  if region.any commaAdd then
    let atBase := j + region.length == steps.size
    let b := (stripParens base).unparen
    -- (A cast to the same type for GCC is none, `gccSameType?`.)
    let noConv := region.all fun (k, e) => !(k matches .decay) && (!(k matches .conv) || match e.rawNode with
      | .conv _ x _ _ _ =>
        let xt := match (stripParens x).unparen.rawNode with
          | .conv .lvalue y _ _ _ => y.ty
          | _ => x.ty
        CType.same x.ty.ty e.ty.ty && gccSameType? st e.ty xt == some true
      | _ => false)
    -- (Two such offsets make a comma expression in another, which GCC
    -- does not look through: `*(int *)(p + (i, 0) + (i, 0))` is 4.)
    let plain := atBase && noConv && (steps.toList.filter commaAdd).length == 1 && match b.rawNode with
      | .conv .lvalue y _ _ _ => y.ty.quals.isNone
      | .call .. => true
      | _ => false
    let constOffsets := region.all fun (k, e) => !(k matches .add ..) || (offsetOf e).any (iceModuloCommas st)
    if !plain then
      if atBase && noConv && (ptrConst st base).isSome && constOffsets then return #[1]
      return walkAligns st steps base
  -- A constant addition merged across a conversion into the run at `j`
  -- (`mergeRuns`) after a part of it cancelled what is below: GCC merges
  -- the additions from the bottom up, and what is left above the
  -- conversion stays there (`*(char *)((const long *)(p - 1) + 1 - 8)` is
  -- 1 for `long *p`, #462): every value.
  if mergeCancels steps j then return walkAligns st steps base
  let isConst (r : AExpr) : Option Bool := assignedConstant? st r
  if subRunCancels steps base j then return walkAligns st steps base
  -- The types of the conversions above `j`, from the bottom up, without
  -- the additions merged into the run at `j` (`mergeRuns`), which GCC
  -- folds into it.
  let upper : List QualType :=
    ((steps.toList.take j).filter (·.1 matches .conv | .decay)).reverse.map (·.2.ty)
  if h : j < steps.size then
    match steps[j].1 with
    | .amp _ =>
      match (stripParens e).unparen.rawNode with
      | .addrOf x =>
        -- (Not of an addition to a pointer converted: `&((short *)p)[4]`
        -- is 1 and `&((short *)p)[0]` 8 in GCC 14 for `long *p`.) The
        -- address of a subscript of a pointer, `&q[i]`, is `q + i`, with
        -- the conversions above it (`convOverAdd`).
        let ptrSub := match (stripParens x).unparen.rawNode with
          | .deref q true => !arraySubscript q
          | _ => false
        if ptrSub then
          if let some vs := convOverAdd st isConst steps base upper (j + 1) true then return vs
        if addOverConv (belowE j) || convBetweenAdds (steps.toList.drop j) then
          return walkAligns st steps base
        return #[← typeAlignment x.ty pos]
      | _ => return unsure
    | .add .. =>
      -- A conversion over an addition to a pointer converted (#462).
      if !upper.isEmpty then
        if let some vs := convOverAdd st isConst steps base upper j false then return vs
      -- An addition to a pointer converted from an addition, which GCC
      -- merges (`*((short *)(p + i) + 1)` is 8 for `long *p`): every value.
      if convBetweenAdds (steps.toList.drop j) then return walkAligns st steps base
      if addOverConv (steps.toList.drop j) then
        let below := (steps.toList.drop j).map (·.1)
        let n := (below.takeWhile (· matches .add ..)).length
        let lowerN := ((below.drop n).takeWhile (· matches .conv | .decay | .amp false)).length
        if j + n + lowerN != steps.size then return walkAligns st steps base
      -- What the addition is to: a decayed array gives 1, other pointers
      -- the alignment of the target of the addition's type, but for an
      -- addition to a pointer converted to another pointer type, which
      -- GCC folds by rules not modelled here (`(short *)p + 4` and `(const
      -- long *)p + 1` are 1 in GCC 14 for `long *p`, `(short *)(p + i) +
      -- 1` is 8).
      let converted := addOverConv (steps.toList.drop j)
      let ofTarget : Array Nat := if converted then unsure else #[target]
      match (belowE j).find? (fun k => !(k.1 matches .add .. | .conv | .amp false)) with
      | some (PtrStep.decay, _) => return #[1]
      | some (PtrStep.amp true, a) =>
        -- (Not the address of a subscript of a pointer converted from a
        -- comma expression whose right operand is an addition or an
        -- address, which GCC moves the conversion into, folding on below
        -- it: `*((char *)&((char *)(0, p + 1))[0] + 1)` is 8 for `long
        -- *p`, #462. Every value.)
        let viaComma := subOfCommaAdd st (fun r => assignedConstant? st r == some true) a
        return if viaComma then walkAligns st steps base else ofTarget
      | some _ => return unsure
      | none =>
        match (stripParens base).unparen.rawNode with
        | .conv .arrayDecay .. => return #[1]
        | .conv .lvalue .. | .call .. | .addrOf _ | .conv .functionDecay .. => return ofTarget
        -- An assignment stepped, whatever it assigns (`(p = &x) + 1` is 8
        -- for `long *p`).
        | .assign .. | .ptrCompoundAssign .. | .vmPtrCompoundAssign .. => return ofTarget
        -- (Converted, what is below may be followed by GCC: `*(short *)
        -- ((short *)(0, q + i) - 1)` is 8 for `long *q`, #462.)
        | .comma .. => return walkAligns st steps base
        | _ => return if converted then walkAligns st steps base else unsure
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
      -- (Not after an addition to it that GCC merges with one across a
      -- conversion, which cancel: `*(char *)((char *)((p = &x) + 1) - 8)`
      -- is 8 for `long *p`, but `*(char *)((p = &x) + 1 - 1)` is 1, #462.
      -- Every value.)
      if assignedConstant? st r == some true && mergedOverAssign steps then return unsure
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
      -- Otherwise, with a left operand without side effects, GCC moves the
      -- conversions above the comma onto its right operand, whose walk
      -- goes on below them (#462): `*(char *)(long *)(0, (char *)p + 8)`
      -- and `*(char *)(long *)(0, (char *)p)` are 8 for `long *p`, as are
      -- `*(char *)(0, &p[1])` (the address of a subscript of a pointer is
      -- the pointer stepped) and `*(char *)(long *)(0, &((char *)p)[0])`;
      -- `*(char *)(0, &((char *)p)[8])` is 1. Conversions to the comma's
      -- own type are none, and leave the comma expression on top, which
      -- gives the target of its type (`*(char *)(0, &((char *)p)[0])` and
      -- `*(char *)(0, (char *)(p + 1) + 1)` are 1).
      let realUp : List (Option Bool) := upper.map fun c =>
        if !CType.same c.ty e.ty.ty then some true
        else if gccSameType? st c e.ty == some true then some false else none
      if effects == some false && !upper.isEmpty then
        let (rs, rb) := ptrWalk st r steps
        if !realUp.any (· == some true) then
          return if realUp.any (·.isNone) then walkAligns st rs rb else #[target]
        -- (A comma expression there is not followed: `*(short *)(0, (0,
        -- p))` is 2, `*(char *)(long *)(0, (0, (char *)p + 8))` 8.)
        if let .comma l' _ := (stripParens rb).unparen.rawNode then
          return if gccEffects st l' == some true then #[1] else walkAligns st rs rb
        -- (Nor through one an offset makes, `*(int *)(0, p + (i, 0))` is 4.)
        if (rs.toList.drop steps.size).any fun (k, e) => k matches .add .. && match (stripParens e).unparen.rawNode with
            | .ptrAdd _ o _ _ => offsetComma o
            | _ => false then
          return walkAligns st rs rb
        let rk := rs.map (·.1)
        -- (A right operand that may be an address constant may be 1.)
        let mayConst := !stmtExprRhs && (assignedConstant? st r).isNone &&
          (!((stripParens r).unparen.rawNode matches .ptrAdd ..) || addRun' rk.toList)
        let mut vs : Array Nat := if mayConst then #[1] else #[]
        for wild in (if (addRun' rk.toList) then [false, true] else [false]) do
          for v in ← ptrAlignAt rs rb (ptrStop rk wild true) pos do
            if !vs.contains v then vs := vs.push v
        return vs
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
    let name? := (namedCallee? st f).map (·.2)
    -- Where the visible declarations of the function named tell the
    -- alignment (`Scope.resultAligns`: the first of them that composes
    -- with the others, as in GCC), as the call recorded it, it is that
    -- (#548).
    if let some a := st.callResultAligns[e.loc]? then
      return #[if a == 0 then natural else a]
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
