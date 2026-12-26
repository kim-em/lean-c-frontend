/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.StaticInit
import LeanCFrontend.Elab.ConstantP
import LeanCFrontend.Elab.Alignof
import LeanCFrontend.Elab.VLA
import LeanCFrontend.Elab.Fenv
import LeanCFrontend.Elab.TypedPasses
import LeanCFrontend.Syntax.Print
import LeanCFrontend.Syntax.Nodes

/-!
# Elaboration of expressions, initialisers, declarations and statements

These are mutually recursive: statement expressions and compound literals
put statements and initialisers inside expressions, and `typeof` and array
sizes put expressions inside declarations. The non-recursive parts are in
`Elab/Expr.lean`, `Elab/Declare.lean` and `Elab/StaticInit.lean`.
-/

namespace LeanCFrontend.Elab

open Syntax
open LeanCFrontend.TypedSource (ExprNode)
open LeanCFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  ConvKind ArithKind CmpKind ArithOp CmpOp UnaryArith VarRef ValueCat StringData
  CompositeId EnumId FloatBits)

/-- The position of a syntactic expression: that of the expression inside
any parentheses (the elaborator looks through `paren` nodes). -/
def exprPos (e : Syntax.Expr) : SrcPos := e.unparen.loc.pos

def initPos : Initializer → SrcPos
  | .expr e => exprPos e
  | .list l _ => l.pos

/-- The jumps of a function body, for the jump-past-initialisation
warning. Positions are paths of (block number, item index) pairs. -/
structure Jumps where
  nextBlock : Nat := 0
  /-- For each block, its initialised objects by item index, in order. -/
  inits : Std.HashMap Nat (Array (Nat × String)) := {}
  labels : Std.HashMap String (List (Nat × Nat)) := {}
  gotos : Array (String × List (Nat × Nat)) := #[]
  switchStack : Array (List (Nat × Nat)) := #[]
  cases : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
  deriving Inhabited

def designatorPos : Designator → SrcPos
  | .field l _ | .index l _ | .range l _ _ => l.pos

/-- Whether `e` contains a complex `*` or `/` left for run time: folding
an expression around it would fold it too, against the decision made for
it (`foldComplexIn`). -/
partial def hasRuntimeComplex (e : AExpr) : Bool :=
  match e.node with
  | .arith op _ l r _ =>
    ((op == .mul || op == .div) && e.ty.ty matches .complex _) ||
      hasRuntimeComplex l || hasRuntimeComplex r
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .complexPart _ x => hasRuntimeComplex x
  | .cmp _ _ l r _ | .logAnd l r | .logOr l r | .comma l r => hasRuntimeComplex l || hasRuntimeComplex r
  -- (As the commas and `vlaBoundExpr`s it lowers to.)
  | .vmTypeName pre x => !pre.any (·.isVlaBound) && hasRuntimeComplex x
  | .cond c t f => hasRuntimeComplex c || hasRuntimeComplex t || hasRuntimeComplex f
  | .builtin _ args _ _ => args.any hasRuntimeComplex
  | _ => false

/-- Fold a complex `*` or `/` (or `__builtin_complex`) of constants in a
function body, as GCC does (`docs/AST.md`, *Complex arithmetic*): only when
its operands and result are finite, every part of the exact result rounded
to the format's precision is representable (so a part is not rounded again
below the normal range), the operands contain no complex `*` or `/` left
for run time and no signed overflow; anything else stays for run time.
In the scope of `#pragma STDC FENV_ACCESS ON` no operation is folded: only
`__builtin_complex` of two constants (or negated constants), which is
exact, becomes a constant, as `--emit=c` prints a complex constant. -/
def foldComplexIn (s : State) (e : AExpr) : AExpr :=
  -- (The expression as written, folded to the constant, #508.)
  let ok (re im : FloatBits) : AExpr :=
    .mk (.folded e (.mk (.complexConst re im) e.ty .rvalue e.loc e.span)) e.ty .rvalue e.loc e.span
  let part (x : AExpr) : Option FloatBits := match x.node with
    | .floatConst b => some b
    | .unary .neg _ y => match y.node with
      | .floatConst b => some b.neg
      | _ => none
    | _ => none
  if s.fenvOn then
    match e.node with
    | .builtin .complex #[a, b] _ _ =>
      match part a, part b with
      | some re, some im => ok re im
      | _, _ => e
    | _ => e
  else
  match e.node, e.ty.ty with
  | .builtin .complex args _ _, _ =>
    if args.any hasRuntimeComplex then e else
    -- Not when a free floating operation would be folded away: the
    -- interpreter reports it when it evaluates it.
    match (evalArithF s e).run false with
    | .ok ((.cpx re im, none), false) => ok re im
    | _ => e
  | .arith op _ l r _, .complex fk =>
    if hasRuntimeComplex l || hasRuntimeComplex r then e else
    match floatSupported s.target fk, (evalArithF s l).run false, (evalArithF s r).run false with
    | true, .ok ((vl, none), false), .ok ((vr, none), false) =>
      let fmt := s.target.floatFormat fk
      let (a, b) := vl.toCpx fmt
      let (c, d) := vr.toCpx fmt
      if ![a, b, c, d].all (·.isFinite) then e else
      match cpxMulDiv fmt (op == .div) a b c d with
      | some (re, im) =>
        if re.isFinite && im.isFinite && cpxMulDivExact fmt (op == .div) a b c d then ok re im
        else e
      | none => e
    | _, _, _ => e
  | _, _ => e

/-- A call of the builtin `name` with the typed evaluated arguments `args`
and unevaluated ones `unevaluated`, as written, that lowers as `l`
chooses, to an expression of type `ty`, category `cat` at `pos`
(`TypedSource.ExprNode.builtinCall`). -/
def builtinCallE (name : String) (args unevaluated : Array AExpr) (l : TypedSource.BuiltinLowering)
    (ty : QualType) (cat : ValueCat) (pos : SrcPos) : AExpr :=
  mkE (.builtinCall name args unevaluated l) ty cat pos

/-- A call of the atomic builtin `name`, the operation `r` typing resolved
(an operation lowering expands, `atomicOpE`, or a native one). -/
def atomicCallE (name : String) (r : AExpr) : AExpr :=
  match r with
  | .mk (.atomicOp a) ty cat loc _ => builtinCallE name #[] #[] (.atomic a) ty cat loc
  | r => builtinCallE name #[] #[] (.atomic (.native r)) r.ty r.cat r.loc

/-- `__builtin_expect (a, b)` (named `n`), from `convertAssign a t`'s
result `v`: `a` itself, or one conversion of it (which changes its type),
recorded as the choice. (`convertAssign` to `long` gives no other result:
`a`, or `conv` of `a`, or a failure; were it another, the call would be
`a`, as for `a` itself.) With `hint`, the hint `b`, converted to `long`
(`bv`), is evaluated before `a`, and the call keeps its sequence points
(`BuiltinLowering.sequencedArg`), or after `a` with the temporary `temp`
that holds `a`'s value (AArch64, #538); with `seq` alone, the hint is
dropped but the sequence points are kept; otherwise the call is `a`. -/
def expectCall (n : String) (a b bv v : AExpr) (seq hint : Bool)
    (temp : Option TypedSource.LocalDecl := none) : AExpr :=
  let (as, un) := if hint then (#[a, bv], #[]) else (#[a], #[b])
  let mk (c : Option (Ast.ConvKind × Bool × Bool)) : TypedSource.BuiltinLowering :=
    if seq || hint then .sequencedArg c temp else .arg c
  if v.ty == a.ty && v.cat == a.cat then builtinCallE n as un (mk none) a.ty .rvalue a.loc else
  match v with
  | .mk (.conv k _ f fa _) t c l _ => builtinCallE n as un (mk (some (k, f, fa))) t (if seq || hint then .rvalue else c) l
  | _ => builtinCallE n as un (mk none) a.ty .rvalue a.loc

/-- Whether GCC (14, as a black box, at `-O0` to `-O3`) never folds the
value `e` of `__builtin_expect (e, c)` to a constant, so that it evaluates
the hint `c`: GCC drops the hint, side effects and all, when it folds `e`
(`__builtin_expect (1, k++)`, `(j * 0, ...)`, `abs (-3)`, a `const` object
with optimisation), and evaluates it otherwise. Conservatively, `e` is a
read of an object whose type is not `const`, an assignment, an increment
or a decrement, a call of a function that is not one of GCC's built-in
functions (`builtinRivalTable`, a `__builtin_` name) with such arguments
only, or one through such a read, or a conversion, negation, complement,
`!` or comma of one; not a builtin call that the AST has as another node,
which `Expr.node` would look through (GCC folds `__builtin_expect
(__builtin_expect (j, 0), k++)` and leaves `k`). -/
partial def expectOpaque (e : AExpr) : Bool :=
  if viaBuiltin e then false else
  match e.node with
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec ..
  | .ptrIncDec .. => true
  | .conv .lvalue x _ _ _ => !x.ty.quals.const
  | .conv .arrayDecay .. | .conv .functionDecay .. | .conv .nullToPointer .. | .conv .toVoid .. => false
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .comma _ x => expectOpaque x
  | .call f args _ _ =>
    match f.node with
    | .conv .functionDecay g _ _ _ =>
      match g.node with
      | .var (.global sym nm) =>
        let builtin (s : String) := s.startsWith "__" || builtinRivalMap.contains s
        !builtin sym && !(nm.any builtin) && args.all expectOpaque
      | _ => false
    | _ => expectOpaque f
  | _ => false
where
  /-- Whether `e`, through parentheses and the selected association of a
  generic selection, is a builtin call. -/
  viaBuiltin (e : AExpr) : Bool :=
    match e.rawNode with
    | .paren x _ | .generic _ x _ _ _ => viaBuiltin x
    | .builtinCall .. => true
    | _ => false

/-- The automatic objects (`.var (.local n)`) that `e` names, each with
the number of times it is named and the number of times it is read (the
operand of an lvalue conversion): a name used otherwise is written, or its
address taken. The `volatile` ones are left out with `volatile := false`.
-/
def localUses (e : AExpr) (volatile : Bool := true) : Std.HashMap String (Nat × Nat) :=
  TypedSource.foldSrcE (kept := false) (fun acc x =>
      match x.ownNode with
      | .var (.local n) =>
        if !volatile && x.ty.quals.volatile then acc
        else acc.alter n fun | some (k, r) => some (k + 1, r) | none => some (1, 0)
      | .conv .lvalue y _ _ _ =>
        match y.node with
        | .var (.local n) =>
          if !volatile && y.ty.quals.volatile then acc
          else acc.alter n fun | some (k, r) => some (k, r + 1) | none => some (0, 1)
        | _ => acc
      | _ => acc) (fun acc _ => acc) {} e

/-- Whether GCC for AArch64 (15, as a black box, at `-O0` to `-O3`) may
read an object of the value `e` of `__builtin_expect (e, c)` after the
hint `c` has written it (#538). It evaluates `e` first, then `c`, as the
arguments of a call, and takes `e`'s value then, except that the value of
an automatic object that is not `volatile` and whose address the function
does not take (anywhere: typing does not know yet), when GCC folds `e` to
it (`w`, `w = 3`, `++w`, `(g, w)`, `(unsigned long) w` of a `long w`, but
not `w += 1`), is read at the call, after `c`. Such an object `c` cannot
write but by name, so the order matters only when `c` names an automatic
object `e` names, other than to read it (to write it, or take its
address): such a call is refused on AArch64. -/
def expectReadsLate (e c : AExpr) : Bool :=
  let es := localUses e (volatile := false)
  (localUses c).fold (init := false) fun acc n (k, r) => acc || (k > r && es.contains n)

/-- Whether `e` has a `__builtin_constant_p` call, whose value GCC folds
at one optimisation level and not at another. -/
def hasConstantP (e : AExpr) : Bool :=
  TypedSource.foldSrcE (fun acc x => acc || x.rawNode matches .builtinCall "__builtin_constant_p" ..)
    (fun acc _ => acc) false e (kept := false)

/-- A builtin `n` that is a call, with the arguments `xs`, of the library
function `name` with the prototype `ft` (`externFunction`), at `pos`. -/
def libCallE (n name : String) (ft : FunType) (xs : Array AExpr) (pos : SrcPos) : ElabM AExpr := do
  let (sym, declared) ← externFunction name "libc" ft pos "unsupported.builtin" (byName := true)
  return builtinCallE n xs #[] (.libCall (.global sym) declared ft) (externCallType declared ft).ret .rvalue pos

/-! ## Variable length array bounds -/

/-- Run `x`, taking the hidden bounds of the variable length array
declarators it elaborates (`variableBound`), in order. -/
def withBounds (x : ElabM α) : ElabM (α × Array (String × AExpr × SrcPos)) := do
  let saved := (← get).pendingBounds
  modify (·.setPendingBounds #[])
  try
    let r ← x
    let bs := (← get).pendingBounds
    modify (·.setPendingBounds saved)
    return (r, bs)
  catch e =>
    modify (·.setPendingBounds saved)
    throw e


/-- `e` with the bounds `bs` (`withBounds`) of a type name written in it
that are not evaluated, as written (`TypedSource.ExprNode.unevaluatedBounds`,
#503): lowering drops them, as before, and the objects typing made in them
(compound literals, the objects of statement expressions, hidden bounds of
type names inside) are declared all the same (`dropped`), as those of any
other operand typing drops (`sizeof (int (*)[(int){n}])` lists the
literal, as `sizeof ((int){n})` and `__builtin_types_compatible_p` do,
#509). -/
def keepBounds (bs : Array (String × AExpr × SrcPos)) (e : AExpr) : ElabM AExpr := do
  if bs.isEmpty then return e
  for (_, x, _) in bs do dropped x
  return .mk (.unevaluatedBounds (bs.map fun (n, x, _) => (n, x)) e) e.ty e.cat e.loc e.span

/-- The span of the tokens of `l`. -/
def spanOf (l : Syntax.Loc) : TypedSource.Span := .ofPair l.first l.last

/-- The initialiser as written of a compound literal as an initialiser
(`compoundAsList?`, of type `ct`, at `l`, its braces at `b`), from that
of its list `w`. -/
def compoundWritten (ct : QualType) (l b : Syntax.Loc) (w : TypedSource.Init) : TypedSource.Init :=
  .compound ct l.pos (spanOf l) (w.atBraces b.pos (spanOf b))

/-- Whether `x` has no side effects, for GCC's folding of a comma
expression (`gccFoldedLvalue?`): constants, objects (their designation
and the read of a non-volatile one) and the operators on such operands
that write nothing. In the scope of `#pragma STDC FENV_ACCESS ON`
(`fenv`), not a floating-point operation (`TFenv.floatingOp`), nor `!` or
a unary operator on a floating operand: they may raise floating-point
exceptions, which the program may test (GCC ignores the pragma; here the
operation is kept, and the statement expression is not an lvalue).
Conservative: anything else counts as a side effect. -/
partial def foldPure (fenv : Bool) (x : AExpr) : Bool :=
  if fenv && TFenv.floatingOp x.ty x.rawNode then false else
  match x.rawNode with
  | .intConst _ | .floatConst _ | .stringLit _ | .sizeofType .. | .alignofType .. | .var _ => true
  | .conv .lvalue y _ _ _ => !y.ty.quals.volatile && foldPure fenv y
  | .unary _ _ y | .logNot y => !(fenv && Ast.Fenv.floatingTy y.ty.ty) && foldPure fenv y
  | .paren y _ | .conv _ y _ _ _ | .member y _ _ => foldPure fenv y
  | .arith _ _ a b _ | .cmp _ _ a b _ => foldPure fenv a && foldPure fenv b
  | _ => false

/-- The value of `x` if it is an integer constant expression
(`evalIntConstExpr`, which applies each conversion to an integer type:
`(unsigned char)256` is 0, `(_Bool)2` is 1, `(int)0.5` is 0; GCC 14 also
folds `(1 + 1)`, `!0`, `1 == 1`, `0 || 0` and `sizeof(int)`); `none`
otherwise, and for an operand that is not of integer type. -/
def foldIntConst? (s : State) (x : AExpr) : Option Int :=
  if !x.ty.ty.isInteger then none else
  match (evalIntConstExpr s x.toAstConst).run false with
  -- (Not one that overflows, `(2147483647 + 1) ? a : b`, whose evaluation
  -- is undefined, C11 6.5p5: left for run time, which reports it.)
  | .ok (v, false) => some v
  | .ok (_, true) | .error _ => none

/-- The `sizeof` and `_Alignof` nodes of `e` marked as having dropped a
size expression (`erasedVM`), in evaluation order. -/
def erasedVMNodes (e : AExpr) : Array AExpr :=
  TypedSource.foldE (fun acc x => match x.node with
    | .sizeofType _ _ true | .alignofType _ _ true => acc.push x
    | _ => acc) (fun acc _ => acc) #[] e

/-- The lvalue that GCC 14 folds the final expression `x` of a statement
expression to, before it decides whether the statement expression is
that lvalue (`stmtExprKeepsLvalue`; black-box tests: `({ (int)x; }) = 1`,
`({ +x; }) = 1`, `({ (0, x); }) = 1` and `({ 1 ? x : 2; }) = 1` assign
`x`; `({ (long)x; })`, `({ (f(), x); })` and `({ n ? x : 2; })` are not
lvalues): `x` itself if it is an lvalue, and the lvalue of a cast to its
own type, of a `+` that does not promote it, of a comma expression whose
left operand has no side effects (`foldPure`, `fenv` the state of
`#pragma STDC FENV_ACCESS`) and of a conditional expression whose
condition is an integer constant expression (`foldIntConst?`; GCC 14:
`({ (unsigned char)256 ? a : b; }) = 1` assigns `b`, `({ !0 ? a : b; })
= 1` assigns `a`), when that lvalue has the
expression's type. Not a bit-field's value, nor an atomic object's (whose
value's type is not the object's). -/
partial def gccFoldedLvalue? (s : State) (fenv : Bool) (x : AExpr) : Option AExpr :=
  if x.cat == .lvalue then some x else
  -- (A statement expression that is such an lvalue, but kept as a value
  -- for an `erasedVM` marker, `State.erasedVMLvalues`: as that lvalue.)
  if x.rawNode matches .stmtExpr .. && s.erasedVMLvalues.contains x.loc then some x else
  let same (y : AExpr) : Option AExpr := if CType.same y.ty.ty x.ty.ty then some y else none
  match x.rawNode with
  | .paren y _ => gccFoldedLvalue? s fenv y
  | .conv .lvalue y _ _ _ => if y.cat == .lvalue && !isBitField y then same y else none
  | .conv _ y true _ _ => (gccFoldedLvalue? s fenv y).bind same
  | .comma a b => if foldPure fenv a then (gccFoldedLvalue? s fenv b).bind same else none
  | .cond c t f =>
    (foldIntConst? s c).bind fun v => (gccFoldedLvalue? s fenv (if v != 0 then t else f)).bind same
  | _ => none

/-- Whether the compound literals of `e`, other than those in a statement
expression in it, are none (a walk of its nodes that does not enter the
statement expressions: linear in the size of `e`). -/
def noOwnCompoundLit (e : Syntax.Expr) : Bool :=
  !(Syntax.Nodes.cExpr true #[] e).any fun (_, n) => n matches .expr (.compoundLit ..)

/-- Whether evaluating `e` may make a temporary object (C11 6.2.4p8): a
structure or union that is not an lvalue (the value of a call,
assignment or conditional), whose array member can be pointed to. -/
def mayMakeTemporary (e : AExpr) : Bool :=
  TypedSource.foldE (fun b x => b || (x.cat != .lvalue && match x.ty.ty with
    | .composite _ | .atomic (.composite _) _ _ => true
    | _ => false)) (fun b _ => b) false e

/-- Whether a statement expression that is only its final expression
statement `e` (null statements, pragmas and static assertions aside),
whose value GCC folds to the lvalue `x` (`gccFoldedLvalue?`), is that
lvalue, as GCC makes it (black-box tests of GCC 14: `({ x; }) = 1`,
`&({ x; })` and `({ s; }).a = 1` are accepted): when `x` is not of array
or function type (its value decays), its type is not qualified or atomic
(for a bit-field, the type of the structure or union it is a member of:
GCC ignores the qualifiers of the member's own declaration; a complex
object or part of one may be qualified, not atomic; and an `asm` output
or memory operand, `asm`, may be qualified), and `e` has no compound
literal, even an unevaluated one, other than in a statement expression in
it (`noOwnCompoundLit`). (Nor may `e` declare a type or an enumeration
constant: `stmtExprBody` checks the scope.) Otherwise its value is the
lvalue's (C11 6.3.2.1p2–3): qualifiers dropped, an atomic object loaded,
a volatile one read once, a bit-field's value promoting as the field's
does. Lowering makes the lvalue the expression itself
(`TypedSource.Expr.toAst`), and the elaborator looks through it
(`TypedSource.Expr.node`). -/
def stmtExprKeepsLvalue (e : Syntax.Expr) (x : AExpr) (asm : Bool) : Bool :=
  let q := match x.node with
    | .bitField b _ _ => b.ty
    | _ => x.ty
  let complex := (x.node matches .complexPart ..) || (q.ty matches .complex _)
  let unqualified := asm || complex || (!q.quals.const && !q.quals.volatile && !q.quals.restrict)
  x.cat == .lvalue && !x.ty.ty.isArray && !x.ty.ty.isFunction && unqualified && !q.ty.isAtomic &&
    noOwnCompoundLit e

/-- The expression inside the parentheses directly around `e`, and how
many pairs they are, after `n`. -/
def parenRun : Syntax.Expr → Nat → Syntax.Expr × Nat
  | .paren _ x, n => parenRun x (n + 1)
  | e, n => (e, n)

/-- `e`, elaborated from the expression inside the parentheses of
`written`, with those parentheses (`paren` nodes and their spans), and the
span of the expression inside them if it has none. -/
def parensOf (written : Syntax.Expr) (e : AExpr) : AExpr :=
  match written with
  | .paren l x => (parensOf x e).paren (spanOf l)
  | w => if e.span == {} then e.withSpan (spanOf w.loc) else e

/-- `TypedSource.fillE`, on the expressions directly in the statement `s` (not in the
statements in it, which are filled from their own source statements):
for an expression a statement or declaration makes that is not written in
it (a variable length array's size, the value of an `asm` immediate). -/
def fillTop (sp : TypedSource.Span) : TypedSource.Stmt → TypedSource.Stmt
  | .expr e => .expr (TypedSource.fillE sp e)
  | .init n steps => .init n (steps.map (TypedSource.fillI sp))
  | .initObject n t i => .initObject n t (TypedSource.fillInit sp i)
  | .ite c t e => .ite (TypedSource.fillE sp c) t e
  | .while c b => .while (TypedSource.fillE sp c) b
  | .doWhile b c => .doWhile b (TypedSource.fillE sp c)
  | .for c s b i => .for (c.map (TypedSource.fillE sp)) (s.map (TypedSource.fillE sp)) b i
  | .switch e b => .switch (TypedSource.fillE sp e) b
  | .ret e => .ret (e.map (TypedSource.fillE sp))
  | .computedGoto e => .computedGoto (TypedSource.fillE sp e)
  | .vlaBound b e d => .vlaBound b (TypedSource.fillE sp e) d
  | .typeofOperand o v => .typeofOperand (TypedSource.fillE sp o) (TypedSource.fillE sp v)
  | .vlaAlloc n e al => .vlaAlloc n (TypedSource.fillE sp e) al
  | .asm a outs ins => .asm a (outs.map (TypedSource.fillE sp)) (ins.map (TypedSource.fillE sp))
  | s => s

mutual
/-- A `sizeof` operand of variable length array type that is not evaluated
(`docs/AST.md`), because its evaluation would read nothing: a named object
(`sizeof a`), or one reached by `*` and subscripts by zero from a null
pointer constant that a conditional with a constant condition selects
(`*(0 ? p : 0)`, `(*(*(0 ? p : 0)))`, which `--emit=c` prints for the
dimensions it recomputes, #182). Every other operand is evaluated (C17
6.5.3.4p2), the read of a named pointer included: `sizeof *p` reads `p`
(decision 55, #219; before, only a `volatile` pointer's read was kept,
#141). -/
partial def trivialSizeofOperand (e : AExpr) : Bool :=
  match e.node with
  | .var _ => true
  | .deref p _ => trivialSizeofPointer p
  | _ => false
partial def trivialSizeofPointer (p : AExpr) : Bool :=
  match p.node with
  | .conv .arrayDecay x _ _ _ => trivialSizeofOperand x
  | .ptrAdd a i _ _ | .vmPtrAdd a i _ _ => (i.node matches .intConst 0) && trivialSizeofPointer a
  | .conv .nullToPointer z _ _ _ => (z.node matches .intConst 0)
  | .cond c t e =>
    if let .intConst v := c.node then trivialSizeofPointer (if v == 0 then e else t) else false
  | _ => false
end

/-- Run `x`, elaborating a type name whose bounds need not be evaluated
(`State.vmTypeName`); in a function, this changes nothing. -/
def vmTypeName (x : ElabM α) : ElabM α := do
  let saved := (← get).vmTypeName
  modify fun s => { s with vmTypeName := true }
  try
    let r ← x
    modify fun s => { s with vmTypeName := saved }
    return r
  catch e =>
    modify fun s => { s with vmTypeName := saved }
    throw e

/-- The statements that set the hidden bounds `bs` (C11 6.7.6.2p5): each
bound is a `size_t` object of the innermost block, set from its promoted
size expression. -/
def boundStmts (bs : Array (String × AExpr × SrcPos)) (pos : SrcPos) : ElabM (Array TypedSource.Stmt) := do
  if bs.isEmpty then return #[]
  -- In a parameter declarator, before the function's context exists: the
  -- bounds are locals of the function, if this is a definition.
  let proto := (← getFn).isNone && (← currentScopeKind) == .prototype
  if (← getFn).isNone && !proto then
    if (← currentScopeKind) == .file then
      fail pos "decl.vla-file-scope" "variably modified type at file scope"
    else fail pos "unsupported.vla" "a variable length array type is not supported here"
  let st ← sizeTType
  let al := ((← target).intLayout (← target).sizeT).align
  -- A variably modified declaration or type name of the function: a
  -- computed goto is then refused (`FnCtx.hasVM`).
  modifyFn fun c => { c with hasVM := true }
  bs.mapM fun (b, e, p) => do
    -- An operand of `typeof` evaluated for its effects.
    if b.isEmpty then
      return .typeofOperand e (mkE (.conv .toVoid (← lvalueConv e) false false []) (.ofType .void) .rvalue p e.span)
    if proto then
      modify fun s => { s with protoLocals := s.protoLocals.push { name := b, type := st, align := al, loc := p } }
      return .vlaBound b (← promote e) none
    modifyFn fun c => { c with usedNames := c.usedNames.insert b }
    let d ← addLocal { name := b, type := st, align := al, loc := p }
    return .vlaBound b (← promote e) (some d)

/-- Enter the scope of a variably modified declaration (`FnCtx.vmLive`). -/
def pushLive (name : String) (vla : Bool) : ElabM Unit :=
  modifyFn fun c => { c with vmLive := (name, vla) :: c.vmLive, hasVM := true }

/-- The statements setting bounds `bs` of a declaration, whose scope then
begins. -/
def declBounds (bs : Array (String × AExpr × SrcPos)) (pos : SrcPos) : ElabM (Array TypedSource.Stmt) := do
  let out ← boundStmts bs pos
  for (b, _, _) in bs do
    if !b.isEmpty then pushLive b false
  return out

/-- An expression evaluating `x` after the statements `pre` (`boundStmts`)
that set the bounds of a type name in it, in order, as written
(`ExprNode.vmTypeName`; lowering gives the `vlaBoundExpr`s, `docs/AST.md`,
*Variably modified types*). -/
def afterBounds (pre : Array TypedSource.Stmt) (x : AExpr) (pos : SrcPos) : AExpr :=
  if pre.isEmpty then x else mkE (.vmTypeName pre x) x.ty .rvalue pos

/-- The variable length arrays allocated since `vmLive` was `saved`
(innermost first): those a statement expression's body allocates, before
whose `vlaFree` (`TypedSource.LowerCtx.freeing`) its value is computed. -/
def vlasSince (saved : List (String × Bool)) : ElabM (Array String) := do
  let some c ← getFn | return #[]
  return (((c.vmLive.take (c.vmLive.length - saved.length)).filter (·.2)).toArray.map (·.1))

/-- The name a declarator declares, if any. -/
partial def declaratorName : Syntax.Declarator → Option String
  | .mk _ d => go d
where
  go : Syntax.DirectDecl → Option String
    | .name _ n _ => some n
    | .abstract => none
    | .paren _ _ d => declaratorName d
    | .array _ d _ _ _ _ | .func _ d _ _ => go d

/-- Whether `e` sets a bound of the `--emit=c` naming convention, as
`reservedBoundAssign?` may take it, judged by its syntax only:
`__vla_bound... = x`. -/
def isReservedBoundSyntax (e : Syntax.Expr) : Bool :=
  match e.unparen with
  | .assign _ none lhs _ => match lhs.unparen with
    | .ident _ nm => nm.startsWith "__vla_bound"
    | _ => false
  | _ => false

/-- The operands of the `typeof`s of expressions in the specifiers `specs`,
also in the type names of `typeof` and `_Atomic` (not in expressions). -/
partial def typeofOperands (specs : Array Syntax.DeclSpec) : Array Syntax.Expr :=
  specs.foldl (init := #[]) fun acc d => match d with
    | .type (.typeofExpr _ _ _ e) => acc.push e
    | .type (.typeofType _ _ _ (.mk _ sp _)) | .type (.atomic _ (.mk _ sp _)) => acc ++ typeofOperands sp
    | _ => acc

/-- Whether the block item `it` is a declaration that declares nothing and
evaluates nothing (`int;`, `[[]];`): it does not keep a statement
expression from being the lvalue of its value, as in GCC (`({ x; int; })
= 2`). One with a `typeof` or `_Atomic` specifier is not taken as one. -/
def noOpDecl : Syntax.BlockItem → Bool
  | .decl (.mk _ specs #[]) =>
    !declaresTag specs && !specs.any (· matches .type (.typeofExpr ..) | .type (.typeofType ..) | .type (.atomic ..))
  | _ => false

/-- Whether the declaration `d`, after the value of a statement
expression, makes a statement, which then ends the value, as in GCC
(`stmtExprBody`; GCC 14: `({ 1L; int y; })` is `void`, `({ 1L; extern
int e; })` a `long`): when it declares an object without linkage
(automatic, `register` or `static`), a typedef name of a variably modified
type (`typedef int VT[n];`, `typedef VT VT2;`), or, without declarators,
has specifiers that evaluate something (`evaluates`, from
`elabDeclarationE`; `none`, where the frontend cannot tell whether GCC
makes a statement of it, is refused). Declarations of functions (their parameters'
bounds are never evaluated), of objects with linkage, of other typedef
names and of tags do not. Run just after `d` is elaborated, in its
scope. -/
def trailEnds (d : Syntax.Declaration) (evaluates : Option Bool) : ElabM Bool := do
  let .mk l _ inits := d | return false
  if inits.isEmpty then
    let some e := evaluates
      | fail l.pos "unsupported.stmt-expr-trailing-typeof"
          "a declaration without declarators, with a 'typeof' of a variably modified type, after the value of a statement expression is not supported (whether it gives the statement expression a value depends on how GCC evaluates the operand)"
    return e
  for .mk _ _ decl _ _ _ in inits do
    let some name := declaratorName decl | continue
    match ← lookupOrdinaryHere name with
    | some (.local ..) => return true
    | some (.global i) =>
      if ((← get).globals[i]?.map (·.linkage)) == some .none then return true
    | some (.typedef t) => if ← isVMM t.ty then return true
    | _ => pure ()
  return false

/-- A statement without the labels (and `#pragma` lines) in front of it. -/
partial def afterLabels : Syntax.Stmt → Syntax.Stmt
  | .labeled _ _ _ s | .case _ _ s | .caseRange _ _ _ s | .default _ s | .withPragma _ _ s
  | .attributed _ _ s =>
    afterLabels s
  | s => s

/-- The positions of the `case` and `default` labels in `s` (but not in
nested `switch` statements, whose labels are theirs), added to `acc`. -/
partial def caseLabelsIn (acc : Array SrcPos) : Syntax.Stmt → Array SrcPos
  | .case l _ s | .caseRange l _ _ s | .default l s => caseLabelsIn (acc.push l.pos) s
  | .labeled _ _ _ s | .withPragma _ _ s | .attributed _ _ s => caseLabelsIn acc s
  | .compound _ items => items.foldl (init := acc) fun a i => match i with
    | .stmt s => caseLabelsIn a s
    | .decl _ => a
  | .if _ _ t e =>
    let a := caseLabelsIn acc t
    match e with
    | some e => caseLabelsIn a e
    | none => a
  | .while _ _ b | .doWhile _ b _ | .for _ _ _ _ b => caseLabelsIn acc b
  | _ => acc

/-- The `case` and `default` labels of a `switch` with body `body` that are
not directly in the body's top-level statement list
(`ProfileFeature.unstructuredSwitch`). The top-level statements are the
block items of a compound body, or else the body itself; each may be a chain
of labels (`case 1: case 2: L: s`), which is allowed. `#pragma` lines
before the body's `{` are skipped. -/
def unstructuredLabels (body : Syntax.Stmt) : Array SrcPos :=
  let rec unwrap : Syntax.Stmt → Syntax.Stmt
    | .withPragma _ _ s | .attributed _ _ s => unwrap s
    | s => s
  let tops : Array Syntax.Stmt := match unwrap body with
    | .compound _ items => items.filterMap fun
      | .stmt s => some s
      | .decl _ => none
    | s => #[s]
  tops.foldl (fun acc s => caseLabelsIn acc (afterLabels s)) #[]

/-- `s`, labels on a null statement (as `labelledValue` makes them typed),
with the expression statement `e` for the null statement, or `none`. -/
def relabelNull (e : TypedSource.Expr) : TypedSource.Stmt → Option TypedSource.Stmt
  | .null => some (.expr e)
  | .label n s => (relabelNull e s).map (.label n)
  | .case lo hi s => (relabelNull e s).map (.case lo hi)
  | .default s => (relabelNull e s).map .default
  | _ => none

/-- A labelled expression statement (`L: case 1: e;`, labels of every
kind), as the same labels on a null statement and the expression `e`, with
the attributes of the expression statement, which the null statement does
not have (#520: `assume`'s is ignored there, not GCC's attribute of a null
statement); `none` for any other statement. -/
def labelledValue : Syntax.Stmt → Option (Syntax.Stmt × Syntax.Expr × Array Syntax.Attribute)
  | .labeled l n a s => (labelledValue s).map fun (s', e) => (.labeled l n a s', e)
  | .case l v s => (labelledValue s).map fun (s', e) => (.case l v s', e)
  | .caseRange l lo hi s => (labelledValue s).map fun (s', e) => (.caseRange l lo hi s', e)
  | .default l s => (labelledValue s).map fun (s', e) => (.default l s', e)
  | .attributed l a s => (labelledValue s).map fun (s', e) => (.attributed l a s', e)
  | .expr l a (some e) => some (.expr l #[] none, e, a)
  | _ => none

/-- A fresh initialiser key (`ITree.expr`). -/
def nextInitKey : ElabM Nat :=
  modifyGet fun s => (s.initKey, { s with initKey := s.initKey + 1 })

/-- Count an expression of an initialiser (an initialiser, or a
designator's index) that may name a symbol (`State.initSymbols`). -/
def noteInitExpr (e : AExpr) : ElabM Unit :=
  if e.constantOnly then pure () else modify fun s => { s with initSymbols := s.initSymbols + 1 }

/-- Record that the initialiser as written `w` of an object with static
storage names no symbol, if it does not (`State.symbolFreeInits`). -/
def noteSymbolFree (m : InitMarks) (w : TypedSource.Init) : ElabM Unit :=
  if m.symbolFree && w.firstKey? == some m.k0 then
    modify fun s => { s with symbolFreeInits := s.symbolFreeInits.insert m.k0 }
  else pure ()

/-- A fresh key for the initialiser `c` (`nextInitKey`, `noteInitExpr`). -/
def exprInitKey (c : AExpr) : ElabM Nat := do
  noteInitExpr c
  nextInitKey

/-- The parameter index and `static` of an outermost bound named by the
`--emit=c` convention, `__vla_bound_paramK` or `__vla_bound_paramK_static`
(`docs/AST.md`, `--emit=c`). -/
def outerLinkName (nm : String) : Option (Nat × Bool) :=
  if !nm.startsWith "__vla_bound_param" then none else
  let rest := (nm.drop "__vla_bound_param".length).toString
  let (digits, static) := if rest.endsWith "_static" then ((rest.dropEnd 7).toString, true) else (rest, false)
  if digits.isEmpty || !digits.all Char.isDigit then none
  else digits.toNat?.map (·, static)

/-- The bounds that a body's entry sets: its leading `vlaBound`
statements, `(void)` expression statements, declarations without an
initialiser (as `--emit=c` declares a bound or a parameter's copy, also
`vmDecl`) and assignments to the
objects they declare (`--emit=c`'s copy of a parameter, `a = (T)a_in;`),
and the bounds they set in statement expressions (`Check.bodyEntryBounds`
decides it exactly). -/
def entrySetBounds (params : List String) (ss : Array TypedSource.Stmt) : Std.HashSet String := Id.run do
  let mut pre : Array TypedSource.Stmt := #[]
  let mut declared : Std.HashSet String := {}
  for s in ss do
    match s with
    | .vlaBound .. | .typeofOperand .. => pre := pre.push s
    | .expr e =>
      match e.node with
      | .conv .toVoid .. => pre := pre.push s
      | .assign lhs rhs =>
        -- `x = (size_t) y`, through any parentheses.
        let isLocal (e : AExpr) : Option String := match e.node with
          | .var (.local n) => some n
          | _ => none
        let read : Option String := match rhs.node with
          | .conv _ c _ _ _ => match c.node with
            | .conv .lvalue v _ _ _ => isLocal v
            | _ => none
          | _ => none
        match isLocal lhs, read with
        | some x, some y => if declared.contains x && params.contains y then pre := pre.push s else break
        | _, _ => break
      | _ => break
    | .init x steps => if steps.isEmpty then declared := declared.insert x else break
    | .typedef .. | .declare _ => pure ()
    | _ => break
  return TVLA.boundsIn pre

/-- The bounds a parameter's declaration sets, `bs` (in its declarator and
specifiers), and those set by statement expressions in their sizes
(`__typeof__ (*(int (*)[n++])p) a`, whose `a` has the cast's bound). -/
def ownBounds (bs : Array (String × AExpr × SrcPos)) : Array String :=
  bs.map (·.1) ++ (TVLA.boundsIn (bs.map fun (_, e, _) => TypedSource.Stmt.expr e)).toArray

/-- The outermost array bound of a parameter declared with the type `t`,
which the adjustment drops (`Ast.Param.outerBound`): its constant length,
or its variable bound when the parameter's own declaration sets it (one of
`own`; not for `__typeof__ (*p) a`, whose bound is `p`'s). -/
def outerBoundOf (t : CType) (own : Array String) (static : Bool) : Option Ast.OuterBound :=
  match t with
  | .array _ (.fixed n) => some { len := .fixed n, static }
  | .array _ (.variable b) => if own.contains b then some { len := .variable b, static } else none
  | _ => none

/-- The type `__builtin_types_compatible_p` compares for the unqualified
type `t` (GCC manual, *Other Builtins*: top-level qualifiers are ignored,
probed against GCC 14): without `_Atomic`, which GCC ignores there too
(`_Atomic int` and `int` are compatible), and, for an array type, without
the qualifiers and `_Atomic` of its elements at every array level, which
are the array's own (C17 6.7.3p9, #352): `const int[2][3]` and `int[2][3]`
are compatible. Below a pointer nothing is dropped (`const int *` and `int
*` are not). -/
partial def typesCompatibleStrip : CType → CType
  | .array e n => .array (.mk (typesCompatibleStrip e.ty) {} none) n
  | t => t.nonAtomic

/-- How GCC 14 compiles the calls of a function `alloca` with external
linkage, of type `ft` where called, in the GNU dialects (black-box tests,
#365): as `__builtin_alloca` when the type is prototyped with one integer
parameter as wide as `size_t` (of any signedness, not `_Bool`) and returns
a pointer (`builtin`), or when it is `void *()` without a prototype, for a
call with one integer argument (`unprototyped`); for every other type, with
GCC's warning that it conflicts with the builtin's, as calls of an ordinary
function (`ordinary`). -/
inductive AllocaDecl where
  | builtin | unprototyped | ordinary
  deriving BEq

def allocaDecl (s : State) (ft : FunType) : AllocaDecl :=
  let t := s.target
  let .mk ret ps variadic prototyped := ft
  if !prototyped then
    match ret.ty with
    | .pointer p => if p.ty == .void && p.quals == {} then .unprototyped else .ordinary
    | _ => .ordinary
  else match ps, ret.ty with
    | [p], .pointer _ =>
      let sizeLike := match intKindOf? s p.ty with
        | some k => k != .bool && t.intWidth k == t.intWidth t.sizeT
        | none => false
      if !variadic && sizeLike then .builtin else .ordinary
    | _, _ => .ordinary

/-- The function `alloca` that `idx` is and its type where named, when GCC
compiles its calls as `__builtin_alloca` (`allocaDecl`): in the GNU
dialects, with external linkage. -/
def allocaFunction? (idx : Nat) : ElabM (Option (AllocaDecl × FunType)) := do
  if !(← isGnu) then return none
  let some fd := (← get).functions[idx]? | return none
  if fd.linkage != .external then return none
  let ft := match (← visibleLinkedType? "alloca" (.function idx)).map (·.ty) with
    | some (.function ft) => ft
    | _ => fd.type
  match allocaDecl (← get) ft with
  | .ordinary => return none
  | k => return some (k, ft)

/-- The function (by index) that the elaborated callee `f` designates,
through parentheses, a generic selection, the decay of a function
designator, `&` and `*` (`f`, `(f)`, `(&f)`, `(*f)`, `(**&f)`), and the
implicit conversion of a pointer to a qualified function type to the
unqualified one (`unqualCallee`, `qualFnDecay`: `const F f;`, `(&f)(1)`);
none for a callee that is not one, such as a pointer object, a cast, a
conditional or a comma expression (`callWith`, `--empty-params-as-void`,
#460). -/
partial def designatedFunction? (f : AExpr) : Option Nat :=
  match f with
  | .mk (.paren x _) .. | .mk (.generic _ x _ _ _) .. | .mk (.extension x) .. => designatedFunction? x
  | .mk (.conv .functionDecay x _ _ _) .. | .mk (.addrOf x) .. | .mk (.deref x _) .. =>
    designatedFunction? x
  | .mk (.conv .pointerToPointer x false _ _) .. => designatedFunction? x
  | .mk (.var (.global k _)) t .. =>
    if t.ty.isFunction && k.startsWith "\x00f" then (k.drop 2).toNat? else none
  | _ => none

/-- The message of `expr.call-args` for a call with `n` arguments of the
function `name`, whose definition has an empty `()`, with
`--empty-params-as-void` (#460). -/
def emptyParamsCallMessage (name : String) (n : Nat) : String :=
  s!"too many arguments to function '{name}': expected 0, got {n} (its definition has an empty parameter list, which --empty-params-as-void takes as (void), as C23 does)"

/-- The parentheses, `&` and `*` written around the callee `fn` of a call,
outermost first, each with its span (`TypedSource.ExprNode.calleeWrappers`). -/
def calleeWrapperSpans : Syntax.Expr → Array (String × TypedSource.Span)
  | .paren l x => #[("paren", spanOf l)] ++ calleeWrapperSpans x
  | .unary l .addrOf x => #[("addrOf", spanOf l)] ++ calleeWrapperSpans x
  | .unary l .deref x => #[("deref", spanOf l)] ++ calleeWrapperSpans x
  | _ => #[]

/-- The call `r` typed from a call whose callee is `fn`, with the
parentheses, `&` and `*` written around the callee kept
(`TypedSource.ExprNode.calleeWrappers`, #514) when `r` does not have them:
a call of a builtin or of `alloca`, whose name has no node. (Those of
another call are in its callee, which is typed as written.) -/
def calleeWrappersOf (fn : Syntax.Expr) (r : AExpr) : AExpr :=
  let ws := calleeWrapperSpans fn
  match ws[0]? with
  | none => r
  | some (_, sp) =>
    if TypedSource.foldSrcE (fun acc x => acc || x.span == sp) (fun acc _ => acc) false r then r
    else .mk (.calleeWrappers ws r) r.ty r.cat r.loc r.span

/-- The identifier a callee is, through parentheses, `*` and `&`: GCC
compiles `(&alloca)(n)` and `(*alloca)(n)` as `alloca(n)`. -/
def calleeName? : Syntax.Expr → Option (Syntax.Loc × String)
  | .paren _ e => calleeName? e
  | .unary _ .deref e | .unary _ .addrOf e => calleeName? e
  | .ident l n => some (l, n)
  | _ => none

/-- Whether `e` assigns to what `reservedBoundAssign?` takes as a hidden
bound (an assignment to a `size_t` object of a `__vla_bound` name), judged
without elaborating the operand assigned. -/
def reservedBoundTarget (e : Syntax.Expr) : ElabM Bool := do
  let .assign _ none lhs _ := e.unparen | return false
  let .ident _ nm := lhs.unparen | return false
  if !nm.startsWith "__vla_bound" then return false
  let some (.local _ ut) ← lookupOrdinary nm | return false
  return ut.ty == (← sizeTType).ty && ut.quals == Quals.none

mutual

partial def hooks (_ : Unit) : Hooks := { raw := elabRaw, rvalue := elabRValue, arrayLength := initArrayLength }

/-- The length a braced initialiser gives an array of unknown size whose
elements are aggregates (C11 6.7.9p22): the initialiser is resolved, with
its effects discarded, against an array of unbounded length, so that brace
elision and nested designators move the subobject cursor as they do in the
real elaboration. Counting the list elements is exact for scalar elements,
and for aggregate ones when every element is braced. -/
partial def initArrayLength (elem : QualType) (init : Initializer) : ElabM (Option Nat) := do
  let .list _ items := init | return none
  let s0 ← get
  let simple := (aggKind s0 elem).isNone ||
    items.all fun | .mk ds (.list ..) => ds.size ≤ 1 | _ => false
  if simple then return none
  let unbounded : QualType := .ofType (.array elem (.fixed (2 ^ 62)))
  let r ← tryCatch (some <$> elabInitializer unbounded init) fun _ => pure none
  let ok := (← get).errors == s0.errors
  modify s0.withDigestsOf
  match r with
  | some (.arr es, _) => return if ok then some ((es.back?.map (·.2.1 + 1)).getD 0) else none
  | some (.none, _) | some (.empty _, _) => return if ok then some 0 else none
  | _ => return none

/-- An assignment `__vla_bound_N = e` to a `size_t` object of that name (in
the reserved name space: the --emit=c output's hidden bounds) of an integer
`e`, which sets that bound: the bound and the promoted size. -/
partial def reservedBoundAssign? (e : Syntax.Expr) : ElabM (Option (String × AExpr)) := do
  let .assign _ none lhs rhs := e.unparen | return none
  let .ident _ nm := lhs.unparen | return none
  if !nm.startsWith "__vla_bound" then return none
  let some (.local u ut) ← lookupOrdinary nm | return none
  if ut.ty != (← sizeTType).ty || ut.quals != Quals.none then return none
  let r ← elabRValue rhs
  if !r.ty.ty.isInteger then return none
  -- A bound of a variable length array, without its declarator.
  profileCheck (exprPos e) .vla
  -- The outermost bound of parameter K (`--emit=c`, `FnCtx.outerLinks`).
  if let some l := outerLinkName nm then
    modifyFn fun c => { c with outerLinks := c.outerLinks.push (l.1, l.2, u) }
  -- The assignment as written (#514).
  let sp (l : Syntax.Loc) : TypedSource.Span := .ofPair l.first l.last
  let rec parens (acc : Array (String × TypedSource.Span)) : Syntax.Expr → Array (String × TypedSource.Span)
    | .paren l x => parens (acc.push ("paren", sp l)) x
    | .assign l _ lhs _ => parens (acc.push ("assign", sp l)) lhs
    | x => acc.push ("var", sp x.loc)
  keepWritten (.boundAssign u (parens #[] e) (exprPos e) (sp e.loc))
  return some (u, ← promote r)

partial def elabRValue (e : Syntax.Expr) : ElabM AExpr := do
  lvalueConv (← elabRaw e)

/-- Elaborate an expression without lvalue conversion or decay. The
result has the expression's span; parentheses are kept as `paren` nodes,
which only group: `(e)` is `e`, as a value, an lvalue, a function
designator and a null pointer constant (`TypedSource.Expr.node` looks
through them). -/
partial def elabRaw (e : Syntax.Expr) : ElabM AExpr := do
  match e with
  | .paren l x =>
    -- A run of parentheses at once: one `paren` node (each pair is one
    -- token either side of the one outside it).
    let (x, inner) := parenRun x 0
    let x ← elabRaw x
    return .mk (.paren x inner) x.ty x.cat x.loc (spanOf l)
  -- (`__extension__` as written, #508.)
  | .extension l x =>
    let x ← elabRaw x
    return .mk (.extension x) x.ty x.cat x.loc (spanOf l)
  | _ => match ← elabRawNode e with
    | .mk n t c l _ =>
      let sp := spanOf e.loc
      return .mk (if n.operandsSpanned then n else TypedSource.fillN sp n) t c l sp

/-- `elabRaw`, but for parentheses and `__extension__`. -/
partial def elabRawNode (e : Syntax.Expr) : ElabM AExpr := do
  match e with
  | .paren _ x => elabRaw x
  | .ident l n => identifier l.pos n
  | .int l lit =>
    match intConstType (← target) lit with
    | .ok k => return intConstE lit.value k l.pos
    | .decimalUnsigned =>
      -- GCC gives it `__int128` (C11 6.4.4.1p6: an extended integer type,
      -- signed as every candidate is), with this warning.
      warn l.pos "const.decimal-unsigned" "integer constant is so large that it is unsigned"
      profileCheck l.pos .int128 "an integer constant of that type"
      return intConstE lit.value .int128 l.pos
    | .tooLarge => fail l.pos "const.too-large" "integer constant is too large for its type"
  | .float l lit => floatConstant l.pos lit
  | .char l lit =>
    let (v, k) ← charConstant (← litDiagPos l) lit
    return intConstE v k l.pos
  | .string l lit => stringLiteral l.pos lit (← litDiagPos l)
  | .bool l b => return intConstE (if b then 1 else 0) .bool l.pos
  | .nullptr l =>
    if !(← isC23) then fail l.pos "expr.nullptr" "nullptr requires C23"
    return mkE (.intConst 0) (.ofType .nullptr) .rvalue l.pos
  | .generic l ctrl assocs => generic l.pos ctrl assocs
  | .stmtExpr l body => statementExpression l.pos body
  | .labelAddr l n =>
    -- GNU labels as values: the label must be one of this function's,
    -- checked at the end of the body.
    let some c ← getFn | fail l.pos "expr.label-outside-function" s!"label '{n}' referenced outside of any function"
    modifyFn fun c => { c with labelAddrs := c.labelAddrs.push (n, l.pos) }
    return mkE (.labelAddr (linkKey true c.index) n) (.ofType (.pointer (.ofType .void))) .rvalue l.pos
  | .index l a i =>
    let a ← elabRValue a
    let i ← elabRValue i
    let (p, n) := if a.ty.ty.isPointer then (a, i) else (i, a)
    if !p.ty.ty.isPointer || !n.ty.ty.isInteger then
      fail l.pos "expr.subscript" "subscripted value is neither array nor pointer"
    let .pointer pt := p.ty.ty | unreachable!
    -- GCC's pointer arithmetic on function pointers does not extend to
    -- subscripts: GCC rejects them.
    if pt.ty matches .function _ then
      fail l.pos "expr.subscript" "subscripted value is a pointer to function"
    let sum ← ptrAddE p n false l.pos
    return mkE (.deref sum true) pt .lvalue l.pos
  | .call l fn args =>
    let r := calleeWrappersOf fn (← call l.pos fn args)
    -- (The alignment of its value, in its scope, #548.)
    noteCallResultAlign r
    return r
  | .member l obj field =>
    let o ← elabRaw obj
    if o.ty.ty.isAtomic then atomicMember l.pos
    let .composite id := o.ty.ty
      | fail l.pos "expr.member" s!"request for member '{field}' in something not a structure or union"
    if !(← getComposite id).complete then
      fail l.pos "expr.incomplete" "member access in an incomplete type"
    let some path ← findMember id field
      | fail l.pos "expr.member" s!"no member named '{field}'"
    if let some (cid, _) := path.getLast? then checkDeprecatedMember cid field l.pos
    memberAccess o path l.pos
  | .arrow l ptr field =>
    let p ← elabRValue ptr
    let .pointer pt := p.ty.ty
      | fail l.pos "expr.member" s!"invalid type argument of '->'"
    if pt.ty.isAtomic then atomicMember l.pos
    let .composite id := pt.ty
      | fail l.pos "expr.member" s!"request for member '{field}' in something not a structure or union"
    if !(← getComposite id).complete then
      fail l.pos "expr.incomplete" "member access in an incomplete type"
    let some path ← findMember id field
      | fail l.pos "expr.member" s!"no member named '{field}'"
    if let some (cid, _) := path.getLast? then checkDeprecatedMember cid field l.pos
    memberAccess (mkE (.deref p false) pt .lvalue l.pos) path l.pos
  | .postInc l x => incDec l.pos false true x
  | .postDec l x => incDec l.pos false false x
  | .compoundLit l tn items b => compoundLiteral l tn items b
  | .unary l op x => unary l.pos op x
  | .sizeofExpr l x =>
    -- The operand is not a use (C11 6.9p5) when the result is an integer
    -- constant, not of a variable length array.
    exemptUses (exempt := fun r => return r.node matches .sizeofType ..) do
    let n0 ← vmSizeCount
    let x ← elabRaw x
    -- The operand is kept as written (`TypedSource.ExprNode.sizeofExpr`
    -- and `vlaSizeofExpr`), with what lowering makes of it.
    sizeofValue l x ((← get).vmSizeExprs != n0)
  | .sizeofType l tn =>
    exemptUses (exempt := fun r => return r.node matches .sizeofType ..) do
    let n0 ← vmSizeCount
    let (t, bs) ← withBounds (vmTypeName (elabTypeName (hooks ()) tn))
    -- The type name as written, at its own span (#530).
    keepWritten (.typeName none t tn.loc.pos (spanOf tn.loc))
    -- The size expressions of a variable length array type name are
    -- evaluated (6.5.3.4p2); of another type, whether they are is
    -- unspecified (6.7.6.2p5), and they are not: the node is marked when
    -- the type name had one, anywhere (`State.vmSizeExprs`).
    if let some sz ← vmSizeOf? t l.pos then
      return afterBounds (← boundStmts bs l.pos) (mkE (.vlaSizeof t sz) sz.ty .rvalue l.pos) l.pos
    let erased := (← get).vmSizeExprs != n0
    let n ← sizeOfType t l.pos "sizeof"
    -- (The size expressions are kept as written, not evaluated, #503.)
    keepBounds bs (← sizeConstE (.sizeofType · · erased) t n l.pos)
  | .alignofType l _ tn =>
    -- The result is an integer constant: nothing in the type name is a
    -- use (C11 6.9p5).
    exemptUses (exempt := fun _ => return true) do
    let n0 ← vmSizeCount
    let (t, bs) ← withBounds (vmTypeName (elabTypeName (hooks ()) tn))
    -- The type name as written, at its own span (#530).
    keepWritten (.typeName none t tn.loc.pos (spanOf tn.loc))
    -- Nothing in the type name is evaluated (6.5.3.4p3): the node is marked
    -- as `sizeof`'s is, and the size expressions are kept as written
    -- (#503).
    let erased := (← get).vmSizeExprs != n0
    keepBounds bs (← sizeConstE (.alignofType · · erased) t (← alignOfType t l.pos) l.pos)
  | .alignofExpr l x =>
    -- GNU `__alignof__` of an expression: an integer constant too.
    exemptUses (exempt := fun _ => return true) do
    let n0 ← vmSizeCount
    let x ← elabRaw x
    let erased := (← get).vmSizeExprs != n0
    -- The operand gives its alignment only (`dropped`).
    dropped x
    if isBitFieldOperand x then fail l.pos "expr.alignof-bitfield" "__alignof__ applied to a bit-field"
    bitFieldTypeCheck l.pos x "the operand of _Alignof"
    -- GNU `__alignof__` of a declared object or a member is the alignment
    -- it was declared with (`aligned`, `_Alignas`, `packed`), also through
    -- an indirection GCC folds (`*&x`); of any other expression, the
    -- alignment of its type, or of the pointer an indirection's operand
    -- converts (`Elab/Alignof.lean`, #356). Through a statement expression
    -- that is the lvalue, GCC gives its type's alignment (#392).
    let xt ← operandType x
    -- (A function designator restored to its qualified type keeps its
    -- declarations' alignment: `const F f __attribute__ ((aligned (64)))`,
    -- for a function type `F`, is 64.)
    let a ← if (xt != x.ty && !(x.ty.ty matches .function _)) || throughStmtExpr x then alignOfType xt l.pos else
      match ← alignofCandidates x l.pos with
      | #[a] => pure a
      | vs =>
        let what := if x.unparen.rawNode matches .deref .. then "this indirection depends on how GCC folds its pointer operand"
          else "this expression depends on whether GCC gives its value an aligned type \
            (a typedef with 'aligned') it is computed from"
        failUnsupported l.pos .alignofExpr "unsupported.alignof-expr"
          s!"__alignof__ of {what} (the value may be {" or ".intercalate (vs.toList.map toString)})"
    -- The alignment of the operand's type is an `alignofType` node; an
    -- alignment that is not its type's is only a constant. But a constant
    -- cannot carry the marker of a size expression the AST drops
    -- (`erasedVM`, the `sizeof-erased-vm` capability): the node is then
    -- an `alignofType` of the operand's type with that alignment
    -- (`Quals.align`, as an aligned typedef of it gives it), when that is
    -- its alignment (#447), and the operand is refused otherwise (a
    -- smaller alignment, a packed member's, a function's, or that of an
    -- incomplete type, a flexible array member's).
    -- (With the operand as written, `alignofExpr`, #503.)
    let withOperand (r : AExpr) : AExpr := mkE (.alignofExpr x r) r.ty r.cat r.loc
    if typeAlignOf? (← get) xt == some a then return withOperand (← sizeConstE (.alignofType · · erased) xt a l.pos)
    if erased then
      let xa := xt.withAlign a
      if typeAlignOf? (← get) xa == some a then return withOperand (← sizeConstE (.alignofType · · erased) xa a l.pos)
      fail l.pos "unsupported.alignof-erased-vm"
        s!"__alignof__ of an expression with a size expression that is not kept, whose value ({a}) is less than the alignment of its type, a function's or that of an incomplete type (the result could not record the dropped size expression)"
    return withOperand (intConstE a (← target).sizeT l.pos)
  | .cast l tn x => cast l.pos tn x
  | .binary l op a b => binary l.pos op a b
  | .cond l c a b => conditional l.pos c a b
  | .assign l op a b => assignment l.pos op a b
  | .comma l a b =>
    -- `(__vla_bound_N = e), rest` (a `__vla_bound` object, in the
    -- reserved name space, of the --emit=c output) sets a bound.
    if let some (u, r) ← reservedBoundAssign? a then
      let rest ← elabRValue b
      return mkE (.vlaBoundExpr u r rest) rest.ty .rvalue l.pos
    let a ← elabRValue a
    let b ← elabRValue b
    return mkE (.comma a b) b.ty .rvalue l.pos
  | .vaArg l ap tn =>
    let ap ← vaListPtr ap false
    let (t, bs) ← withBounds (elabTypeName (hooks ()) tn)
    -- C11 7.16.1.1p2: the type is one that a pointer to is spelled by
    -- appending `*`, which an array type is not, so the behaviour is
    -- undefined. GCC (11 to 15) stops with an internal error on a
    -- variable length array type, and reads a fixed array as an aggregate
    -- passed by value, which no argument can be.
    if t.ty.isVLA then
      fail l.pos "expr.va-arg-type" "va_arg of a variable length array type (C11 7.16.1.1p2: undefined)"
    if t.ty matches .array .. then
      fail l.pos "unsupported.va-arg-array" "va_arg of an array type (C11 7.16.1.1p2: undefined) is not supported"
    if t.ty.isFunction || t.ty.isVoid || !(← isComplete t.ty) then
      fail l.pos "expr.va-arg-type" "second argument to va_arg must be a complete object type"
    requireLongDouble l.pos t.ty
    -- The bounds of a pointer to a variable length array are evaluated
    -- with the `va_arg`, as with a cast.
    let pre ← if (← isVMM t.ty) then boundStmts bs l.pos else pure #[]
    -- GCC gives the value the type named, aligned types included.
    if t.quals.align > 0 then
      modify fun s => { s with valueAligns := s.valueAligns.insert l.pos t.quals.align }
    -- And `may_alias` (`State.mayAliasRvals`).
    if t.quals.mayAlias then
      modify fun s => { s with mayAliasRvals := s.mayAliasRvals.insert l.pos }
    -- (The type name as written, which the node's type is not, #514.)
    keepWritten (.typeName none t l.pos (spanOf l))
    return afterBounds pre (mkE (.vaArg ap) t.unqualNonAtomic .rvalue l.pos) l.pos
  | .offsetof l tn path => offsetof l.pos tn path
  | .typesCompatible l a b =>
    -- The bounds are kept, not evaluated.
    let (a, ab) ← withBounds (elabTypeName (hooks ()) a)
    let (b, bb) ← withBounds (elabTypeName (hooks ()) b)
    let r := compatibleType (← get) (typesCompatibleStrip a.ty) (typesCompatibleStrip b.ty)
    let v := intConstE (if r then 1 else 0) .int l.pos
    -- (Lowering drops the bounds, `dropped`.)
    for (_, x, _) in ab ++ bb do dropped x
    return mkE (.typesCompatible a b (ab.map fun (n, x, _) => (n, x)) (bb.map fun (n, x, _) => (n, x)) v) v.ty v.cat v.loc
  | .extension .. => elabRaw e
  | .realImag l imag x => complexPart l.pos imag x

/-- `sizeof x`, for an elaborated operand `x` (`elabRawNode`); `erased`:
`x` has a size expression of a variable length array declarator, or a
`typeof` operand of variably modified type (`State.vmSizeExprs`), which is
then not in the AST when the operand is not evaluated. -/
partial def sizeofValue (l : Syntax.Loc) (x : AExpr) (erased : Bool) : ElabM AExpr := do
  if isBitFieldOperand x then fail l.pos "expr.sizeof-bitfield" "sizeof applied to a bit-field"
  bitFieldTypeCheck l.pos x "the operand of sizeof"
  -- The operand of variable length array type is evaluated (6.5.3.4p2):
  -- its value is not needed, but its evaluation may have side effects or
  -- be undefined (`sizeof a[3]`). Evaluating a named array does nothing,
  -- nor does a designator through null pointers (`sizeof *(0 ? p : 0)`,
  -- the dimensions --emit=c prints); `*p` reads `p` and is evaluated
  -- (decision 55, #219; `trivialSizeofOperand`).
  -- The operand is an array (`vmSizeOf?`), whose evaluation lowering
  -- makes (`TypedSource.lowerVlaSizeof`).
  -- An operand lowering does not evaluate it drops (`dropped`), a size
  -- expression in the arm a constant condition does not select included
  -- (`*(0 ? (int (*)[n++])0 : 0)`, unmarked: docs/AST.md, *Size
  -- expressions the AST does not keep*).
  if let some sz ← vmSizeOf? x.ty l.pos then
    refuseUnsetBound x l.pos "sizeof" fun b => sz.namesLocal (· == b)
    let ev := !(trivialSizeofOperand x)
    if !ev then dropped x
    return mkE (.vlaSizeofExpr x sz ev) sz.ty .rvalue l.pos
  -- Otherwise the operand is not evaluated, and the node is marked when it
  -- had a size expression (C17 6.7.6.2p5 leaves its evaluation unspecified).
  let xt ← operandType x
  let n ← sizeOfType xt l.pos "sizeof"
  let r ← sizeConstE (.sizeofType · · erased) xt n l.pos
  dropped x
  return mkE (.sizeofExpr x r) r.ty r.cat r.loc

/-- GNU `__real__ x` and `__imag__ x` (`docs/AST.md`, *Complex
arithmetic*). -/
partial def complexPart (pos : SrcPos) (imag : Bool) (x : Syntax.Expr) : ElabM AExpr := do
  let e ← elabRaw x
  match e.ty.ty with
  | .complex k =>
    -- A `long double` part is rejected when its value is used, not here, so
    -- that `sizeof (__real__ z)` is accepted.
    return mkE (.complexPart imag e) (.mk (.float k) e.ty.quals none) e.cat pos
  -- A part of an atomic complex object, which GCC accesses as a plain
  -- object, is not supported, as member access in an atomic structure is
  -- not (`atomicMember`).
  | .atomic (.complex _) .. =>
    fail pos "unsupported.complex" "'__real__' and '__imag__' of an atomic complex object are not supported"
  | t =>
    if !t.isArithmetic then
      fail pos "expr.type" s!"wrong type argument to {if imag then "__imag__" else "__real__"}"
    -- On a real operand, `__real__ x` is `x`, and `__imag__ x` is a zero
    -- of its type, with `x` still evaluated; as written around it
    -- (`TypedSource.ExprNode.realImag`, #514).
    if !imag then return mkE (.realImag false e) e.ty e.cat e.loc
    requireLongDouble pos t
    let v ← lvalueConv e
    let tg ← target
    let zero := mkE (match t with | .float fk => .floatConst (.zero (tg.floatFormat fk)) | _ => .intConst 0)
      v.ty.unqual .rvalue pos
    let r := if !hasSideEffects v then mkE (.folded e zero) zero.ty zero.cat pos
      else mkE (.comma (conv .toVoid v (.ofType .void)) zero) v.ty.unqual .rvalue pos
    return mkE (.realImag true r) r.ty r.cat pos

partial def identifier (pos : SrcPos) (n : String) : ElabM AExpr := do
  -- (One lookup of the binding, for the deprecation, the binding and its
  -- type in its scope: `checkDeprecatedUse`, `lookupOrdinary`,
  -- `visibleLinkedType?`; ledger 72.)
  let s0 ← get
  let found := s0.ordinary.findDepth? n
  -- Every use of a deprecated entity, evaluated or not (GCC 14).
  if !s0.deprecations.noOrdinary then
    if let some (depth, b) := found then
      if let some info ← ordinaryDeprecation? n depth b then warnDeprecated pos info
  match found with
  | some (_, .enumConst v ty) => return mkE (.enumConst n v) ty .rvalue pos
  | some (_, .local name ty) => return mkE (.var (.local name)) ty .lvalue pos
  | some (depth, .global idx) =>
    let k := linkKey false idx
    noteUseKey k
    let st ← get
    -- With its type in the scope of the declaration (`Scope.linkedTypes`).
    let ty := (st.linkedTypeAt? depth n (.global idx)).getD st.globals[idx]!.type
    let g := mkE (.var (.global k)) ty .lvalue pos
    -- A block-scope static object of variably modified type, as declared.
    if let some vt := (← getFn).bind (·.staticViews[idx]?) then
      if (← get).inStaticInit then return g
      let a := mkE (.addrOf g) (.ofType (.pointer ty)) .rvalue pos
      return mkE (.deref (conv .pointerToPointer a (.ofType (.pointer vt))) false) vt .lvalue pos
    return g
  | some (depth, .function idx) =>
    -- GCC 14 gives a use the built-in's prototype (`oldStyleBuiltin`).
    if (← get).krBuiltinProto.contains idx then
      fail pos "unsupported.builtin"
        s!"a use of '{n}' after its old-style definition, which GCC 14 types with its built-in function's prototype, is not supported"
    -- A function with external linkage spelt as a builtin (#477): GCC 14
    -- calls the builtin, or the function, depending on the declaration's
    -- type, the arguments and the optimisation level, and a reference to
    -- it may be one to the C library's function (`&__builtin_strlen` is
    -- `strlen`).
    let st ← get
    if builtinSpelling st.opts n && (st.functions[idx]?.map (·.linkage)) == some .external then
      fail pos "unsupported.builtin-redeclaration"
        s!"a use of '{n}', declared as a function with external linkage, is not supported (GCC 14 calls the built-in function '{n}' or the declared one, depending on the declaration and the optimisation level)"
    let k := linkKey true idx
    noteUseKey k
    if n == "alloca" then
      if (← allocaFunction? idx).isSome then
        fail pos "unsupported.builtin"
          "a use of 'alloca' other than a call (GCC compiles it as a reference to an external 'alloca', which glibc does not define, or folds it to the builtin, depending on the optimisation level)"
    -- (`visibleLinkedType?`, by the binding found: `functionRef`, or else
    -- `functionDesignator`.)
    let st ← get
    match st.linkedTypeAt? depth n (.function idx) with
    | some t => return mkE (.var (.global k)) t .lvalue pos
    | none => return mkE (.var (.global k)) (.ofType (.function st.functions[idx]!.type)) .lvalue pos
  | some (_, .typedef _) => fail pos "expr.typedef" s!"unexpected type name '{n}'"
  | none =>
    -- `__func__` (C11 6.4.2.2), and GCC's older spellings.
    if let some c ← getFn then
      if n == "__func__" || n == "__FUNCTION__" || n == "__PRETTY_FUNCTION__" then
        -- One object per function, however often it is named.
        let units := (c.name.toUTF8.toList.map (·.toNat)).toArray.push 0
        let sym ← match c.funcName with
          | some sym => pure sym
          | none =>
            let sym ← freshOwned ".str"
            modify fun s => { s with strings := s.strings.push { symbol := sym, elem := .char, units, func := true } }
            addSymbol sym .string
            modifyFn fun c => { c with funcName := some sym }
            pure sym
        let t : QualType := .ofType (.array (.mk (.int .char) { const := true } none) (.fixed units.size))
        return mkE (.stringLit sym) t .lvalue pos
    if ["true", "false", "nullptr"].contains n && !(← isC23) then
      let before := if n == "nullptr" then "use NULL from <stddef.h>" else "<stdbool.h> defines it as a macro"
      let msg := s!"'{n}' is a keyword in C23 (-std=c23); before C23, {before}"
      let note : DiagNote := { range := rangeAt pos, message := msg }
      let d := Diagnostic.error "expr.undeclared" s!"'{n}' undeclared" (rangeAt pos)
      report { d with notes := [note] }
      throw ()
    fail pos "expr.undeclared" s!"'{n}' undeclared"

partial def generic (pos : SrcPos) (ctrl : Syntax.Expr) (assocs : Array GenericAssoc)
    (known : Option Nat := none) : ElabM AExpr := do
  -- Which association is selected is known once every type before the
  -- matching one is; the default is selected when none matches, so when an
  -- association with a type follows it, the selection is found first, by
  -- typing the whole selection with every effect then undone, as
  -- `initArrayLength` does, so that the default is typed as selected only
  -- when it is.
  let early := match assocs.findIdx? (fun | .mk _ none _ => true | _ => false) with
    | some d => (assocs.extract (d + 1) assocs.size).any fun | .mk _ (some _) _ => true | _ => false
    | none => false
  if early && known.isNone then
    let s0 ← get
    let r ← tryCatch (some <$> generic pos ctrl assocs (some assocs.size)) fun _ => pure none
    set (s0.withDigestsOf (← get))
    if let some (.mk (.generic _ _ _ _ k) _ _ _ _) := r then
      return ← generic pos ctrl assocs (some k)
  -- The controlling expression is not evaluated; its type after lvalue
  -- conversion selects the association (C17 6.5.1.1p2). The value of a
  -- bit-field has GCC's type of the field (`bitFieldOwnType`).
  -- In C23 the controlling expression and the other associations'
  -- expressions are not uses (C23 6.9.1p5); in C11 and C17 they are
  -- (C11 6.9p5 exempts only `sizeof` and `_Alignof`; decision 78): the
  -- uses (`State.extUses`) of each are recorded on their own
  -- (`usesRegion`), and in C23 only the selected expression's are added.
  -- A type name is no association's expression: its uses count.
  let c23 ← isC23
  let (raw, ctrlUses) ← usesRegion (elabRaw ctrl)
  if !c23 then mergeUses ctrlUses
  bitFieldTypeCheck pos raw "the controlling expression of _Generic"
  let c ← lvalueConv raw
  let s0 ← get
  let ct : QualType := match (bitFieldValue? s0 raw).bind (bitFieldOwnType s0) with
    | some t => QualType.ofType t
    -- A pointer to a qualified function type as the pointer to the
    -- unqualified one, as in GCC (`dropFnQuals`, #384).
    | none => dropFnQuals c.ty.unqual
  -- Each association in source order, its type name and then its
  -- expression, whether or not it is selected: a tag or an enumerator
  -- declared in either is in scope from its declaration on (C17 6.2.1p4,
  -- p7), for the later associations and after the selection (#344). The
  -- expressions of the associations not selected are typed and checked
  -- (6.5.1.1p3) but not evaluated: lowering drops them (`typedInPlace`),
  -- as it drops the operand of `sizeof`.
  let mut chosen : Option Nat := none
  let mut dflt : Option Nat := none
  let mut seen : Array QualType := #[]
  let mut types : Array (Option QualType) := #[]
  let mut exprs : Array AExpr := #[]
  -- The expressions typed as the selected one: the one whose type matches,
  -- or the default when none does (`known`, or none before it; the probe,
  -- `known` past the end, types it as selected, which nothing keeps).
  let mut asSelected : Array Bool := #[]
  let mut added : Array (Std.HashSet String) := #[]
  for h : i in [0:assocs.size] do
    let .mk l ty x := assocs[i]
    match ty with
    | none =>
      if dflt.isSome then error l.pos "expr.generic-default" "duplicate default association"
      dflt := some i
      types := types.push none
    | some tn =>
      let (t, _) ← withBounds (elabTypeName (hooks ()) tn)
      if (← isVMM t.ty) then
        error l.pos "expr.generic-type" "association type must not be variably modified"
      else if t.ty.isFunction || (!(← isComplete t.ty)) then
        error l.pos "expr.generic-type" "association type must be a complete object type"
      let s ← get
      if seen.any (fun u => compatibleQual s u t) then
        error l.pos "expr.generic-duplicate" "two associations have compatible types"
      seen := seen.push t
      types := types.push (some t)
      if chosen.isNone && compatibleQual s ct t then chosen := some i
    let sel := match known with
      | some k => if k < assocs.size then k == i else if ty.isSome then chosen == some i else chosen.isNone
      | none => if ty.isSome then chosen == some i else chosen.isNone
    asSelected := asSelected.push sel
    let (e, u) ← usesRegion (if sel then elabRaw x else typedInPlace (elabRaw x))
    exprs := exprs.push e
    if c23 then added := added.push u else mergeUses u
  let some sel := chosen <|> dflt
    | fail pos "expr.generic-no-match" s!"no association matches the type '{← showType ct}'"
  if c23 then mergeUses ((added[sel]?).getD {})
  let some x := exprs[sel]? | fail pos "expr.generic-no-match" "no association selected"
  -- Lowering drops the controlling expression and the other associations
  -- (`dropped`); the tree keeps them as typed.
  dropped raw
  let mut others : Array AExpr := #[]
  for h : i in [0:exprs.size] do
    if i != sel then
      if asSelected[i]?.getD false then dropped exprs[i]
      others := others.push exprs[i]
  return mkE (.generic raw x types others sel) x.ty x.cat x.loc x.span

partial def call (pos : SrcPos) (fn : Syntax.Expr) (args : Array Syntax.Expr) : ElabM AExpr := do
  -- A parenthesised function designator is the designator: `(f)(x)` is
  -- `f(x)`, with the parentheses kept (`written`).
  let written := fn
  let fn := fn.unparen
  -- `alloca`, through parentheses, `*` and `&` (`allocaCall`).
  if let some (l, "alloca") := calleeName? fn then
    if let some r ← allocaCall pos l args (written matches .ident ..) then
      -- (A use of `alloca` as `identifier`'s are, if it is declared.)
      checkDeprecatedUse "alloca" l.pos
      return r
  -- Builtins with special typing. A declaration of the builtin's name in
  -- scope (an object, a parameter, an enumeration constant, a typedef name
  -- or a function) hides the builtin, as in GCC 14, which looks the name
  -- up first (#477): the call is an ordinary call of what it denotes (an
  -- error for an object that is not a function or a pointer to one, and
  -- `unsupported.builtin-redeclaration` for a function with external
  -- linkage, `identifier`). A declaration whose scope has ended, or one
  -- with linkage in another block, does not.
  if let .ident _ n := fn then
    if let some d := (← get).opts.builtins.find? (·.name == n) then
      return ← embedderCall pos d args
    if n.startsWith "__" && (← lookupOrdinary n).isSome then
      return ← callWith pos (← elabRValue written) args
    match n with
    | "__builtin_expect" =>
      if h : args.size = 2 then
        -- `long __builtin_expect(long, long)`: the value of the first
        -- argument, converted to `long` (#400). GCC evaluates the hint and
        -- the value in the order of a call's arguments (the hint first on
        -- x86-64, the value first on AArch64, #538), with a call's sequence
        -- points, unless it
        -- folds the value to a constant, when it drops the hint
        -- (`expectOpaque`). Without side effects the call is the value; a
        -- hint without side effects is dropped; one with side effects is
        -- kept where GCC keeps it, and refused where GCC may drop it.
        let a ← elabRValue args[0]
        let b ← elabRValue args[1]
        let bv ← convertAssign b (intType .long) "argument 2 of __builtin_expect"
        let v ← convertAssign a (intType .long) "argument 1 of __builtin_expect"
        let hint := hasSideEffects b
        -- (Only computed when it matters: nested calls cost what they are
        -- written as.)
        let ice := hint && !hasConstantP v && (evalIntConstExpr (← get) v.toAstConst).run false matches .ok _
        if hint && !ice && !expectOpaque v then
          fail pos "unsupported.builtin-expect"
            "__builtin_expect with a hint that has side effects, of a value GCC may fold to a constant (and then not evaluate the hint), is not supported"
        let hint := hint && !ice
        -- A value whose side effects a constant leaves unevaluated (`0 &&
        -- k++`, which GCC folds) needs no sequence points: the call stays
        -- a constant.
        let seq := !hint && hasSideEffects a &&
          !((evalIntConst (← get) v.toAstConst).run false matches .ok _)
        -- The sequenced call is a statement expression in the AST.
        if hint || seq then
          profileCheck pos .stmtExpr "a __builtin_expect whose operands have side effects (a statement expression in the AST)"
        -- (Lowering drops an expected value it does not evaluate, `dropped`.)
        if !hint then dropped b
        -- GCC for AArch64 evaluates the value first, then the hint (#538):
        -- the value is held in a temporary, which lowering makes
        -- (`TypedSource.BuiltinLowering.sequencedArg`).
        let temp ← if !(hint && (← target).isAArch64) then pure none else do
          if expectReadsLate a b then
            fail pos "unsupported.builtin-expect"
              "__builtin_expect with a hint that writes an automatic object its value reads is not supported on AArch64 (GCC reads the object before or after the hint, depending on whether its address is taken anywhere in the function)"
          let name ← freshTemp .stmtExprValue
          let ty := intType .long
          let al := (typeAlign? (← get) ty.ty).getD 1
          -- In the function's list only: the statement expression lowering
          -- makes lists it.
          some <$> addLocal { name, type := ty, align := al, loc := pos } (inBlock := false)
        return expectCall n a b bv v seq hint temp
      else fail pos "expr.builtin-args" "__builtin_expect takes two arguments"
    | "__builtin_constant_p" =>
      if h : args.size = 1 then
        -- The argument is not evaluated, but it must be a valid
        -- expression; a valid one that is not constant folds to 0. GCC
        -- also counts a string literal (whose decayed address is constant).
        -- A tag or an enumerator it declares is in scope from there on
        -- (C17 6.2.1p4, p7; #344); lowering drops the argument
        -- (`typedInPlace`), as it drops the operand of `sizeof`. The
        -- truths and comparisons of addresses in it are constant only
        -- where GCC 14 folds them there (`ConstantP.rewrite`, #382), not
        -- as a static initialiser folds them.
        let (a, r) ← do
          let a ← typedInPlace (elabRValue args[0])
          let s1 ← get
          let a' := ConstantP.rewrite s1 a
          pure (a, match (evalIntConst s1 a'.toAstConst).run false with
            | .ok _ => true
            | .error _ => match a.node with
              | .conv .arrayDecay y _ _ _ => (y.node matches .stringLit _)
              | _ =>
                -- A floating or complex constant expression that GCC folds:
                -- with a finite value, and no complex `*` or `/` left for
                -- run time (black-box tests).
                !hasRuntimeComplex a && match (evalArithV s1 a').run false with
                  | .ok (.flt b, false) => b.isFinite
                  | .ok (.cpx re im, false) => re.isFinite && im.isFinite
                  | _ => false)
        return builtinCallE n #[] #[a] (.intConst (if r then 1 else 0)) (intType .int) .rvalue pos
      else fail pos "expr.builtin-args" "__builtin_constant_p takes one argument"
    | _ =>
      -- (With the arguments as written that typing folds into the call,
      -- #508.)
      if let some r ← withFoldedArgs (builtinCall pos n args) then
        -- (A use of a declaration of the builtin's name, if there is one.)
        checkDeprecatedUse n pos
        return r
  -- An undeclared identifier as the callee, not parenthesised: GCC 14
  -- makes an implicit declaration of `h(1)` only, as C90 6.3.2.2 does for
  -- an expression that "consists solely of an identifier"; `(h)(1)` is
  -- `expr.undeclared` (black-box tests, #398).
  let f ← match written with
    | .ident l n =>
      match ← lookupOrdinary n with
      | none =>
        -- An object with linkage whose declaration is no longer in scope
        -- (`extern int (*h)(int);` in another block, C11 6.2.1p4): GCC 14
        -- calls through it, with its type, without a diagnostic (black-box
        -- tests, #398), and only so: `h` is undeclared elsewhere.
        if let some (.global idx) := (← get).linked[n]? then
          let (r, ty) ← globalRef idx
          -- (Used, C11 6.9p5, as in `identifier`; deprecated as declared.)
          noteUse false idx
          if let some info := (← get).deprecations.globals[idx]? then warnDeprecated l.pos info
          return ← callWith pos (← lvalueConv (parensOf written (mkE (.var r) ty .lvalue l.pos))) args
        -- A function that a declaration no longer in scope made deprecated
        -- (`extern void h(void) __attribute__((deprecated));` in another
        -- block) is still deprecated (GCC 14).
        if let some (.function idx) := (← get).linked[n]? then
          if let some info := (← get).deprecations.functions[idx]? then warnDeprecated l.pos info
        -- The implicit declaration's designator, with the name's span.
        let e ← implicitCallee l.pos l.first n
        -- The identifier is used (C11 6.9p5) as any other (`identifier`):
        -- the function the declaration binds it to.
        if let some (.function idx) ← lookupOrdinary n then noteUse true idx
        match e with
        | .mk (.conv .functionDecay d fc fa rp) t c pl sp =>
          let d := parensOf written d
          pure (.mk (.conv .functionDecay d fc fa rp) t c pl d.span)
        | e => pure e
      | _ => elabRValue written
    | _ => elabRValue written
  callWith pos f args

/-- The call of the elaborated callee `f` with the arguments `args`
(`call`). -/
partial def callWith (pos : SrcPos) (f : AExpr) (args : Array Syntax.Expr) : ElabM AExpr := do
  -- Through a pointer to a qualified function type, the call is through
  -- the pointer to the unqualified one (`unqualCallee`, #384).
  let f := unqualCallee f
  let ft ← match f.ty.ty with
    | .pointer p => match p.ty with
      | .function ft => pure ft
      | _ => fail pos "expr.call" "called object is not a function or function pointer"
    | _ => fail pos "expr.call" "called object is not a function or function pointer"
  let ret := ft.ret
  if !ret.ty.isVoid && !(← isComplete ret.ty) then
    fail pos "expr.incomplete" "calling a function with an incomplete return type"
  let mut out : Array AExpr := #[]
  let params := ft.params.toArray
  -- `--empty-params-as-void` (#460): a call with arguments of a function
  -- whose definition has an empty `()` is refused, wherever it is, and
  -- whatever declaration it sees (GCC accepts `int abs() { ... } int
  -- abs(int);`, after which `abs(1)` sees a prototype). Which definition
  -- that is is known at the end (a `gnu_inline` one may be replaced), so
  -- every such call is recorded and `finish` decides; but not one that the
  -- prototype `(void)` refuses below already.
  if !args.isEmpty && (← get).opts.emptyParamsAsVoid &&
      !(ft.prototyped && ft.params.isEmpty && !ft.variadic) then
    if let some idx := designatedFunction? f then
      if let some fd := (← get).functions[idx]? then
        modify fun st => { st with argCalls := st.argCalls.push (fd.name, pos, args.size) }
  -- A last argument `__builtin_va_arg_pack()` passes the variadic arguments
  -- of the enclosing function's call.
  let (args, pack) ← vaArgPackArg args ft
  if ft.prototyped then
    if args.size < params.size || (args.size > params.size && !ft.variadic) then
      fail pos "expr.call-args" s!"wrong number of arguments: expected {params.size}, got {args.size}"
  -- An argument for a parameter of an enumerated type that is still
  -- incomplete is converted after every argument is elaborated: a later
  -- argument may complete the type (`g(1, sizeof(enum E { A }))`), as in
  -- GCC, which applies the prototype's conversions then (#176). If it is
  -- still incomplete, the conversion is an error (`conv.incomplete`).
  let mut deferred : Array Nat := #[]
  for h : i in [0:args.size] do
    let a ← elabRValue args[i]
    if ft.prototyped && i < params.size then
      if isIncompleteEnum (← get) params[i]!.ty then
        deferred := deferred.push i
        out := out.push a
      else
        out := out.push (← convertArgument a params[i]! s!"argument {i + 1}" (charSign := true))
    else
      -- A variadic or unprototyped argument passes a value (6.5.2.2p4).
      if a.ty.ty.isVoid then
        fail (exprPos args[i]) "expr.void-argument" s!"argument {i + 1}: invalid use of a void expression"
      out := out.push (← defaultArgPromote a)
  for i in deferred do
    out := out.set! i (← convertArgument out[i]! params[i]! s!"argument {i + 1}" (charSign := true))
  requireLongDouble pos ret.ty
  -- The value of a call has the unqualified, non-atomic return type
  -- (6.5.2.2p5, 6.7.6.3p5 as GCC reads it).
  return mkE (.call f (out ++ pack.toArray) ft false) ret.unqualNonAtomic .rvalue pos

/-- Whether the current function may use `__builtin_va_arg_pack` and
`__builtin_va_arg_pack_len` (`name`): it is a variadic inline definition
with external linkage that may be an inline definition only (`extern
inline` with `gnu_inline`, as glibc's fortification wrappers are, or C99
`inline`), whose body GCC never compiles on its own; `finish` checks that
it is one. GCC rejects the builtins in a function it compiles
(`expr.va-arg-pack`); in a `static inline` one, which it may inline
everywhere (`always_inline`), they are not supported. -/
partial def vaArgPackContext (pos : SrcPos) (name : String) : ElabM Unit := do
  let some c ← getFn | fail pos "expr.va-arg-pack" s!"invalid use of '{name}()' outside a function"
  if !c.variadic then
    fail pos "expr.va-arg-pack" s!"invalid use of '{name}()' in a function with fixed arguments"
  if !c.inlineDef then
    let st ← get
    -- GCC accepts it in a `static` inline function whose calls it all
    -- inlines (`always_inline`).
    if (st.functions.find? (·.name == c.name)).any fun f => f.isInline && f.linkage == .internal then
      fail pos "unsupported.builtin" s!"'{name}()' is supported only in an inline definition with external linkage"
    fail pos "expr.va-arg-pack" s!"invalid use of '{name}()' in a function that has an external definition or is not inline"
  if !(← get).vaArgPackUses.any (·.1 == c.name) then
    modify fun st => { st with vaArgPackUses := st.vaArgPackUses.push (c.name, name, pos) }

/-- A call's arguments, without a last `__builtin_va_arg_pack()` (C syntax),
and that argument's node (`Builtin.vaArgPack`), which must follow at least
the fixed arguments of a variadic prototype `ft` (GCC manual, *Constructing
Calls*), in a function where it may be used (`vaArgPackContext`). -/
partial def vaArgPackArg (args : Array Syntax.Expr) (ft : FunType) :
    ElabM (Array Syntax.Expr × Option AExpr) := do
  let isPack (f : Syntax.Expr) : Bool := match f.unparen with
    | .ident _ "__builtin_va_arg_pack" => true
    | _ => false
  match args.back?.map Syntax.Expr.unparen with
  -- An embedder's builtin of that name is the embedder's (docs/INTERFACE.md).
  | some (.call l f xs) =>
    if !isPack f then return (args, none)
    if (← get).opts.builtins.any (·.name == "__builtin_va_arg_pack") then return (args, none)
    -- As is a declaration of the name in scope (#477, `call`).
    if (← lookupOrdinary "__builtin_va_arg_pack").isSome then return (args, none)
    if !xs.isEmpty then fail l.pos "expr.builtin-args" "__builtin_va_arg_pack takes 0 arguments"
    vaArgPackContext l.pos "__builtin_va_arg_pack"
    if !ft.prototyped || !ft.variadic || args.size - 1 < ft.params.length then
      fail l.pos "expr.va-arg-pack" "'__builtin_va_arg_pack()' must be passed in the variable arguments of a variadic function"
    -- (With its span, and the parentheses written around it and around
    -- its name, #514.)
    let b := mkE (.builtin .vaArgPack #[] "__builtin_va_arg_pack" false) (.ofType .void) .rvalue l.pos (spanOf l)
    return (args.pop, some (parensOf args.back! (calleeWrappersOf f b)))
  | _ => return (args, none)

/-- The callee `n`, written alone, of a call where no declaration of `n`
is visible (`call`): when the latest declaration of `n` with linkage is
an implicit one (`State.implicitLast`), `n` declared again in this
scope, with its type, without a diagnostic, as GCC 14 does (black-box
tests, #398: `{ h(1); } h(2); (h)(3);` gives one warning); and otherwise
an implicit declaration (`implicitDeclaration`). -/
partial def implicitCallee (pos : SrcPos) (tok : Nat) (n : String)
    (ft : FunType := .mk (intType .int) [] false false) : ElabM AExpr := do
  let st ← get
  if let (some ift, some (.function idx)) := (st.implicitLast[n]?, st.linked[n]?) then
    bindImplicit n idx ift
    let (r, _) ← functionRef idx
    return ← lvalueConv (mkE (.var r) (.ofType (.function ift)) .lvalue pos)
  implicitDeclaration pos tok n ft

/-- Bind `n` to the function `idx` that an implicit declaration of type
`ft` declares, or declares again (`implicitCallee`), in the innermost
block (`implicitDepth`), where it has that type (`Scope.linkedTypes`): it
is not visible after the block ends, as in GCC 14 (black-box tests,
#398: `int (*p)() = h;` after a function whose body calls `h(1)` is
`expr.undeclared`). -/
partial def bindImplicit (n : String) (idx : Nat) (ft : FunType) : ElabM Unit := do
  let d ← implicitDepth
  bindOrdinaryIn d n (.function idx)
  setLinkedTypeIn d n (.function idx) (.ofType (.function ft))
  modify fun s => { s with implicitLast := s.implicitLast.insert n ft }

/-- An implicit function declaration (C89): an error, or with
`-fpermissive` a warning and the declaration `extern int f();`, whose
identifier is the token `tok` (`DeclTokens`), in the innermost block
(`bindImplicit`). -/
partial def implicitDeclaration (pos : SrcPos) (tok : Nat) (n : String)
    (ft : FunType := .mk (intType .int) [] false false) : ElabM AExpr := do
  -- An error, or with `-fpermissive` or the warning options that make
  -- GCC accept it (`permerror`) a warning or nothing.
  if ← permerror .implicitFunctionDeclaration pos "decl.implicit-function"
      s!"implicit declaration of function '{n}'" then
    throw ()
  -- A function of another name whose assembler name is `n` shares its
  -- symbol (`resolveSymbols`).
  let idx := (← get).functions.size
  -- At file scope only in a type (`__typeof__(f()) x;`, with `-fpermissive`).
  let scope : Ast.DeclScope := if (← implicitDepth) == 0 then .file else .block
  let dl ← declaredAt { name := tok, last := none }
    { loc := pos, scope, status := .declaration, storage := .none, implicit := true }
  -- The function the frontend declared on first use, for a builtin's call
  -- of the library function `n` (`externFunction`): the declaration
  -- declares it, with its prototype, as GCC 14 gives an implicit
  -- declaration of a built-in function the built-in's type (#389).
  if let some (mi, _) := (← get).madeFunctions[n]? then
    modify fun s => { s with
      functions := s.functions.modify mi fun f => { f with declLocs := f.declLocs.push dl },
      madeFunctions := s.madeFunctions.erase n,
      linked := s.linked.insert n (.function mi) }
    bindImplicit n mi (← get).functions[mi]!.type
    return ← lvalueConv (← functionDesignator mi pos)
  -- After a declaration of the function `n` with linkage that is no
  -- longer in scope (`extern int h(int);` in another block, C11 6.2.1p4),
  -- the implicit declaration is another declaration of that function
  -- (6.2.2p4), as in GCC 14 (black-box tests, #398): one of a type
  -- incompatible with its type (`double h(int)`, `int h(char)`) is an
  -- error, as in GCC; a compatible one gives it no prototype where it is
  -- visible, since no earlier declaration of it is visible (6.2.7p4), so
  -- the call and the later ones in its scope are without the prototype
  -- (`h(1, 2)`). A built-in library function of GCC's, to which GCC gives
  -- the built-in's type (#413), is not supported (nor a function with
  -- internal linkage, which cannot be out of scope: a file-scope
  -- declaration declares it).
  match (← get).linked[n]? with
  | some (.function idx) =>
    let st ← get
    let f := st.functions[idx]!
    if (builtinType? (← dialect) n).isSome || f.linkage != .external then
      fail pos "unsupported.implicit-redeclaration"
        s!"implicit declaration of '{n}' after a declaration of it that is not in scope, which GCC 14 types as its built-in function; not supported"
    -- (After an old-style definition whose parameters GCC forgets, the
    -- composite of the later declarations, as `declareFunction` checks.)
    let forgotten := st.krForgotten[idx]?
    if !compatibleFun st (forgotten.getD f.type) ft then
      fail pos "decl.conflicting-types" s!"incompatible implicit declaration of function '{n}'"
    modify fun s => { s with
      functions := s.functions.modify idx fun f =>
        { f with type := respellFun (compositeFun st f.type ft) f.type, declLocs := f.declLocs.push dl },
      krForgotten := match forgotten with
        | some c => s.krForgotten.insert idx (compositeFun st c ft)
        | none => s.krForgotten,
      redeclarations := s.redeclarations + 1 }
    bindImplicit n idx ft
    let (r, _) ← functionRef idx
    return ← lvalueConv (mkE (.var r) (.ofType (.function ft)) .lvalue pos)
  -- (A call of an object declared so is not an implicit declaration,
  -- `call`, `allocaCall`.)
  | some _ =>
    fail pos "unsupported.implicit-redeclaration"
      s!"implicit declaration of '{n}' after a declaration of an object '{n}' that is not in scope; not supported"
  | none => pure ()
  let fd : TypedSource.FunctionDecl :=
    { name := n, symbol := n, type := ft, linkage := .external, definition := .none,
      isInline := false, noreturn := false, loc := pos, declLocs := #[dl] }
  modify fun s => { s with functions := s.functions.push fd }
  if let some aux := builtinFunAux? (← dialect) n then
    modify fun s => { s with funAux := s.funAux.insert idx aux }
  addSymbol n (.function idx)
  modify fun s => { s with linked := s.linked.insert n (.function idx) }
  bindImplicit n idx ft
  lvalueConv (← functionDesignator idx pos)

partial def incDec (pos : SrcPos) (pre inc : Bool) (x : Syntax.Expr) : ElabM AExpr := do
  let lhs ← elabRaw x
  checkModifiable lhs (if inc then "increment operand" else "decrement operand")
  if lhs.ty.ty.isAtomic then
    let op := match pre, inc with
      | true, true => "++x" | true, false => "--x" | false, true => "x++" | false, false => "x--"
    let v ← atomicIncDec pos pre inc lhs
    return mkE (.atomicCompound op lhs none (atomicChoice v)) v.ty v.cat v.loc
  match lhs.ty.ty with
  | .pointer q =>
    if q.ty.isVLA then
      return mkE (.vmPtrIncDec pre inc lhs (← vmPtrElemSize pos lhs)) lhs.ty.unqual .rvalue pos
    let sz ← pointeeSize lhs.ty.ty pos
    return mkE (.ptrIncDec pre inc lhs sz) lhs.ty.unqual .rvalue pos
  | t =>
    if !t.isArithmetic then fail pos "expr.type" "wrong type argument to increment or decrement"
    requireLongDouble pos t
    if t.isComplex then
      fail pos "unsupported.complex" "increment or decrement of a complex value is not supported"
    let t := match bitFieldPromotion (← get) lhs with
      | some k => CType.int k
      | none => t
    let ct ← commonType t (.int .int) pos
    let k ← arithKind ct pos
    return mkE (.incDec pre inc lhs k (.ofType ct) false) lhs.ty.unqual .rvalue pos

/-- The element size of `++`, `--`, `+=` and `-=` on the pointer lvalue
`lhs` to a variable length array (`vmPtrIncDec`, `vmPtrCompoundAssign`):
the canonical size expression of the pointee. -/
partial def vmPtrElemSize (pos : SrcPos) (lhs : AExpr) : ElabM AExpr := do
  let .pointer q := lhs.ty.ty | fail pos "internal.vla" "expected a pointer"
  let some sz ← vmSizeOf? q pos | fail pos "internal.vla" "no size for a variable length array"
  return sz

/-- `++` and `--` on an atomic object: an atomic read-modify-write, as
`x += 1` (6.5.2.4p2, 6.5.3.1p2), whose value is the old value for the
postfix forms. -/
partial def atomicIncDec (pos : SrcPos) (pre inc : Bool) (lhs : AExpr) : ElabM AExpr := do
  let vt := lhs.ty.valueType
  let one := intConstE 1 .int pos
  match vt.ty with
  | .pointer q =>
    if q.ty.isVLA then return ← vmAtomicPtrAdd pos lhs one (!inc) (!pre)
    let sz ← pointeeSize vt.ty pos
    atomicRMWOn pos lhs (.ptrAdd sz !inc) one !pre
  | t =>
    if !t.isArithmetic then fail pos "expr.type" "wrong type argument to increment or decrement"
    requireLongDouble pos t
    if t.isComplex then
      fail pos "unsupported.complex" "increment or decrement of a complex value is not supported"
    let ct ← commonType t (.int .int) pos
    let k ← arithKind ct pos
    atomicRMWOn pos lhs (.arith (if inc then .add else .sub) k (.ofType ct) .usualArith .assign)
      (convTo .usualArith one ct) !pre

/-- `p += n`, `p -= n`, `++` and `--` on an atomic pointer to a variable
length array (C11 6.5.16.2p3): the read-modify-write in bytes that GCC's
fetch builtins perform (`ptrAdd 1`), of `n` times the canonical size of the
pointee, as `__atomic_add_fetch (&p, n * sizeof *p, __ATOMIC_SEQ_CST)`
gives it: the product, converted to `ptrdiff_t`. -/
partial def vmAtomicPtrAdd (pos : SrcPos) (lhs n : AExpr) (sub fetchOld : Bool) : ElabM AExpr := do
  let vt := lhs.ty.valueType
  let .pointer q := vt.ty | fail pos "internal.vla" "expected a pointer"
  let some sz ← vmSizeOf? q pos | fail pos "internal.vla" "no size for a variable length array"
  let tg ← target
  -- Converted to `ptrdiff_t` directly: through the pointer type, which
  -- has the same value, a negative offset would be an address that does
  -- not convert back to `ptrdiff_t` (C11 6.3.2.3p6).
  let v ← castTo pos (intType tg.ptrdiffT) (← arithmetic .mul n sz pos)
  atomicRMWOn pos lhs (.ptrAdd 1 sub) v fetchOld

/-- An atomic read-modify-write of the plain operators on an atomic object:
sequentially consistent (`atomicRMWOrLoop`). -/
partial def atomicRMWOn (pos : SrcPos) (lhs : AExpr) (op : Ast.AtomicRMWOp) (v : AExpr)
    (fetchOld : Bool) : ElabM AExpr :=
  atomicRMWOrLoop pos op lhs v fetchOld (.const .seqCst)

/-- The operands `ops` of an atomic builtin with a memory order or `weak`
argument that has side effects, in the order of its arguments, evaluated
unsequenced with each other, as the arguments of a call are (C11
6.5.2.2p10): each one marked `true` is stored in a temporary
(`__atomic_tmp.N`), which the operation then reads; one marked `false` (a
`weak` argument the operation does not take) is only evaluated. Returns
the operands to bind, with their temporaries, whose evaluation lowering
makes (`TypedSource.LowerAtomic.unseq`), `(void)(L1 + ... + Ln)` with the leaves
`((void)(tmp = e), 0)` and `((void)e, 0)` (the operands of `+` are
unsequenced; the leaves are in GCC's order of evaluation of the builtin's
operands on the target, from the first to the last on AArch64, from the
last to the first on x86-64 (black-box tests, GCC 11 to 15), in which GCC evaluates a sum at `-O0`, so that
the `--emit=c` output keeps GCC's order), and the operands: the
temporaries' values, and the constants as they are. -/
partial def bindUnseq (pos : SrcPos) (ops : Array (AExpr × Bool)) : ElabM (AtomicPre × Array AExpr) := do
  let mut out : Array (AExpr × Option TypedSource.LocalDecl) := #[]
  let mut refs : Array AExpr := #[]
  for (e, keep) in ops do
    if keep && e.node matches .intConst _ | .floatConst _ | .complexConst .. then
      refs := refs.push e
      continue
    if keep then
      let tmp ← reserveTemp e.ty.unqual pos
      out := out.push (e, some tmp)
      refs := refs.push (tempRead tmp e.ty.unqual pos)
    else
      out := out.push (e, none)
  return (.unseq out, refs)

/-- The pointer to an object operand `obj` of an atomic builtin, `*p`. -/
partial def objPointer (obj : AExpr) : AExpr :=
  match obj.node with
  | .deref q _ => q
  | _ => mkE (.addrOf obj) (.ofType (.pointer obj.ty)) .rvalue obj.loc

/-- An atomic read-modify-write `op` of the object `obj` with the operand
`v` and the order `o`: the `atomicRMW` node on a lock-free object (with a
run-time order taken as `seq_cst`, as GCC does), and otherwise a
compare-exchange loop through the generic `libatomic` functions
(`casLoop`), which take the order at run time. Outside a function, where
the operation is never evaluated (`sizeof`, `typeof`) or is not constant,
it stays the node. -/
partial def atomicRMWOrLoop (pos : SrcPos) (op : Ast.AtomicRMWOp) (obj v : AExpr) (fetchOld : Bool)
    (o : OrderArg) (lf? : Option Bool := none) : ElabM AExpr := do
  -- (Whether the object is lock-free depends on how it is designated: a
  -- member of a packed structure may not be; `lf?` is the answer for the
  -- object before its address was bound, `unseqRMW`.)
  let lf := lf?.getD (lockFreeObj (← get) obj)
  let node := mkE (.atomicRMW op obj v fetchOld (match o with
      | .const o => o
      | .runtime _ => .seqCst)) obj.ty.valueType .rvalue pos
  if lf then return node
  if !(← tempsAvailable pos) then return node
  casLoop pos op obj v fetchOld o

/-- A read-modify-write of an object that is not lock-free, as a
compare-exchange loop through the generic `libatomic` functions, with the
order `o` (and, for the loads and the failures, `o` without its release
part), and the operand `v` and the object's address each evaluated once,
unsequenced with each other, as the operands of the operation are (the
temporaries `p` and `val` are set in the arguments of the first call):

```c
({ __atomic_load (n, p = &obj, &old, (val = v, o'));
   do { new = old; new OP= val; }
   while (!__atomic_compare_exchange (n, p, &old, &new, o, o'));
   old_or_new; })
```

`p` is `&obj` itself when `obj` is a named object, and `val` is `v` itself
when it is a constant. An order known only at run time is computed once,
into a temporary set in the first call's order argument, and passed on.
The result is `old` (the value replaced) when `fetchOld`, otherwise
`new`. -/
partial def casLoop (pos : SrcPos) (op : Ast.AtomicRMWOp) (obj v : AExpr) (fetchOld : Bool)
    (o : OrderArg) : ElabM AExpr := do
  let vt := obj.ty.valueType
  let some lay ← layoutOf? obj.ty.ty | fail pos "expr.incomplete" "atomic access to an object of incomplete type"
  -- The temporaries, in the order lowering uses them (`LowerAtomic.rmwLoop`):
  -- the order known only at run time, computed once (into `ord`, with
  -- `ord == 3 ? 0 : ord == 4 ? 2 : ord` the failures' order), the
  -- object's address, the operand, and the old and new values.
  let orderTmp ← match o with
    | .const _ => pure none
    | .runtime _ => some <$> reserveTemp (intType .int) pos
  let pt : QualType := .ofType (.pointer obj.ty)
  let ptrTmp ← if obj.node matches .var _ then pure none else some <$> reserveTemp pt pos
  let constant := v.node matches .intConst _ | .floatConst _ | .complexConst ..
  let valTmp ← if constant then pure none else some <$> reserveTemp v.ty.unqual pos
  let old ← reserveTemp vt pos
  let new ← reserveTemp vt pos
  let load ← libFn "__atomic_load" pos
  -- Pointer arithmetic by elements, or (a pointer to a variable length
  -- array, whose `sz` is 1 and `v` the byte offset) by bytes.
  let byElements ← match op with
    | .ptrAdd sz _ false =>
      let elem ← match vt.ty with
        | .pointer q =>
          if q.ty.isVLA then pure none else match q.ty with
            | .void | .function _ => pure (some 1)
            | t => do pure ((← layoutOf? t).map (·.size))
        | _ => pure none
      pure (elem == some sz)
    | _ => pure false
  let cas ← libFn "__atomic_compare_exchange" pos
  return atomicOpE (.rmwLoop load cas op obj v fetchOld o.atomic lay.size byElements orderTmp ptrTmp valTmp old new)
    vt pos

/-- `__sync_val_compare_and_swap (p, o, d)` on an object that is not
lock-free: a load, then a compare-exchange loop through the generic
`libatomic` functions, so that the result is the value read from the
object, also when the exchange happens, with that value's own provenance
(#163; `writeBack` does this for a lock-free object). The operands are
each evaluated once, unsequenced with each other (`bindUnseq`), into the
temporaries `p`, `e` and `d` (`__atomic_tmp.N`; a constant operand is not
bound, and a constant `d` is then stored into its temporary), and `v` is
the value read:

```c
(void)(((void)(p = &obj), 0) + ((void)(e = o), 0) + ((void)(d = d0), 0)),
({ __atomic_load (n, (void *)p, &v, 5);
   while (v == e && !__atomic_compare_exchange (n, (void *)p, &v, &d, 5, 5));
   v; })
```

The load reads the value; if it differs from `e`, that is the result,
read atomically, as a failing compare-exchange would read it. Otherwise
the compare-exchange stores `d` if the object still holds `v`'s bytes (so
that `v` is then the value replaced), and if it does not, it stores the
object's value into `v`, and the loop compares again. -/
partial def syncValCasLoop (pos : SrcPos) (obj old new : AExpr) (size : Nat) : ElabM AExpr := do
  let vt := obj.ty.valueType
  let (pre, refs) ← bindUnseq pos #[(objPointer obj, true), (old, true), (new, true)]
  let direct := match refs[2]!.node with
    | .conv .lvalue x _ _ _ => (x.node matches .var (.local _))
    | _ => false
  let dTmp ← if direct then pure none else some <$> reserveTemp vt pos
  let v ← reserveTemp vt pos
  let load ← libFn "__atomic_load" pos
  let cas ← libFn "__atomic_compare_exchange" pos
  let eq ← comparison .eq (tempRead v vt pos) refs[1]! pos
  -- The operands' evaluation is sequenced before the loop, outside it, so
  -- that it is in the enclosing expression's scope (a compound literal
  -- operand lives as long as it would) and unsequenced with its siblings
  -- as the builtin's operands are.
  return withPre (some pre) (atomicOpE (.syncValLoop load cas refs[0]! refs[2]! size dTmp v eq) vt pos)

/-- Member access in an atomic structure or union is undefined (C11
6.5.2.3p5); GCC accepts it with a warning. -/
partial def atomicMember {α} (pos : SrcPos) : ElabM α :=
  fail pos "unsupported.atomic-member" "member access in an atomic structure or union is not supported"

partial def unary (pos : SrcPos) (op : UnaryOp) (x : Syntax.Expr) : ElabM AExpr := do
  match op with
  | .preInc => incDec pos true true x
  | .preDec => incDec pos true false x
  | .addrOf =>
    let e ← elabRaw x
    if isBitField e then fail pos "expr.addr-bitfield" "cannot take the address of a bit-field"
    erasedVMLvalueUse e "unary '&' operand"
    if e.cat != .lvalue then fail pos "expr.not-lvalue" "lvalue required as unary '&' operand"
    -- Not of (a part of) a `register` object, and otherwise recorded, in
    -- an operand evaluated or not (`LocalVar.notRegisterable`).
    noteAddress pos e false
    let a := mkE (.addrOf e) (.ofType (.pointer e.ty)) .rvalue pos
    -- The address of a function declared with a qualified function type
    -- points to that type, as in GCC (`fnDesignatorType`, #384).
    if e.ty.ty.isFunction then return qualFnDecay a (fnDesignatorType (← get) e)
    return a
  | .deref =>
    let e ← elabRValue x
    let .pointer pt := e.ty.ty | fail pos "expr.deref" "invalid type argument of unary '*'"
    return mkE (.deref e false) pt .lvalue pos
  | .plus =>
    let e ← elabRValue x
    if !e.ty.ty.isArithmetic then fail pos "expr.type" "wrong type argument to unary plus"
    -- (The operator as written, around the promoted operand, #508.)
    let r ← promote e
    return mkE (.plus r) r.ty r.cat r.loc
  | .neg | .bitNot =>
    let e ← elabRValue x
    if op == .bitNot && e.ty.ty.isComplex then
      fail pos "unsupported.complex" "'~' on a complex value (conjugation) is not supported"
    if op == .bitNot && !e.ty.ty.isInteger then fail pos "expr.type" "wrong type argument to '~'"
    if !e.ty.ty.isArithmetic then fail pos "expr.type" "wrong type argument to unary minus"
    let e ← promote e
    let k ← arithKind e.ty.ty pos
    return mkE (.unary (if op == .neg then .neg else .bitNot) k e) e.ty.unqual .rvalue pos
  | .lognot =>
    let e ← elabRValue x
    requireScalar e "operand of '!'"
    return mkE (.logNot e) (intType .int) .rvalue pos

partial def cast (pos : SrcPos) (tn : TypeName) (x : Syntax.Expr) : ElabM AExpr := do
  -- In the initialiser of an object with static storage, which is
  -- constant, the bounds are not evaluated (GCC does not evaluate them,
  -- even with side effects), so the type name may be variably modified at
  -- file scope too (`State.vmTypeName`): the cast is to the type with its
  -- variable length arrays incomplete, which is compatible with it
  -- (`staticVMType?`) and has the same pointer value.
  let inStatic := (← get).inStaticInit
  let (t, bs) ← withBounds ((if inStatic then vmTypeName else id) (elabTypeName (hooks ()) tn))
  -- A cast to a `may_alias` type, whose value's type does not record it
  -- (`State.mayAliasRvals`).
  let noteMA (r : AExpr) : ElabM AExpr := do
    if t.quals.mayAlias then modify fun s => { s with mayAliasRvals := s.mayAliasRvals.insert r.loc }
    return r
  -- The cast's conversion, inside a node for its bounds, has the cast's
  -- span (`elabRaw` gives it the outermost node's, which fills the spans
  -- left empty), not the operand's, which `castTo` gives it (#503).
  let inside (r : AExpr) : AExpr := if bs.isEmpty then r else r.withSpan {}
  -- (The bounds, not evaluated, are kept as written, #503.)
  if (← isVMM t.ty) && inStatic then
    match staticVMType? t.ty with
    | some t' => return ← keepBounds bs (inside (← noteMA (← castTo pos (.mk t' t.quals none) (← elabRValue x) true)))
    -- Otherwise (`int (*)[2][n]`), to the type with every bound `[*]`.
    | none => return ← keepBounds bs (inside (← noteMA (← castTo pos (.mk (eraseBoundsT t.ty) t.quals none) (← elabRValue x) true)))
  -- The bounds of a variably modified type name are evaluated with the
  -- cast (6.7.6.2p5), before its operand (the order is unspecified).
  let pre ← if (← isVMM t.ty) then boundStmts bs pos else pure #[]
  return afterBounds pre ((if pre.isEmpty then id else inside) (← noteMA (← castTo pos t (← elabRValue x) true))) pos

/-- Convert an rvalue as a cast to `t` does (C11 6.5.4). With `explicit`
(a cast expression), the conversion is one node, marked `fromCast`, and a
cast that needs no conversion (to the operand's own type, as a pointer or
a structure) is kept as an identity `conv cast` (`docs/AST.md`,
*Conversions*); otherwise such a cast is the operand itself. -/
partial def castTo (pos : SrcPos) (t : QualType) (e : AExpr) (explicit : Bool := false) :
    ElabM AExpr := do
  let r ← castConv pos t e explicit
  if !explicit then return r
  match r with
  | .mk (.conv k x _ fa rp) ty cat loc sp => return .mk (.conv k x true fa rp) ty cat loc sp
  | _ => fail pos "internal.cast" "a cast expression without its conversion"

/-- `castTo`, without the cast flag. -/
partial def castConv (pos : SrcPos) (t : QualType) (e : AExpr) (explicit : Bool) :
    ElabM AExpr := do
  let et := e.ty.ty
  -- A cast to an atomic type gives the non-atomic value (6.5.4p5).
  let res := if t.ty.isAtomic then t.unqualNonAtomic else t.unqual.withWritten t.written
  let tt := res.ty
  if tt.isVoid then return conv .toVoid e res
  if isIncompleteEnum (← get) tt then
    fail pos "conv.incomplete" s!"conversion to incomplete type '{← showType res}'"
  let same : AExpr := if explicit then conv .cast e res else e
  if !tt.isScalar then
    -- A cast to a structure or union type: of one to its own type (GCC
    -- accepts it), or to a union type of a member's (GCC's extension,
    -- not supported). With the profile rejecting the class, only its
    -- error is reported.
    let rejected ← if explicit && tt matches .composite _ then rejects .nonscalarCast else pure false
    if rejected then profileError pos .nonscalarCast
    if tt.same et then return same
    if rejected then throw ()
    fail pos "expr.cast" s!"conversion to non-scalar type '{← showType t}' requested"
  if !et.isScalar then
    fail pos "expr.cast" s!"cannot convert '{← showType e.ty}' to a scalar type"
  requireLongDouble pos tt
  requireLongDouble pos et
  match tt, et with
  | .nullptr, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e res
    fail pos "expr.cast" "only a null pointer constant converts to nullptr_t"
  | _, .nullptr =>
    if tt.isPointer then return conv .nullToPointer e res
    if tt == .int .bool then return conv .toBool e res
    fail pos "expr.cast" "nullptr_t converts only to pointer types, bool and void"
  | .pointer _, .pointer _ =>
    if tt.same et then return same
    -- A null pointer constant converts to every pointer type, function
    -- pointers included (6.3.2.3p3, #327).
    if ← isNullPointerConstant e then return conv .nullToPointer e res
    return conv .pointerToPointer e res
  | .pointer _, .float _ | .float _, .pointer _ | .pointer _, .complex _ | .complex _, .pointer _ =>
    fail pos "expr.cast" "cannot convert between pointer and floating types"
  | .pointer _, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e res
    return conv .intToPointer e res
  | .int .bool, .pointer _ => return conv .toBool e res
  | _, .pointer _ => return conv .pointerToInt e res
  | .int .bool, _ => return conv .toBool e res
  | _, _ => return conv .cast e res

partial def binary (pos : SrcPos) (op : BinaryOp) (a b : Syntax.Expr) : ElabM AExpr := do
  match op with
  | .logAnd | .logOr =>
    let a ← elabRValue a
    let b ← elabRValue b
    requireScalar a "operand of a logical operator"
    requireScalar b "operand of a logical operator"
    let node := if op == .logAnd then ExprNode.logAnd a b else .logOr a b
    return mkE node (intType .int) .rvalue pos
  | _ =>
    let a ← elabRValue a
    let b ← elabRValue b
    if let some c := cmpBinop op then return ← comparison c a b pos
    let some o := arithBinop op | unreachable!
    let e ← arithmetic o a b pos
    match e.node with
    | .arith op' _ x y _ =>
      if e.ty.ty.isComplex && (op' == .mul || op' == .div) && y.ty.ty.isComplex &&
          (x.ty.ty.isComplex || op' == .div) then
        return foldComplexIn (← get) e
      return e
    | _ => return e

partial def conditional (pos : SrcPos) (c a b : Syntax.Expr) : ElabM AExpr := do
  let c ← elabRValue c
  requireScalar c "the condition"
  let a ← elabRValue a
  let b ← elabRValue b
  let at_ := a.ty.ty
  let bt := b.ty.ty
  let s ← get
  let mk (a b : AExpr) (t : QualType) : AExpr := mkE (.cond c a b) t .rvalue pos
  if at_.isArithmetic && bt.isArithmetic then
    let (a, b, t) ← usualArith a b pos
    return mk a b (.ofType t)
  match at_, bt with
  | .void, .void => return mk a b (.ofType .void)
  | .nullptr, .nullptr => return mk a b (.ofType .nullptr)
  | .void, _ | _, .void =>
    -- GCC accepts one `void` operand, as a GNU extension; the result is
    -- `void` (ISO C11 6.5.15p3 requires both),
    -- whatever the type of the other operand.
    if !(← isGnu) then
      fail pos "expr.cond" "only one operand of the conditional expression has type void"
    let v : QualType := .ofType .void
    let toV (e : AExpr) : AExpr := if e.ty.ty.isVoid then e else conv .toVoid e v
    return mk (toV a) (toV b) v
  | .composite x, .composite y =>
    if x == y then return mk a b a.ty.unqual
    fail pos "expr.cond" "type mismatch in conditional expression"
  | .pointer p, .pointer q =>
    if compatibleType s p.ty q.ty then
      -- An atomic structure or union so qualified is the variant GCC keeps
      -- for the qualifiers, without a typedef name (`atomicVariant`; an
      -- existing one is reused): `1 ? pe : pv`, with `pv` a `volatile
      -- _Atomic struct S *` formed after `S` was completed and `pe` an
      -- `_Atomic struct S *` formed before, points to the 8-aligned
      -- `volatile` one.
      -- Two pointers to qualified function types point to the type with
      -- the qualifiers both have, as in GCC (to which they are attributes
      -- of the function, #384): `c ? pc : pu`, with `pc` a `const FT *`
      -- and `pu` an `FT *`, is an `FT *`.
      let qs := if p.ty.isFunction then
          { const := p.quals.const && q.quals.const, volatile := p.quals.volatile && q.quals.volatile }
        else p.quals.union q.quals
      let pt := qualify (compositeQual s (p.withQuals {}) (q.withQuals {})) qs
      let pt ← if pt.ty matches .atomic (.composite _) .. then
          atomicVariant (pt.withWritten none) true pos
        else pure pt
      let t := QualType.ofType (.pointer pt)
      -- A null pointer constant (`c ? cvp : (void *)0`, `const void *`
      -- and `void *`) converts by `nullToPointer` (6.3.2.3p3).
      let arm (x : AExpr) : ElabM AExpr := do
        if ← isNullPointerConstant x then return nullTo x t
        return convTo .pointerToPointer x t.ty
      return mk (← arm a) (← arm b) t
    if ← isNullPointerConstant b then return mk a (nullTo b a.ty.unqual) a.ty.unqual
    if ← isNullPointerConstant a then return mk (nullTo a b.ty.unqual) b b.ty.unqual
    -- C11 6.5.15p3, 6: `void *` and a pointer to an object; `void *` and a
    -- function pointer is a GNU extension.
    if voidAndObject p q || (voidAndFunction p q && (← gnuOk pos)) then
      let t := QualType.ofType (.pointer (qualify (.ofType .void) (p.quals.union q.quals)))
      return mk (convTo .pointerToPointer a t.ty) (convTo .pointerToPointer b t.ty) t
    -- GCC 14's default error -Wincompatible-pointer-types, which
    -- -fpermissive makes a warning (#473), except between `void *` and a
    -- function pointer (ISO C; GCC's -Wpedantic), an error in every mode.
    if voidAndFunction p q then
      error pos "conv.incompatible-pointer" "pointer type mismatch in conditional expression"
    else
      discard <| permerror .incompatiblePointerTypes pos "conv.incompatible-pointer"
        "pointer type mismatch in conditional expression"
    -- Accepted, it has type `void *`, without the operands' qualifiers, as
    -- in GCC 14 (`_Generic(1 ? (const int *)0 : (volatile long *)0, void
    -- *: 1)` is 1; black-box tests).
    let t := QualType.ofType (.pointer (.ofType .void))
    return mk (convTo .pointerToPointer a t.ty) (convTo .pointerToPointer b t.ty) t
  | .pointer _, ob =>
    if ← isNullPointerConstant b then return mk a (conv .nullToPointer b a.ty.unqual) a.ty.unqual
    -- Only with an integer: another operand is a type mismatch whatever
    -- the options (GCC 14).
    if !ob.isInteger then fail pos "expr.cond" "type mismatch in conditional expression"
    discard <| permerror .intConversion pos "conv.int-to-pointer" "pointer/integer type mismatch in conditional expression"
    return mk a (conv .intToPointer b a.ty.unqual) a.ty.unqual
  | oa, .pointer _ =>
    if ← isNullPointerConstant a then return mk (conv .nullToPointer a b.ty.unqual) b b.ty.unqual
    if !oa.isInteger then fail pos "expr.cond" "type mismatch in conditional expression"
    discard <| permerror .intConversion pos "conv.int-to-pointer" "pointer/integer type mismatch in conditional expression"
    return mk (conv .intToPointer a b.ty.unqual) b b.ty.unqual
  | _, _ => fail pos "expr.cond" "type mismatch in conditional expression"

partial def assignment (pos : SrcPos) (op : AssignOp) (a b : Syntax.Expr) : ElabM AExpr := do
  let lhs ← elabRaw a
  checkModifiable lhs "left operand of assignment"
  let rhs ← elabRValue b
  let atomic := lhs.ty.ty.isAtomic
  match op with
  | none =>
    let r ← convertAssign rhs lhs.ty "assignment" (charSign := true)
    if atomic then return ← atomicAssign lhs r pos
    return mkE (.assign lhs r) lhs.ty.unqual .rvalue pos
  | some bop =>
    if !atomic then return ← compoundAssignment pos bop lhs rhs false
    -- As written (`TypedSource.ExprNode.atomicCompound`).
    let v ← compoundAssignment pos bop lhs rhs true
    return mkE (.atomicCompound (Syntax.Print.binaryOp bop ++ "=") lhs (some rhs) (atomicChoice v)) v.ty v.cat v.loc

/-- The compound assignment `lhs op= rhs` (`rhs` an rvalue), on an atomic
object when `atomic`. -/
partial def compoundAssignment (pos : SrcPos) (bop : Syntax.BinaryOp) (lhs rhs : AExpr) (atomic : Bool) :
    ElabM AExpr := do
    let some o := arithBinop bop | fail pos "expr.assign" "invalid compound assignment"
    let lt := lhs.ty.ty.nonAtomic
    -- On an atomic object, an atomic read-modify-write (6.5.16.2p3) of the
    -- same operation.
    let mkCompound (op : ArithOp) (k : ArithKind) (r : AExpr) (ct : QualType) (toC fromC : ConvKind) :
        ElabM AExpr :=
      if atomic then atomicRMWOn pos lhs (.arith op k ct toC fromC) r false
      else return mkE (.compoundAssign op k lhs r ct toC fromC false) lhs.ty.unqual .rvalue pos
    if (o == .add || o == .sub) && lt.isPointer then
      if !rhs.ty.ty.isInteger then fail pos "expr.type" "invalid operands to compound assignment"
      if let .pointer q := lt then
        if q.ty.isVLA then
          if atomic then return ← vmAtomicPtrAdd pos lhs rhs (o == .sub) false
          return mkE (.vmPtrCompoundAssign lhs (← promote rhs) (← vmPtrElemSize pos lhs) (o == .sub))
            lhs.ty.unqual .rvalue pos
      let sz ← pointeeSize lt pos
      if atomic then return ← atomicRMWOn pos lhs (.ptrAdd sz (o == .sub)) (← promote rhs) false
      return mkE (.ptrCompoundAssign lhs (← promote rhs) sz (o == .sub)) lhs.ty.unqual .rvalue pos
    -- An integer plus a pointer (#91): with `-fpermissive` a warning, as
    -- in GCC 14 and later (GCC 13 and earlier warn by default); `x -= p` is
    -- an error, as in GCC.
    -- It is one read-modify-write, `intPtrAddAssign` (or `atomicRMW` with
    -- `intPtrAdd`): the pointer plus the integer, converted back.
    if o == .add && lt.isInteger && rhs.ty.ty.isPointer then
      -- GCC's -Wint-conversion, but for a `_Bool` (which GCC accepts) or an
      -- enumerated object (which it rejects in every mode).
      if (match lt with | .int k => k != .bool | _ => false : Bool) then
        discard <| permerror .intConversion pos "conv.pointer-to-int"
          "compound assignment makes an integer from a pointer without a cast"
      else
        permissiveError pos "conv.pointer-to-int" "compound assignment makes an integer from a pointer without a cast"
      if let .pointer q := rhs.ty.ty then
        if q.ty.isVLA then
          fail pos "unsupported.int-plus-vla-pointer"
            "adding a pointer to a variable length array to an integer object is not supported"
      let sz ← pointeeSize rhs.ty.ty pos
      let fromC : ConvKind := if lt == .int .bool then .toBool else .pointerToInt
      if atomic then return ← atomicRMWOn pos lhs (.intPtrAdd sz fromC) rhs false
      return mkE (.intPtrAddAssign lhs rhs sz fromC) lhs.ty.unqual .rvalue pos
    if !lt.isArithmetic || !rhs.ty.ty.isArithmetic then
      fail pos "expr.type" "invalid operands to compound assignment"
    let needInt := o == .rem || o == .bitAnd || o == .bitOr || o == .bitXor || o == .shl || o == .shr
    if needInt && (!lt.isInteger || !rhs.ty.ty.isInteger) then
      fail pos "expr.type" "operands must have integer type"
    requireLongDouble pos lt
    requireLongDouble pos rhs.ty.ty
    -- A bit-field takes part with its promoted type.
    let lt := match bitFieldPromotion (← get) lhs with
      | some k => CType.int k
      | none => lt
    if o == .shl || o == .shr then
      let ct := (← promote (mkE (.intConst 0) (.ofType lt) .rvalue pos)).ty.ty
      let k ← arithKind ct pos
      return ← mkCompound o k (← promote rhs) (.ofType ct) .intPromotion .assign
    -- The computation type comes from both promoted operands: a bit-field
    -- on the right takes part with its promoted type too.
    let r ← promote rhs
    let ct ← commonType lt r.ty.ty pos
    let k ← arithKind ct pos
    if ct.isComplex then
      -- Each side takes part in its own domain (`docs/AST.md`, *Complex
      -- arithmetic*); the result, complex, converts back to the left's type.
      let lc := if lt.isComplex then ct else ct.realPart
      let r := convTo .usualArith r (if r.ty.ty.isComplex then ct else ct.realPart)
      let fromC : ConvKind := if lt == .int .bool then .toBool else .assign
      return ← mkCompound o k r (.ofType lc) .usualArith fromC
    let r := convTo .usualArith r ct
    mkCompound o k r (.ofType ct) .usualArith .assign

/-- `offsetof(type, designators)`. Each subscript must stay within its array
(C11 7.19p3: `&(t.designators)`, with `static type t;`, is an address
constant, so it points into `t` or one past an array of it, 6.5.6p8): from
0 to the number of elements, which only the last designator may reach (one
past the end; a further designator would apply `*`, or `.`, to it). The
subscripts of a flexible array member, and of a zero-length array that
ends the type (GNU's flexible array of old: the last member of each
structure on the way, or any alternative of a union), have no upper bound:
`offsetof(struct F, fl[n])` is the byte offset just after `n` elements
(which, with tail padding, can be less than `sizeof(struct F)`, so it is
not the size of the object). The offset must fit in `size_t`, after every
designator. GCC accepts every subscript
(GCC 14 as a black box); one out of bounds is `expr.offsetof-bounds`. -/
partial def offsetof (pos : SrcPos) (tn : TypeName) (path : Array Designator) : ElabM AExpr := do
  let (t, _) ← withBounds (elabTypeName (hooks ()) tn)
  let mut cur := t
  let mut off : Nat := 0
  let mut ds : Array TypedSource.OffsetofDesignator := #[]
  let mut xs : Array AExpr := #[]
  -- Whether `cur` ends the object: the type itself, or the last member of
  -- a structure or any alternative of a union, through members that end
  -- the object too.
  let mut last := true
  for h : k in [0:path.size] do
    match path[k] with
    | .field l name =>
      let .composite id := cur.ty
        | fail l.pos "expr.offsetof" "offsetof member designator into a non-structure type"
      if !(← getComposite id).complete then fail l.pos "expr.incomplete" "offsetof in an incomplete type"
      let some p ← findMember id name | fail l.pos "expr.member" s!"no member named '{name}'"
      if let some (cid, _) := p.getLast? then checkDeprecatedMember cid name l.pos
      for (cid, i) in p do
        let c ← getComposite cid
        let m := c.members[i]!
        if m.bitField.isSome then fail l.pos "expr.offsetof-bitfield" "offsetof of a bit-field"
        off := off + m.offset
        cur := m.type
        last := last && (c.isUnion || i + 1 == c.members.size)
      if !fitsIn (← target) (← target).sizeT off then
        fail l.pos "expr.offsetof-bounds" s!"offsetof member '{name}' gives an offset that does not fit in size_t"
      ds := ds.push (.member name p.toArray (spanOf l))
    | .index l e =>
      let .array el len := cur.ty | fail l.pos "expr.offsetof" "offsetof index into a non-array type"
      let x ← (hooks ()).rvalue e
      let v ← constValue x "the offsetof index"
      xs := xs.push x
      ds := ds.push (.index v (spanOf l))
      let bound : Option Nat := match len with
        | .fixed 0 => if last then none else some 0
        | .fixed n => some n
        | _ => none
      if v < 0 then
        fail l.pos "expr.offsetof-bounds" s!"offsetof subscript {v} is negative"
      if let some n := bound then
        if v > n || (v == n && k + 1 < path.size) then
          let elems := if n == 1 then "1 element" else s!"{n} elements"
          let what := if v == n then s!"one past the end of an array of {elems}, followed by a further designator"
            else s!"out of bounds for an array of {elems}"
          fail l.pos "expr.offsetof-bounds" s!"offsetof subscript {v} is {what}"
      let some lay ← layoutOf? el.ty | fail l.pos "expr.incomplete" "incomplete element type"
      let o := off + v.toNat * lay.size
      if !fitsIn (← target) (← target).sizeT o then
        fail l.pos "expr.offsetof-bounds" s!"offsetof subscript {v} gives an offset that does not fit in size_t"
      off := o
      cur := el
      last := false
    | .range l _ _ => fail l.pos "expr.offsetof" "range designator in offsetof"
  let v := intConstE off (← target).sizeT pos
  return mkE (.offsetof t ds xs v) v.ty v.cat v.loc

-- Builtins

/-- A `va_list` operand: a pointer to the `va_list` structure. The source
operand must have the target's `va_list` type, and is elaborated once.

- x86-64, where `va_list` is an array: the operand decays (a parameter has
  the adjusted pointer type), so it must be a pointer to the structure.
- AArch64, where `va_list` is a structure: the operand is the structure,
  not a pointer to it (`va_arg(*p, int)` for `va_list *p`, as GCC
  requires), and the operand node is its address (`addrOf`). An rvalue
  (`va_copy(d, get())`) is first stored in a fresh automatic object, a
  `compoundLit`, whose address is taken; `modifies` operands (`va_start`,
  `va_end` and the destination of `va_copy`) must be lvalues, as in GCC. -/
partial def vaListPtr (ap : Syntax.Expr) (modifies : Bool) : ElabM AExpr := do
  let notVaList (loc : SrcPos) : ElabM AExpr := fail loc "expr.va-list" "argument is not a va_list"
  match (← get).vaList.ty with
  | .array e _ =>
    let v ← elabRValue ap
    match v.ty.ty with
    | .pointer p => if p.ty.same e.ty then return v else notVaList v.loc
    | _ => notVaList v.loc
  | vaTy =>
    let raw ← elabRaw ap
    if !raw.ty.ty.same vaTy then return ← notVaList raw.loc
    let ptrTo (x : AExpr) := mkE (.addrOf x) (.ofType (.pointer x.ty)) .rvalue x.loc
    if raw.cat == .lvalue then return ptrTo raw
    if modifies then
      fail raw.loc "expr.va-list-rvalue" "this va_list operand must be an lvalue, not a value"
    if (← getFn).isNone then
      fail raw.loc "unsupported.va-list-rvalue" "a va_list value outside a function is not supported"
    -- The temporary, which lowering makes (`TypedSource.ExprNode.vaListCopy`).
    let name ← freshTemp .vaList
    let ty := raw.ty.unqual
    let align := ((← layoutOf? ty.ty).map (·.align)).getD 1
    let d ← addLocal { name, type := ty, align, loc := raw.loc }
    return ptrTo (mkE (.vaListCopy raw d) ty .lvalue raw.loc)

/-- A call of the embedder builtin `d` (`Env.builtins`): each argument is
converted to its parameter's type (`typed`, as by assignment), must be a
scalar (`scalar`), or takes part in the common type of the `common` ones.
That is their usual arithmetic conversions when they are all arithmetic;
otherwise they must be pointers or null pointer constants, at least one a
pointer, whose composite type it is, as for the second and third operands
of `?:` (6.5.15p6: compatible pointees give their composite type, `void`
and an object type `void`; the qualifiers are those of both). -/
partial def embedderCall (pos : SrcPos) (d : Ast.BuiltinDecl) (args : Array Syntax.Expr) :
    ElabM AExpr := do
  let n := d.name
  if args.size != d.params.size && !(d.variadic && args.size > d.params.size) then
    fail pos "expr.builtin-args"
      s!"{n} takes {if d.variadic then "at least " else ""}{d.params.size} argument{if d.params.size == 1 then "" else "s"}"
  let mut xs : Array AExpr := #[]
  for h : i in [0:args.size] do
    let x ← elabRValue args[i]
    -- A further argument of a variadic builtin, as to `...` (6.5.2.2p7).
    if i ≥ d.params.size then
      if x.ty.ty.isVoid then
        fail x.loc "expr.void-argument" s!"argument {i + 1} of {n}: invalid use of a void expression"
      xs := xs.push (← defaultArgPromote x)
      continue
    match d.params[i]! with
    | .typed t =>
      if t matches .void then
        fail x.loc "expr.builtin-args" s!"parameter {i + 1} of {n} has type void"
      xs := xs.push (← convertAssign x t.toQualType s!"argument {i + 1} of {n}")
    | .scalar => requireScalar x s!"argument {i + 1} of {n}"; xs := xs.push x
    | .common => xs := xs.push x
  let commonIdx := (List.range d.params.size).filter (d.params[·]! matches .common)
  let common := commonIdx.map (xs[·]!)
  -- The common type, and the arguments converted to it.
  let mut cty : Option QualType := none
  if !common.isEmpty then
    let s ← get
    if common.all (·.ty.ty.isArithmetic) then
      let mut t := (← promote common.head!).ty.ty
      for x in common.tail do t ← commonType t (← promote x).ty.ty pos
      for i in commonIdx do xs := xs.set! i (convTo .usualArith (← promote xs[i]!) t)
      cty := some (.ofType t)
    else
      -- As for `?:` (6.5.15p6): a null pointer constant takes the other
      -- operands' type, so only the other pointers form the composite type
      -- (all of them, when every one is a null pointer constant).
      let mut nulls : Array Bool := #[]
      for x in common do
        let isNull ← isNullPointerConstant x
        if !isNull && !x.ty.ty.isPointer then
          fail x.loc "expr.builtin-args" s!"the arguments of {n} with the common type are neither all arithmetic nor pointers or null pointer constants"
        nulls := nulls.push isNull
      let ptrs := (common.zip nulls.toList).filterMap fun (x, isNull) =>
        match x.ty.ty with
        | .pointer q => if isNull then none else some q
        | _ => none
      let ptrs := if ptrs.isEmpty then common.filterMap (fun x => match x.ty.ty with
        | .pointer q => some q
        | _ => none) else ptrs
      let mut pt : Option QualType := none
      for q in ptrs do
        pt := match pt with
          | none => some q
          | some p =>
            if compatibleType s p.ty q.ty then
              some (qualify (compositeQual s (p.withQuals {}) (q.withQuals {})) (p.quals.union q.quals))
            else if voidAndObject p q then some (qualify (.ofType .void) (p.quals.union q.quals))
            else none
        if pt.isNone then
          fail pos "expr.builtin-args" s!"the pointer arguments of {n} have no composite type"
      let some p := pt | fail pos "expr.builtin-args" s!"the arguments of {n} with the common type include no pointer"
      let t : QualType := .ofType (.pointer p)
      for i in commonIdx do
        let x := xs[i]!
        let isNull ← isNullPointerConstant x
        xs := xs.set! i (if x.ty.ty.same t.ty then x
          else if isNull then conv .nullToPointer x t
          else convTo .pointerToPointer x t.ty)
      cty := some t
  let res ← match d.result, cty with
    | .typed t, _ => pure t.toQualType
    | .common, some t => pure t
    | .common, none => fail pos "expr.builtin-args" s!"{n} has a common result type but no common parameter"
  -- As for a call: no value of these types (PLAN.md, *Accepted language*),
  -- except `long double` on the 64-bit `long double` target.
  requireLongDouble pos res.ty.nonAtomic
  for x in xs do requireLongDouble pos x.ty.ty.nonAtomic
  return mkE (.builtin .embedder xs n false) res .rvalue pos

/-- A call `alloca(args)` that GCC compiles as `__builtin_alloca` (#365):
in the GNU dialects, when `alloca` names a function with external linkage
of a type `allocaDecl` says GCC takes as the builtin's (the program's or
glibc's `void *alloca(size_t)`). The argument is converted to the
parameter's type, then to `size_t`, and the result to the declared return
type. Without a prototype, a call with other than one integer argument is
not supported: GCC compiles it as a call of an external `alloca`, which
glibc does not define. Without a declaration the call is an implicit
declaration (of `alloca` written alone, `bare`, `call`), an error, as in GCC 14; with `-fpermissive` the implicit
declaration has the builtin's type `void *(size_t)`, as in GCC, and every
call is the builtin. In the ISO dialects, and when the name is another
declaration's or a function of another type (an ordinary function, as in
GCC), the call is an ordinary call (`none`). -/
partial def allocaCall (pos : SrcPos) (l : Syntax.Loc) (args : Array Syntax.Expr) (bare : Bool) :
    ElabM (Option AExpr) := do
  if !(← isGnu) then return none
  let t ← target
  let size := intType t.sizeT
  let voidPtr : QualType := .ofType (.pointer (.ofType .void))
  let idx ← match ← lookupOrdinary "alloca" with
    | some (.function idx) => pure idx
    | none =>
      -- (Only for the callee `alloca` as written, `call`; an object
      -- `alloca` declared in a block that has ended is called through, as
      -- `call` does.)
      if (← permerrorIsError .implicitFunctionDeclaration l.pos) || !bare then return none
      if (← get).linked["alloca"]? matches some (.global _) then return none
      let _ ← implicitCallee l.pos l.first "alloca" (.mk voidPtr [size] false true)
      -- (The function it declares, which it binds in this block.)
      let some (.function idx) ← lookupOrdinary "alloca" | return none
      pure idx
    | _ => return none
  let some (k, ft) ← allocaFunction? idx | return none
  let .mk ret ps _ _ := ft
  let sz ← match k, ps with
    | .builtin, [p] =>
      if args.size != 1 then
        fail pos "expr.call-args" s!"wrong number of arguments: expected 1, got {args.size}"
      let a ← convertArgument (← elabRValue args[0]!) p "argument 1"
      if p.ty == size.ty then pure a else castTo a.loc size a
    | _, _ =>
      let unsupportedCall {α} : ElabM α := do
        fail pos "unsupported.builtin"
          s!"a call of 'alloca' declared with type '{← showType (.ofType (.function ft))}' that is not one integer argument (GCC compiles it as a call of an external 'alloca', which glibc does not define)"
      if args.size != 1 then unsupportedCall
      let a ← elabRValue args[0]!
      if !a.ty.ty.isInteger then unsupportedCall
      convertAssign a size "argument 1 of alloca"
  profileCheck pos .alloca "alloca"
  let e := mkE (.builtin (.alloca none none) #[sz] "alloca" false) voidPtr .rvalue pos
  let ret := ret.unqualNonAtomic
  if ret.ty == voidPtr.ty then return some e
  return some (← castTo pos ret e)

/-- The constant argument `i` (from 0) of the alloca builtin `n`, as GCC
takes it: converted to the parameter's type `size_t`, then folded, an
integer constant expression or an arithmetic one (`evalArith`: `64.0`,
`32.0 + 32.0` and `2.0 * 4` are accepted, as in GCC). A floating hint `max`
outside `size_t`'s range is not supported: GCC accepts it, with a value of
its own. -/
partial def allocaConstArg (n : String) (i : Nat) (arg : Syntax.Expr) : ElabM Nat := do
  let t ← target
  let k ← elabRValue arg
  let what := if i == 1 then "second" else "third"
  let bad {α} : ElabM α :=
    fail k.loc "expr.builtin-args" s!"{what} argument to '{n}' must be a constant integer"
  if !k.ty.ty.isArithmetic then bad
  let c ← castTo k.loc (intType t.sizeT) k (explicit := true)
  let s ← get
  let v? := match (evalIntConstExpr s c.toAstConst).run false with
    | .ok (v, _) => some v
    | .error _ => match (evalArithV s c).run false with
      | .ok (.int v, _) => some v
      | _ => none
  if let some v := v? then
    -- (The argument as written, folded into the builtin, #508.)
    keepFoldedArg k
    return (v % 2 ^ t.intWidth t.sizeT).toNat
  if i == 2 then
    if (match (evalArithV s k).run false with
        | .ok (.flt _, _) | .ok (.cpx .., _) => true
        | _ => false) then
      fail k.loc "unsupported.builtin"
        s!"a floating third argument to '{n}' whose value is outside the range of 'size_t' (GCC accepts it, with a value of its own)"
  bad

/-- The builtins of PLAN.md, *Accepted language*, other than those with
their own syntax. Returns `none` for a name that is not a builtin. -/
partial def builtinCall (pos : SrcPos) (n : String) (args : Array Syntax.Expr) :
    ElabM (Option AExpr) := do
  -- Every builtin's name starts with `__`: the call of an ordinary function
  -- (every call by name comes here) is answered at once, without the
  -- lookups below, some of which build strings.
  if !n.startsWith "__" then return none
  let t ← target
  let nargs (k : Nat) : ElabM Unit := do
    if args.size != k then fail pos "expr.builtin-args" s!"{n} takes {k} argument{if k == 1 then "" else "s"}"
  let voidT : QualType := .ofType .void
  let mk (b : Ast.Builtin) (xs : Array AExpr) (ty : QualType) : AExpr := mkE (.builtin b xs n false) ty .rvalue pos
  let argAs (i : Nat) (ty : QualType) (charSign := false) : ElabM AExpr := do
    convertAssign (← elabRValue args[i]!) ty s!"argument {i + 1} of {n}" charSign
  let bitOp (b : Nat → Ast.Builtin) (k : IntKind) (res : Option QualType) : ElabM (Option AExpr) := do
    nargs 1
    let a ← argAs 0 (intType k)
    return some (mk (b (t.intWidth k)) #[a] (res.getD (intType k)))
  match n with
  | "__builtin_va_start" =>
    nargs 2
    let some c ← getFn | fail pos "expr.va-start" "va_start used outside a function"
    if !c.variadic then fail pos "expr.va-start" "va_start used in a function with fixed arguments"
    let ap ← vaListPtr args[0]! true
    -- C23's `va_start` ignores any argument after the first (glibc passes
    -- 0); before C23 it names the last parameter. GCC 14 accepts a null
    -- pointer constant there silently in every dialect, also converted
    -- (`0`, which a function without named parameters, a GNU extension
    -- before C23, can only pass: `int f(...)`, #389).
    if !(← isC23) then
      let last ← elabRaw args[1]!
      -- (Checked, not passed: kept as written, #508; the objects it makes
      -- are the function's all the same, `dropped`, #501.)
      keepFoldedArg last
      dropped last
      if ← isZeroScalarConstant last then return some (mk .vaStart #[ap] voidT)
      match last.node, c.lastParam with
      | .var (.local x), some p => if x != p then warn last.loc "expr.va-start-last" "second argument to va_start is not the last named parameter"
      | _, _ => warn last.loc "expr.va-start-last" "second argument to va_start is not the last named parameter"
    -- In C23 GCC types the arguments after the first, and discards them
    -- with their declarations (as `typedOnly` does): they are kept as
    -- written (#514). Discarded, they use no external symbol and take no
    -- address (`typedOnly` keeps those of code checked but not evaluated
    -- that is part of the program).
    else
      let s0 ← get
      let x ← typedOnly (elabRaw args[1]!)
      modify fun s => { s with extUses := s0.extUses, addrTaken := s0.addrTaken }
      keepFoldedArg x
    return some (mk .vaStart #[ap] voidT)
  | "__builtin_va_end" => nargs 1; return some (mk .vaEnd #[← vaListPtr args[0]! true] voidT)
  | "__builtin_va_copy" =>
    nargs 2; return some (mk .vaCopy #[← vaListPtr args[0]! true, ← vaListPtr args[1]! false] voidT)
  | "__builtin_huge_val" | "__builtin_inf" | "__builtin_huge_valf" | "__builtin_inff"
  | "__builtin_huge_vall" | "__builtin_infl" =>
    -- glibc's `HUGE_VAL`, `HUGE_VALF`, `HUGE_VALL` and `INFINITY`: constants.
    nargs 0
    let fk : FloatKind :=
      if n == "__builtin_huge_valf" || n == "__builtin_inff" then .float
      else if n == "__builtin_huge_vall" || n == "__builtin_infl" then .longDouble else .double
    requireLongDouble pos (.float fk)
    if !floatSupported t fk then fail pos "unsupported.float-format" "unsupported floating format"
    return some (builtinCallE n #[] #[] (.floatConst (FloatBits.inf (t.floatFormat fk) false)) (.ofType (.float fk)) .rvalue pos)
  | "__builtin_nan" | "__builtin_nanf" | "__builtin_nanl" =>
    -- glibc's `NAN` is `__builtin_nanf ("")`: the default quiet NaN.
    nargs 1
    let fk : FloatKind := if n.endsWith "f" then .float else if n.endsWith "l" then .longDouble else .double
    requireLongDouble pos (.float fk)
    if !floatSupported t fk then fail pos "unsupported.float-format" "unsupported floating format"
    match args[0]!.unparen with
    | .string sl lit =>
      let (units, _) ← stringUnits (← litDiagPos sl) lit
      if units.size != 1 then
        fail pos "unsupported.builtin" s!"{n} with a non-empty payload string is not supported"
      -- The payload string is kept, typed but not evaluated; `stringUnits`
      -- reported its diagnostics already, and they are not repeated.
      let s0 ← get
      let payload ← typedOnly (elabRaw args[0]!)
      modify fun s1 => (s1.withDiagnosticsOf s0).withDigestsOf s1
      return some (builtinCallE n #[] #[payload] (.floatConst (FloatBits.qNaN (t.floatFormat fk) false)) (.ofType (.float fk)) .rvalue pos)
    | _ => fail pos "expr.builtin-args" s!"the argument of {n} must be a string literal"
  | "__builtin_unreachable" => nargs 0; return some (mk .unreachable #[] voidT)
  | "__builtin_trap" => nargs 0; return some (mk .trap #[] voidT)
  | "__builtin_bswap16" => bitOp .bswap .ushort none
  | "__builtin_bswap32" => bitOp .bswap .uint none
  | "__builtin_bswap64" => bitOp .bswap .ulong none
  | "__builtin_clz" => bitOp .clz .uint (some (intType .int))
  | "__builtin_clzl" => bitOp .clz .ulong (some (intType .int))
  | "__builtin_clzll" => bitOp .clz .ullong (some (intType .int))
  | "__builtin_ctz" => bitOp .ctz .uint (some (intType .int))
  | "__builtin_ctzl" => bitOp .ctz .ulong (some (intType .int))
  | "__builtin_ctzll" => bitOp .ctz .ullong (some (intType .int))
  | "__builtin_popcount" => bitOp .popcount .uint (some (intType .int))
  | "__builtin_popcountl" => bitOp .popcount .ulong (some (intType .int))
  | "__builtin_popcountll" => bitOp .popcount .ullong (some (intType .int))
  | "__builtin_complex" =>
    -- `CMPLX`: two rvalues of one real floating type, not converted.
    nargs 2
    let a ← elabRValue args[0]!
    let b ← elabRValue args[1]!
    let .float k := a.ty.ty
      | fail pos "expr.type" "__builtin_complex operand not of real binary floating-point type"
    if !b.ty.ty.same (.float k) then
      fail pos "expr.type" "__builtin_complex operands of different types"
    requireLongDouble pos (.float k)
    requireLongDouble pos (.complex k)
    profileCheck pos .complex "__builtin_complex"
    let e := mk .complex #[a, b] (.ofType (.complex k))
    return some (foldComplexIn (← get) e)
  | "__builtin_elementwise_minimum" | "__builtin_elementwise_maximum"
  | "__builtin_elementwise_minimumnum" | "__builtin_elementwise_maximumnum" =>
    -- Clang's, on scalars, with the option (`Options.elementwiseBuiltins`):
    -- two rvalues of one type, `float` or `double`, not converted. Without
    -- the option they are unknown builtins, unless the program declares the
    -- name.
    let some op := Ast.MinMaxOp.ofBuiltinName? n | return none
    if !(← get).opts.elementwiseBuiltins then
      if (← lookupOrdinary n).isSome then return none
      fail pos "unsupported.builtin"
        s!"the builtin '{n}' is not supported without --elementwise-builtins"
    nargs 2
    let a ← elabRValue args[0]!
    let b ← elabRValue args[1]!
    let .float k := a.ty.ty
      | fail pos "expr.type" s!"{n} operand not of real floating type"
    if !b.ty.ty.same (.float k) then
      fail pos "expr.type" s!"{n} operands of different types"
    if k == .longDouble then
      fail pos "unsupported.builtin" s!"{n} of long double operands is not supported"
    return some (mk (.elementwise op) #[a, b] (.ofType (.float k)))
  | "__builtin_sqrt" =>
    nargs 1
    let d : QualType := .ofType (.float .double)
    return some (mk .sqrt #[← argAs 0 d] d)
  | "__builtin_memcpy" =>
    nargs 3
    let vp : QualType := .ofType (.pointer (.ofType .void))
    let cvp : QualType := .ofType (.pointer (.mk .void { const := true } none))
    let d ← argAs 0 vp
    let s ← argAs 1 cvp
    let n ← argAs 2 (intType t.sizeT)
    if ← rejects .memcpyNonConstant then
      -- An integer constant expression whose evaluation does not overflow.
      if !((evalIntConstExpr (← get) n.toAstConst).run false matches .ok (_, false)) then
        profileCheck n.loc .memcpyNonConstant
    return some (mk .memcpy #[d, s, n] vp)
  | "__builtin_add_overflow" | "__builtin_sub_overflow" | "__builtin_mul_overflow" =>
    nargs 3
    let op : Ast.OverflowOp := if n == "__builtin_add_overflow" then .add
      else if n == "__builtin_sub_overflow" then .sub else .mul
    let a ← promote (← elabRValue args[0]!)
    let b ← promote (← elabRValue args[1]!)
    if !a.ty.ty.isInteger || !b.ty.ty.isInteger then
      fail pos "expr.builtin-args" s!"operands of {n} must have integer type"
    let r ← elabRValue args[2]!
    let ok := match r.ty.ty with
      | .pointer p => !p.quals.const && (match p.ty with
          | .int k => k != .bool
          | _ => false)
      | _ => false
    if !ok then fail r.loc "expr.builtin-args" s!"argument 3 of {n} must be a pointer to a non-const integer type other than _Bool or an enum"
    return some (mk (.overflow op) #[a, b, r] (intType .bool))
  | "__builtin_add_overflow_p" | "__builtin_sub_overflow_p" | "__builtin_mul_overflow_p" =>
    -- The third argument is evaluated, as GCC does, for its type only: not
    -- promoted, so that a bit-field's value has its own width.
    nargs 3
    let op : Ast.OverflowOp := if n == "__builtin_add_overflow_p" then .add
      else if n == "__builtin_sub_overflow_p" then .sub else .mul
    let a ← promote (← elabRValue args[0]!)
    let b ← promote (← elabRValue args[1]!)
    if !a.ty.ty.isInteger || !b.ty.ty.isInteger then
      fail pos "expr.builtin-args" s!"operands of {n} must have integer type"
    let c ← elabRValue args[2]!
    let st ← get
    let boolean {α} : ElabM α := fail c.loc "expr.builtin-args" s!"argument 3 of {n} has boolean type"
    -- The range checked: that of a bit-field's width (of any integer type,
    -- as GCC takes it), or else of the type.
    let ofType : ElabM (Bool × Nat) := match c.ty.ty with
      | .int .bool => boolean
      | .int k => pure (t.isSigned k, t.intWidth k)
      | .enum _ => fail c.loc "expr.builtin-args" s!"argument 3 of {n} has enumerated type"
      | _ => fail c.loc "expr.builtin-args" s!"argument 3 of {n} does not have integral type"
    -- A bit-field's values have GCC's type of its width (`bitFieldOwnType`):
    -- its declared `_Bool` or enumerated type when it is as wide, which is
    -- then rejected as for any operand of that type.
    let (sg, w) ← match (bitFieldValue? st c).bind fun m => m.bitField.map (m, ·) with
      | some (m, bf) =>
        match bitFieldOwnType st m with
        | some (.int .bool) => boolean
        | some (.enum _) => fail c.loc "expr.builtin-args" s!"argument 3 of {n} has enumerated type"
        | _ => pure (bf.signed, bf.width)
      | none => ofType
    -- With constant `a` and `b`, and a `c` without side effects, the call
    -- is an integer constant expression, which `evalIntConst` folds.
    return some (mk (.overflowP op sg w) #[a, b, c] (intType .bool))
  | "__builtin_alloca" | "__builtin_alloca_with_align" | "__builtin_alloca_with_align_and_max" =>
    -- GCC's `void *(size_t)`, `void *(size_t, size_t)` and `void *(size_t,
    -- size_t, size_t)`: the size is evaluated, the others are integer
    -- constants (#365).
    profileCheck pos .alloca n
    let k := if n == "__builtin_alloca" then 1 else if n == "__builtin_alloca_with_align" then 2 else 3
    nargs k
    let sz ← argAs 0 (intType t.sizeT)
    let align ← if k ≥ 2 then some <$> allocaConstArg n 1 args[1]! else pure none
    if let some a := align then
      if !Ast.Builtin.allocaAlignOK a then
        fail (exprPos args[1]!) "expr.builtin-args"
          s!"second argument to '{n}' must be a constant integer power of 2 between 8 and 2147483648 bits"
    let max ← if k ≥ 3 then some <$> allocaConstArg n 2 args[2]! else pure none
    return some (mk (.alloca align max) #[sz] (.ofType (.pointer (.ofType .void))))
  | "__builtin_object_size" | "__builtin_dynamic_object_size" =>
    -- `size_t (const void *, int)`; the first argument is not evaluated,
    -- the second is an integer constant from 0 to 3.
    nargs 2
    let cvp : QualType := .ofType (.pointer (.mk .void { const := true } none))
    let p ← argAs 0 cvp
    let k ← elabRValue args[1]!
    let k0 := k
    let bad {α} : ElabM α :=
      fail k.loc "expr.builtin-args" s!"last argument of '{n}' is not integer constant between 0 and 3"
    -- Converted to the parameter's type `int` first, as GCC does
    -- (`__builtin_object_size(p, 0.0)` is accepted).
    if !k.ty.ty.isInteger && !k.ty.ty.isArithmetic then bad
    let k ← if k.ty.ty.isInteger then pure k else castTo k.loc (intType .int) k (explicit := true)
    let v ← match (evalIntConstExpr (← get) k.toAstConst).run false with
      | .ok (v, _) => pure v
      | .error _ => bad
    if v < 0 || v > 3 then bad
    -- (The type as written, folded into the builtin, #508.)
    keepFoldedArg k0
    return some (mk (.objectSize v.toNat (n == "__builtin_dynamic_object_size")) #[p] (intType t.sizeT))
  | "__builtin_va_arg_pack_len" =>
    nargs 0
    vaArgPackContext pos n
    return some (mk .vaArgPackLen #[] (intType .int))
  | "__builtin_va_arg_pack" =>
    nargs 0
    vaArgPackContext pos n
    fail pos "expr.va-arg-pack" "'__builtin_va_arg_pack()' may only be the last argument of a call of a variadic function"
  | _ =>
    -- `fabs`, the roundings to an integral value and `copysign`, of
    -- `double`, `float` (`f`) or `long double` (`l`): GCC's prototypes, of
    -- that type, so the arguments convert to it.
    if let some (b, k) := Ast.mathBuiltin? n then
      let ty : QualType := .ofType (.float k)
      requireLongDouble pos ty.ty
      let arity := if b matches .copysign then 2 else 1
      nargs arity
      let mut xs : Array AExpr := #[]
      for i in [0:arity] do xs := xs.push (← argAs i ty)
      return some (mk b xs ty)
    if let some (op, k) := Ast.typedOverflowBuiltin? n then
      -- GCC's prototype: `_Bool (T, T, T *)`.
      nargs 3
      let a ← argAs 0 (intType k)
      let b ← argAs 1 (intType k)
      let r ← argAs 2 (.ofType (.pointer (intType k)))
      return some (mk (.overflow op) #[a, b, r] (intType .bool))
    -- The object size checking builtins (`__builtin___memcpy_chk`, ...): a
    -- call of the libc function (`__memcpy_chk`), with GCC's prototype for
    -- the builtin, which GCC calls when it does not fold the check.
    if n.startsWith "__builtin___" then
      let f := (n.drop "__builtin_".length).toString
      let vaParam := adjustParam (← get).vaList {}
      if let some ft := Ast.chkBuiltinType t.sizeT vaParam f then
        -- Calls of glibc's functions too, so `--reject=libc-builtin`
        -- rejects them with the libc builtins.
        profileCheck pos .libcBuiltin n
        let .mk _ ps variadic _ := ft
        let (args, pack) ← vaArgPackArg args ft
        if args.size < ps.length || (args.size > ps.length && !variadic) then
          fail pos "expr.builtin-args" s!"{n} takes {ps.length}{if variadic then " or more" else ""} arguments"
        let mut xs : Array AExpr := #[]
        for h : i in [0:args.size] do
          -- A fixed parameter of the prototype (#418: `conv.char-pointer-sign`).
          if h' : i < ps.length then xs := xs.push (← argAs i ps[i] (charSign := true))
          else
            let a ← elabRValue args[i]
            if a.ty.ty.isVoid then
              fail (exprPos args[i]) "expr.void-argument" s!"argument {i + 1}: invalid use of a void expression"
            xs := xs.push (← defaultArgPromote a)
        let all := xs ++ pack.toArray
        return some (← libCallE n f ft all pos)
    if n.startsWith "__atomic_" || n.startsWith "__sync_" then
      -- Before lowering, which can fail, so that the profile's error is
      -- reported whatever the arguments.
      profileCheck pos .atomics n
      -- As written (`TypedSource.ExprNode.builtinCall`, whose arguments
      -- are those of typing's expansion, `r`).
      if let some r ← atomicBuiltin pos n args then
        return some (atomicCallE n r)
    if n.startsWith "__c11_atomic_" then
      profileCheck pos .atomics n
      return some (atomicCallE n (← c11Builtin pos n args))
    -- The libc string and memory builtins: a call of the libc function.
    if let some ft := Ast.libcBuiltinType t.sizeT (n.drop "__builtin_".length).toString then
      if n.startsWith "__builtin_" then
        -- `--reject=libc-builtin` (#114): an unknown builtin then.
        profileCheck pos .libcBuiltin n
        let .mk _ ps _ _ := ft
        nargs ps.length
        let mut xs : Array AExpr := #[]
        for h : i in [0:ps.length] do
          xs := xs.push (← argAs i ps[i] (charSign := true))
        -- GCC calls an object of that symbol; not supported.
        return some (← libCallE n (n.drop "__builtin_".length).toString ft xs pos)
    if n.startsWith "__builtin_" && (← lookupOrdinary n).isNone then
      fail pos "unsupported.builtin" s!"the builtin '{n}' is not supported"
    return none

-- Atomic builtins (GCC manual, *__atomic Builtins* and *__sync Builtins*)

/-- A memory order argument: a constant from 0 to 5 (`__ATOMIC_RELAXED` to
`__ATOMIC_SEQ_CST`), or an `int` evaluated at run time. The x86 HLE bits
are not supported. Other constant values are invalid (GCC warns, and treats
them as `seq_cst`), except that on a fence GCC accepts them silently, so
there they are unsupported. -/
partial def memOrderArg (x : Syntax.Expr) (fence : Bool) : ElabM OrderArg := do
  let e ← elabRValue x
  let e ← castTo e.loc (intType .int) e
  match (evalIntConst (← get) e.toAstConst).run false with
  | .ok (v, _) =>
    if 0 ≤ v then
      if let some o := Ast.MemOrder.ofNat? v.toNat then
        -- (The order as written, folded into the operation, #508.)
        keepFoldedArg e
        return .const o
    if 65536 ≤ v && v < 4 * 65536 && v % 65536 ≤ 5 then
      fail e.loc "unsupported.atomic-hle" "the HLE bits of a memory order are not supported"
    if fence then fail e.loc "unsupported.atomic-order" s!"the memory order {v} is not supported"
    fail e.loc "atomic.invalid-order" s!"invalid memory model {v}"
  | .error _ => return .runtime e

/-- A memory order argument of an operation that has no `libatomic` form
taking the order at run time (the read-modify-write and flag operations,
the fences): a non-constant order is taken as `seq_cst`, which refines
every order (GCC does the same at run time). It is still evaluated, as an
argument is, side effects and reads included (so that a read unsequenced
with a modification by another operand stays visible, C11 6.5p2): it is
returned too, for a fence (which has no other operand) to be evaluated
before the operation (`seqBefore`), for a flag operation unsequenced with
the pointer (`bindUnseq`). -/
partial def memOrderOf (x : Syntax.Expr) (fence : Bool) : ElabM (Ast.MemOrder × Option AExpr) := do
  match ← memOrderArg x fence with
  | .const o => return (o, none)
  | .runtime e => return (.seqCst, some e)

partial def checkOrder (ok : Bool) (o : Ast.MemOrder) (n : String) (pos : SrcPos) : ElabM Unit := do
  if !ok then fail pos "atomic.invalid-order" s!"invalid memory model 'memory_order_{o.name}' for '{n}'"

/-- The orders of a compare-exchange (C11 7.17.7.4p2): the failure order is
not `release` or `acq_rel`, and no stronger than the success order. -/
partial def checkCmpxchgOrders (s f : Ast.MemOrder) (n : String) (pos : SrcPos) : ElabM Unit := do
  if f == .release || f == .acqRel then
    fail pos "atomic.invalid-order" s!"invalid failure memory model 'memory_order_{f.name}' for '{n}'"
  if f.rank > s.rank then
    fail pos "atomic.invalid-order"
      s!"failure memory model 'memory_order_{f.name}' cannot be stronger than success memory model 'memory_order_{s.name}' for '{n}'"

/-- The `weak` argument of a compare-exchange: a constant; a non-constant
one is taken as strong, which refines weak, and is returned too, to be
evaluated (side effects and reads included, as an argument is)
unsequenced with the other operands (`unseqCas`). -/
partial def weakOf (x : Syntax.Expr) : ElabM (Bool × Option AExpr) := do
  let e ← elabRValue x
  requireScalar e "the weak argument"
  let e ← if e.ty.ty.isInteger then pure e else castTo e.loc (intType .bool) e
  match (evalIntConst (← get) e.toAstConst).run false with
  | .ok (v, _) =>
    -- (The flag as written, folded into the operation, #508.)
    keepFoldedArg e
    return (v != 0, none)
  | .error _ => return (false, some e)

/-- `((void) pre, e)`: the side effects of an order or `weak` argument
(`memOrderOf`, `weakOf`), evaluated before the operation `e`, whose value
is the result. -/
partial def seqBefore (pre : Option AExpr) (e : AExpr) : AExpr :=
  match pre with
  | none => e
  | some p => mkE (.comma (conv .toVoid p (.ofType .void)) e) e.ty .rvalue e.loc

/-- The operands of a compare-exchange, the object `obj` (`*p`), the
pointer `e` to the expected value, the desired value or its pointer `d`
and the orders, with the evaluation of a `weak` argument with side
effects `pre`: when there is one, bound unsequenced with each other
(`bindUnseq`), in the order of the builtin's arguments. -/
partial def unseqCas (pos : SrcPos) (pre : Option AExpr) (p obj e d : AExpr) (s f : OrderArg) :
    ElabM (Option AtomicPre × AExpr × AExpr × AExpr × AExpr × OrderArg × OrderArg) := do
  let some w := pre | return (none, p, obj, e, d, s, f)
  if !(← tempsAvailable pos) then return (some (.expr (conv .toVoid w (.ofType .void))), p, obj, e, d, s, f)
  let ord (o : OrderArg) : Array (AExpr × Bool) := match o with
    | .runtime x => #[(x, true)]
    | .const _ => #[]
  let (pre, refs) ← bindUnseq pos (#[(p, true), (e, true), (d, true), (w, false)] ++ ord s ++ ord f)
  let s' : OrderArg := match s with
    | .runtime _ => .runtime refs[3]!
    | o => o
  let f' : OrderArg := match s, f with
    | .runtime _, .runtime _ => .runtime refs[4]!
    | _, .runtime _ => .runtime refs[3]!
    | _, o => o
  let obj' := mkE (.deref refs[0]! false) obj.ty .lvalue obj.loc
  return (some pre, refs[0]!, obj', refs[1]!, refs[2]!, s', f')

/-- The object argument (a pointer) of an atomic builtin, with the object
`*p`, its value type and size, and whether it is lock-free. `kind` is
`0` for any complete object type (the generic builtins), `1` for an integer
or pointer type, `2` for one other than `_Bool` (the arithmetic ones).
`write` is set when the builtin may store to the object. -/
partial def atomicObjArg (n : String) (args : Array Syntax.Expr) (i kind : Nat) (write : Bool) :
    ElabM (AExpr × AExpr × QualType × Nat × Bool) := do
  let p ← elabRValue args[i]!
  let bad {α} : ElabM α := do
    fail p.loc "atomic.operand-type" s!"operand type '{← showType p.ty}' is incompatible with argument {i + 1} of '{n}'"
  let .pointer pt := p.ty.ty | bad
  if pt.ty.isVoid || pt.ty.isFunction || pt.ty.isArray then bad
  let some lay ← layoutOf? pt.ty | bad
  let vt := pt.valueType
  if kind > 0 && !(vt.ty.isInteger || vt.ty.isPointer) then bad
  if kind > 1 && vt.ty == .int .bool then bad
  if write && pt.quals.const then
    fail p.loc "atomic.const-object" s!"argument {i + 1} of '{n}' discards the 'const' qualifier"
  let obj := mkE (.deref p false) pt .lvalue p.loc
  -- The object's alignment counts, not only its type's: a member of a
  -- packed structure may straddle the units an instruction accesses
  -- atomically.
  let lf := lockFreeObj (← get) obj
  return (p, obj, vt, lay.size, lf)

/-- Whether the buffer `b` (a pointer argument of a generic builtin) points
to the object's value type `vt` itself, not volatile, so that the buffer
can be read or written as an object of that type; otherwise the generic
`libatomic` function copies its bytes. -/
partial def typedBuf (b : AExpr) (vt : QualType) : Bool :=
  match b.ty.ty with
  | .pointer q => q.ty.same vt.ty && !q.quals.volatile
  | _ => false

/-- The object that the pointer `p` points to, for `genLoad` and the others
outside a function.

At file scope (outside a function and a parameter declarator, where
such an operation is not supported, `tempsAvailable`), an operation is
either not evaluated (an operand of
`sizeof`, `typeof` or `__alignof__`, or a `_Generic` controlling
expression), or part of an initializer or a constant expression, which
must be constant. There the operations of an object that is not
lock-free, which need temporaries, are the nodes of a lock-free object
instead, sequentially consistent, as `lvalueConv` does for a load: in an
unevaluated operand only their type counts, and constant evaluation
rejects them (`init.not-constant`), as it does the same operations on a
lock-free object (#62). -/
partial def fileScopeObj (p : AExpr) : AExpr :=
  match p.ty.ty with
  | .pointer pt => mkE (.deref p false) pt .lvalue p.loc
  | _ => mkE (.deref p false) p.ty .lvalue p.loc

/-- `(__atomic_load (n, p, &tmp, order), tmp)` (`TypedSource.AtomicLowering.load`). -/
partial def genLoad (p : AExpr) (vt : QualType) (size : Nat) (o : OrderArg) (pos : SrcPos) :
    ElabM AExpr := do
  if !(← tempsAvailable pos) then return mkE (.atomicLoad (fileScopeObj p) .seqCst false) vt .rvalue pos
  let tmp ← reserveTemp vt pos
  let f ← libFn "__atomic_load" pos
  return atomicOpE (.load f p size o.atomic tmp) vt pos

/-- `__atomic_store (n, p, &(T){v}, order)` (`AtomicLowering.store`). -/
partial def genStore (p v : AExpr) (size : Nat) (o : OrderArg) (pos : SrcPos) : ElabM AExpr := do
  if !(← tempsAvailable pos) then
    return mkE (.atomicStore (fileScopeObj p) v .seqCst false) (.ofType .void) .rvalue pos
  let val ← reserveVal v pos
  let f ← libFn "__atomic_store" pos
  return atomicOpE (.store f p v size o.atomic val false) (libFnRet f) pos

/-- `(__atomic_exchange (n, p, &(T){v}, &tmp, order), tmp)` (`AtomicLowering.exchange`). -/
partial def genExchange (p v : AExpr) (vt : QualType) (size : Nat) (o : OrderArg) (pos : SrcPos) :
    ElabM AExpr := do
  if !(← tempsAvailable pos) then return mkE (.atomicExchange (fileScopeObj p) v .seqCst false) vt .rvalue pos
  let val ← reserveVal v pos
  let tmp ← reserveTemp vt pos
  let f ← libFn "__atomic_exchange" pos
  return atomicOpE (.exchange f p v size o.atomic val tmp) vt pos

/-- `__atomic_compare_exchange (n, p, e, &(T){d}, success, failure)`, for
the pointer `e` to the expected value. A weak compare-exchange is done as
a strong one, which refines it. -/
partial def genCas (p e d : AExpr) (size : Nat) (s f : OrderArg) (pos : SrcPos) : ElabM AExpr := do
  if !(← tempsAvailable pos) then
    let obj := fileScopeObj p
    return mkE (.atomicCompareExchange obj (derefAs e obj.ty.valueType) d false .seqCst .seqCst false false)
      (intType .bool) .rvalue pos
  let val ← reserveVal d pos
  let fn ← libFn "__atomic_compare_exchange" pos
  return atomicOpE (.compareExchange fn p e d size s.atomic f.atomic val) (libFnRet fn) pos

/-- The checks of the constant orders of a load, a store and a
compare-exchange. -/
partial def checkLoadOrder (o : OrderArg) (n : String) (pos : SrcPos) : ElabM Unit := do
  if let .const o := o then checkOrder o.isLoadOrder o n pos
partial def checkStoreOrder (o : OrderArg) (n : String) (pos : SrcPos) : ElabM Unit := do
  if let .const o := o then checkOrder o.isStoreOrder o n pos
partial def checkCasOrders (s f : OrderArg) (n : String) (pos : SrcPos) : ElabM Unit := do
  match s, f with
  | .const s, .const f => checkCmpxchgOrders s f n pos
  | _, .const f =>
    if f == .release || f == .acqRel then
      fail pos "atomic.invalid-order" s!"invalid failure memory model 'memory_order_{f.name}' for '{n}'"
  | _, _ => pure ()

/-- A pointer argument of a generic atomic builtin to a buffer of `size`
bytes, which it reads, or writes when `write` is set. -/
partial def atomicBufArg (n : String) (args : Array Syntax.Expr) (i size : Nat) (write : Bool) :
    ElabM AExpr := do
  let p ← elabRValue args[i]!
  let .pointer pt := p.ty.ty
    | fail p.loc "atomic.operand-type" s!"argument {i + 1} of '{n}' must be a pointer type"
  if pt.ty.isVoid || pt.ty.isFunction then
    fail p.loc "atomic.operand-type" s!"argument {i + 1} of '{n}' must be a pointer to a non-void object type"
  let some lay ← layoutOf? pt.ty
    | fail p.loc "atomic.operand-type" s!"argument {i + 1} of '{n}' must be a pointer to a complete type"
  if lay.size != size then fail p.loc "atomic.size-mismatch" s!"size mismatch in argument {i + 1} of '{n}'"
  if write && pt.quals.const then
    fail p.loc "atomic.const-object" s!"argument {i + 1} of '{n}' discards the 'const' qualifier"
  return p

/-- `*p` as an lvalue of the non-atomic type `vt`: through `(vt *)p` when
`p` points to another type of the same size. -/
partial def derefAs (p : AExpr) (vt : QualType) : AExpr :=
  match p.ty.ty with
  | .pointer q =>
    if q.ty.same vt.ty then mkE (.deref p false) q .lvalue p.loc
    else
      let vp : QualType := .ofType (.pointer vt)
      mkE (.deref (conv .pointerToPointer p vp) false) vt .lvalue p.loc
  | _ => mkE (.deref p false) vt .lvalue p.loc

/-- The value argument of a `_n` builtin, converted to the object's type as
by a cast (GCC accepts an integer for a pointer, and the reverse). -/
partial def atomicValArg (args : Array Syntax.Expr) (i : Nat) (vt : QualType) : ElabM AExpr := do
  let e ← elabRValue args[i]!
  castTo e.loc vt e

/-- An atomic read-modify-write of a builtin on an integer or pointer
object. On an integer, the operation is computed in the unsigned type of
the promoted type, so that it wraps, and converted back. On a pointer, `+`
and `-` add bytes, not elements, as GCC does; other operations on pointers
are not supported. -/
partial def atomicFetchOp (pos : SrcPos) (n op : String) (obj : AExpr) (vt : QualType) (x : Syntax.Expr)
    (fetchOld : Bool) (o : OrderArg) (scaled : Bool := false) : ElabM AExpr := do
  let v ← elabRValue x
  let lf := lockFreeObj (← get) obj
  let (pre, obj, v, o) ← unseqRMW pos obj v o
  return withPre pre (← atomicFetchOpOn pos n op obj vt v fetchOld o scaled lf)

/-- The operands of a read-modify-write builtin, the object `obj` (`*p`),
the operand `v` (as elaborated, before its conversions) and the order
`o`: when the order is not a constant, bound unsequenced with each other
(`bindUnseq`), in the order of the builtin's arguments, so that the order
is evaluated, reads included, even where the operation takes it as
`seq_cst`. -/
partial def unseqRMW (pos : SrcPos) (obj v : AExpr) (o : OrderArg) :
    ElabM (Option AtomicPre × AExpr × AExpr × OrderArg) := do
  let .runtime e := o | return (none, obj, v, o)
  if !(← tempsAvailable pos) then return (none, obj, v, o)
  let (pre, refs) ← bindUnseq pos #[(objPointer obj, true), (v, true), (e, true)]
  return (some pre, mkE (.deref refs[0]! false) obj.ty .lvalue obj.loc, refs[1]!, .runtime refs[2]!)

/-- `atomicFetchOp` on the elaborated operand `v`; `lf` tells whether the
object is lock-free. -/
partial def atomicFetchOpOn (pos : SrcPos) (n op : String) (obj : AExpr) (vt : QualType) (v : AExpr)
    (fetchOld : Bool) (o : OrderArg) (scaled : Bool) (lf : Bool) : ElabM AExpr := do
  let mk (rop : Ast.AtomicRMWOp) (v : AExpr) : ElabM AExpr :=
    atomicRMWOrLoop pos rop obj v fetchOld o (some lf)
  match vt.ty with
  | .pointer _ =>
    if op != "add" && op != "sub" then
      fail pos "unsupported.atomic-pointer-op" s!"'{n}' on a pointer is not supported"
    -- Clang's `__c11_atomic_fetch_add` on a pointer scales the integer
    -- operand by the pointee's size, as `+=` does (`scaled`).
    if scaled then
      if !v.ty.ty.isInteger then
        fail v.loc "atomic.operand-type" s!"the operand of '{n}' on a pointer must be an integer"
      -- On a pointer to a variable length array, scaled at run time.
      if let .pointer q := vt.ty then
        if let some sz ← vmSizeOf? q pos then
          -- The byte offset, as an address (`uintptr_t`), as GCC's
          -- unscaled builtins take it.
          let v ← castTo v.loc (intType (← target).sizeT) (← arithmetic .mul v sz pos)
          return ← mk (.ptrAdd 1 (op == "sub") true) v
      let v ← castTo v.loc (intType (← target).ptrdiffT) v
      return ← mk (.ptrAdd (← pointeeSize vt.ty pos) (op == "sub") true) v
    -- GCC's builtins add bytes to the address (`address`). The operand
    -- converts to the pointer type, as GCC's prototype has it; the
    -- operation takes its value as an address, `uintptr_t`, which every
    -- pointer converts to (an integer converts to it directly, with the
    -- same value: `(long)(int *)-4` would not be representable, C11
    -- 6.3.2.3p6).
    let vp ← castTo v.loc vt v
    let ut := intType (← target).sizeT
    let v ← if v.ty.ty.isInteger then castTo v.loc ut v else castTo v.loc ut vp
    return ← mk (.ptrAdd 1 (op == "sub") true) v
  | t =>
    let st ← get
    let some k := intKindOf? st t | fail pos "atomic.operand-type" s!"operand of '{n}' is not an integer"
    let ck := (promoteKind st.target k).toUnsigned
    let ct := intType ck
    let ak ← arithKind (.int ck) pos
    let v ← castTo v.loc vt v
    let v := convTo .assign v (.int ck)
    let aop : Option ArithOp := match op with
      | "add" => some .add | "sub" => some .sub | "and" => some .bitAnd | "or" => some .bitOr
      | "xor" => some .bitXor | _ => none
    match aop with
    | some a => return ← mk (.arith a ak ct .assign .assign) v
    | none => return ← mk (.nand ak ct .assign .assign) v

/-- Whether GCC evaluates the pointer argument `p` of an
`__atomic_is_lock_free` that it folds to 1 (observed with GCC 11, 13 and
15; GCC's `<stdatomic.h>` defines `atomic_is_lock_free` as the builtin).
It evaluates all of it when it is a comma expression, through casts and
conversions, the operands of a pointer addition and `&*`, and the operands
of a conditional expression, or a conditional expression whose operands
are both a variable, an array or a null pointer constant
(`c ? p : a`); otherwise nothing: `p++`, a call, `&a[i++]`,
`&a[(i++, 1)]`, `p + i++`, an assignment, a statement expression,
`c ? p++ : p`. -/
partial def lockFreeEvaluated (p : AExpr) : Bool :=
  let simple (x : AExpr) : Bool := match x.node with
    | .conv .lvalue y _ _ _ | .conv .arrayDecay y _ _ _ => (y.node matches .var _)
    | .conv _ y _ _ _ => (y.node matches .intConst 0)
    | _ => false
  match p.node with
  | .comma .. => true
  -- (An atomic operation, as the expansion lowering makes of it.)
  | .builtinCall _ _ _ (.atomic a) | .atomicOp a => a.isComma
  -- (As the comma or `vlaBoundExpr` it lowers to.)
  | .vmTypeName pre _ => pre[0]?.any (!·.isVlaBound)
  | .conv .lvalue _ _ _ _ => false
  | .conv _ x _ _ _ => lockFreeEvaluated x
  | .ptrAdd x n _ _ => lockFreeEvaluated x || lockFreeEvaluated n
  | .addrOf y => match y.node with
    | .deref x false => lockFreeEvaluated x
    | _ => false
  | .cond _ x y => lockFreeEvaluated x || lockFreeEvaluated y || (simple x && simple y)
  | _ => false

/-- `__atomic_always_lock_free (sz, p)` and `__atomic_is_lock_free (sz, p)`
for a constant size `sz`: the pointer's pointed-to type gives the
alignment, and a null pointer constant, or a null pointer constant cast to
pointer and integer types (`(void *)(void *)0`, which is not one, #494;
`(char *)0`; `isZeroScalarConstant`), means the type's usual alignment, as
in GCC 14. When the answer is not known, `__atomic_is_lock_free` asks the
library. -/
partial def lockFreeQuery (pos : SrcPos) (n : String) (sz : Int) (p : AExpr) : ElabM AExpr := do
  let t ← target
  let st ← get
  let aligned ← if ← isZeroScalarConstant p then pure true else
    match p.ty.ty with
    | .pointer pt => pure (match typeLayout st pt.ty with
        | some l => sz.toNat ≤ l.align
        | none => false)
    | _ => fail p.loc "atomic.operand-type" s!"argument 2 of '{n}' must be a pointer"
  let lf := 0 ≤ sz && t.isLockFree sz.toNat && aligned
  if lf || n == "__atomic_always_lock_free" then
    let c := intConstE (if lf then 1 else 0) .bool pos
    -- `__atomic_is_lock_free` evaluates its pointer where GCC does
    -- (`lockFreeEvaluated`): with side effects, `((void)p, 1)`, which is
    -- not a constant. C11 7.1.4p1 would have `atomic_is_lock_free`
    -- evaluate it always, but GCC's `<stdatomic.h>` defines it as this
    -- builtin, so the two cannot be told apart.
    if n == "__atomic_is_lock_free" && lockFreeEvaluated p && hasSideEffects p then
      return mkE (.comma (conv .toVoid p (.ofType .void)) c) c.ty .rvalue pos
    -- Otherwise a constant, as in GCC, which does not evaluate the pointer
    -- of `__atomic_always_lock_free` at all: the pointer as written is
    -- folded into it (#508).
    keepFoldedArg p
    return c
  let p ← if p.ty.ty.isPointer then pure p else castTo p.loc (.ofType (.pointer (.ofType .void))) p
  libatomicCall "__atomic_is_lock_free" #[intConstE sz t.sizeT pos, voidPtr p] pos

/-- The `__atomic_*` and `__sync_*` builtins. Returns `none` for a name that
is not one. -/
partial def atomicBuiltin (pos : SrcPos) (n : String) (args : Array Syntax.Expr) :
    ElabM (Option AExpr) := do
  let nargs (k : Nat) : ElabM Unit := do
    if args.size != k then fail pos "expr.builtin-args" s!"{n} takes {k} argument{if k == 1 then "" else "s"}"
  let syncArgs (k : Nat) : ElabM Unit := do
    if args.size < k then fail pos "expr.builtin-args" s!"{n} takes {k} argument{if k == 1 then "" else "s"}"
    if args.size > k then
      fail pos "unsupported.atomic-sync-args" s!"the extra arguments of '{n}' are not supported"
  let voidT : QualType := .ofType .void
  let boolT := intType .bool
  let ucharT := intType .uchar
  let mk (node : ExprNode) (ty : QualType) : AExpr := mkE node ty .rvalue pos
  let toVoid (e : AExpr) : AExpr := conv .toVoid e voidT
  let fetchOps := ["add", "sub", "and", "or", "xor", "nand"]
  let fetchForm (pre post : String) : Option String :=
    fetchOps.find? fun op => n == pre ++ op ++ post
  -- `__atomic_fetch_OP`, `__atomic_OP_fetch`, `__sync_fetch_and_OP`, `__sync_OP_and_fetch`.
  if let some op := fetchForm "__atomic_fetch_" "" then
    nargs 3
    let (_, obj, vt, _, _) ← atomicObjArg n args 0 2 true
    let o ← memOrderArg args[2]! false
    return some (← atomicFetchOp pos n op obj vt args[1]! true o)
  if let some op := fetchForm "__atomic_" "_fetch" then
    nargs 3
    let (_, obj, vt, _, _) ← atomicObjArg n args 0 2 true
    let o ← memOrderArg args[2]! false
    return some (← atomicFetchOp pos n op obj vt args[1]! false o)
  if let some op := fetchForm "__sync_fetch_and_" "" then
    syncArgs 2
    let (_, obj, vt, _, _) ← atomicObjArg n args 0 2 true
    return some (← atomicFetchOp pos n op obj vt args[1]! true (.const .seqCst))
  if let some op := fetchForm "__sync_" "_and_fetch" then
    syncArgs 2
    let (_, obj, vt, _, _) ← atomicObjArg n args 0 2 true
    return some (← atomicFetchOp pos n op obj vt args[1]! false (.const .seqCst))
  match n with
  | "__atomic_load_n" =>
    nargs 2
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 false
    let o ← memOrderArg args[1]! false
    checkLoadOrder o n pos
    if let (true, .const o) := (lf, o) then return some (mk (.atomicLoad obj o false) vt)
    return some (← genLoad p vt size o pos)
  | "__atomic_store_n" =>
    nargs 3
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let v ← atomicValArg args 1 vt
    let o ← memOrderArg args[2]! false
    checkStoreOrder o n pos
    if let (true, .const o) := (lf, o) then return some (mk (.atomicStore obj v o false) voidT)
    return some (← genStore p v size o pos)
  | "__atomic_exchange_n" =>
    nargs 3
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let v ← atomicValArg args 1 vt
    let o ← memOrderArg args[2]! false
    if let (true, .const o) := (lf, o) then return some (mk (.atomicExchange obj v o false) vt)
    return some (← genExchange p v vt size o pos)
  | "__atomic_compare_exchange_n" =>
    nargs 6
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let e ← atomicBufArg n args 1 size true
    let d ← elabRValue args[2]!
    let (w, pre) ← weakOf args[3]!
    let s ← memOrderArg args[4]! false
    let f ← memOrderArg args[5]! false
    checkCasOrders s f n pos
    -- A `weak` argument with side effects: evaluated unsequenced with the
    -- other operands (`bindUnseq`).
    let (pre, p, obj, e, d, s, f) ← unseqCas pos pre p obj e d s f
    let d ← castTo d.loc vt d
    if let (true, true, .const s, .const f) := (lf, typedBuf e vt, s, f) then
      return some (withPre pre (mk (.atomicCompareExchange obj (derefAs e vt) d w s f false false) boolT))
    return some (withPre pre (← genCas p e d size s f pos))
  -- The generic forms: with typed buffers (`typedBuf`), constant orders and
  -- a lock-free object, the operation on the object; otherwise the
  -- `libatomic` function, which copies the buffers' bytes.
  | "__atomic_load" =>
    nargs 3
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 0 false
    let r ← atomicBufArg n args 1 size true
    let o ← memOrderArg args[2]! false
    checkLoadOrder o n pos
    if let (true, true, .const o) := (lf, typedBuf r vt, o) then
      let rd := derefAs r vt
      return some (toVoid (mk (.assign rd (mk (.atomicLoad obj o true) vt)) vt))
    return some (← libatomicCall "__atomic_load" #[← sizeArg size pos, voidPtr p, voidPtr r, o.expr pos] pos)
  | "__atomic_store" =>
    nargs 3
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 0 true
    let v ← atomicBufArg n args 1 size false
    let o ← memOrderArg args[2]! false
    checkStoreOrder o n pos
    if let (true, true, .const o) := (lf, typedBuf v vt, o) then
      return some (mk (.atomicStore obj (readLvalue (derefAs v vt)) o true) voidT)
    return some (← libatomicCall "__atomic_store" #[← sizeArg size pos, voidPtr p, voidPtr v, o.expr pos] pos)
  | "__atomic_exchange" =>
    nargs 4
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 0 true
    let v ← atomicBufArg n args 1 size false
    let r ← atomicBufArg n args 2 size true
    let o ← memOrderArg args[3]! false
    if let (true, true, true, .const o) := (lf, typedBuf v vt, typedBuf r vt, o) then
      let x := mk (.atomicExchange obj (readLvalue (derefAs v vt)) o true) vt
      return some (toVoid (mk (.assign (derefAs r vt) x) vt))
    return some (← libatomicCall "__atomic_exchange"
      #[← sizeArg size pos, voidPtr p, voidPtr v, voidPtr r, o.expr pos] pos)
  | "__atomic_compare_exchange" =>
    nargs 6
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 0 true
    let e ← atomicBufArg n args 1 size true
    let d ← atomicBufArg n args 2 size false
    let (w, pre) ← weakOf args[3]!
    let s ← memOrderArg args[4]! false
    let f ← memOrderArg args[5]! false
    checkCasOrders s f n pos
    -- GCC evaluates the `weak` argument only for the sizes it has sized
    -- operations for; for another one it calls the generic function, which
    -- has no `weak` parameter, and drops the argument, side effects
    -- included (black-box tests). So does this lowering. (The standard
    -- compare-exchange functions have no `weak` argument.)
    -- (The argument dropped is kept as written, #508.)
    let pre ← if [1, 2, 4, 8, 16].contains size then pure pre else do
      if let some x := pre then keepFoldedArg x
      pure none
    let (pre, p, obj, e, d, s, f) ← unseqCas pos pre p obj e d s f
    if let (true, true, true, .const s, .const f) := (lf, typedBuf e vt, typedBuf d vt, s, f) then
      return some (withPre pre
        (mk (.atomicCompareExchange obj (derefAs e vt) (readLvalue (derefAs d vt)) w s f true false) boolT))
    return some (withPre pre (← libatomicCall "__atomic_compare_exchange"
      #[← sizeArg size pos, voidPtr p, voidPtr e, voidPtr d, s.expr pos, f.expr pos] pos))
  | "__atomic_test_and_set" | "__atomic_clear" =>
    nargs 2
    let p ← elabRValue args[0]!
    let .pointer pt := p.ty.ty
      | fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must be a pointer"
    if pt.quals.const then
      fail p.loc "atomic.const-object" s!"argument 1 of '{n}' discards the 'const' qualifier"
    let (o, pre) ← memOrderOf args[1]! false
    -- An order with side effects: evaluated unsequenced with the pointer
    -- (`bindUnseq`).
    let (pre, p) ← match pre with
      | some e =>
        if !(← tempsAvailable pos) then pure (some (AtomicPre.expr (conv .toVoid e voidT)), p) else do
          let (pre, refs) ← bindUnseq pos #[(p, true), (e, false)]
          pure (some pre, refs[0]!)
      | none => pure (none, p)
    -- GCC's `<stdatomic.h>` maps the standard `atomic_flag` operations
    -- to these builtins. The standard interface is told from the GNU
    -- builtin, whose objects are `_Bool` or `char`, by its object: an
    -- `atomic_flag`, a structure in GCC's header.
    let flag := match pt.ty.nonAtomic with
      | .composite _ => true
      | _ => false
    -- The flag is the byte at `p`, set to 1 (GCC's `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL`),
    -- accessed as an `unsigned char` lvalue that keeps the pointee's
    -- `volatile` (an access to a volatile object, C11 6.7.3p7). The
    -- standard operations take a `volatile atomic_flag *` (C11 7.17.8.1,
    -- 7.17.8.2), so their access is volatile whatever the argument's
    -- pointee (#177): for an `atomic_flag`, and for a `void *`, which may
    -- hide a volatile flag and which a volatile access refines (an access
    -- to a volatile object through a non-volatile lvalue is undefined,
    -- 6.7.3p6).
    let vol := pt.quals.volatile || flag || pt.ty.isVoid
    let byteT : QualType := .mk ucharT.ty { volatile := vol } none
    let obj := derefAs (if pt.ty.isFunction then conv .pointerToPointer p (.ofType (.pointer ucharT)) else p) byteT
    if n == "__atomic_clear" then
      -- `atomic_flag_clear_explicit` allows `memory_order_consume` (C11
      -- 7.17.8.2p2): GCC warns and clears with `seq_cst`, which refines it
      -- (a store with `consume` has no ordering of its own). For the GNU
      -- builtin `consume` is invalid.
      let o ← if o == .consume && flag then do
          warn pos "atomic.clear-consume" s!"invalid memory model 'memory_order_consume' for '{n}'; using 'memory_order_seq_cst'"
          pure Ast.MemOrder.seqCst
        else pure o
      checkOrder o.isStoreOrder o n pos
      return some (withPre pre (mk (.atomicStore obj (intConstE 0 .uchar pos) o false) voidT))
    let x := mk (.atomicExchange obj (intConstE 1 .uchar pos) o false) ucharT
    return some (withPre pre (conv .toBool x boolT))
  | "__atomic_thread_fence" | "__atomic_signal_fence" =>
    nargs 1
    let (o, pre) ← memOrderOf args[0]! true
    return some (seqBefore pre (mk (if n == "__atomic_thread_fence" then .atomicFence o else .atomicSignalFence o) voidT))
  | "__atomic_always_lock_free" =>
    nargs 2
    let x ← elabRValue args[0]!
    let sz ← constValue x s!"argument 1 of '{n}'"
    -- (The size as written, folded into the result, #508.)
    keepFoldedArg x
    return some (← lockFreeQuery pos n sz (← elabRValue args[1]!))
  | "__atomic_is_lock_free" =>
    nargs 2
    let t ← target
    let e ← elabRValue args[0]!
    if !e.ty.ty.isInteger then fail e.loc "atomic.operand-type" s!"argument 1 of '{n}' must be an integer"
    let e ← castTo e.loc (intType t.sizeT) e
    let p ← elabRValue args[1]!
    match (evalIntConst (← get) e.toAstConst).run false with
    | .ok (sz, _) =>
      -- (The size as written, folded into the result or into the
      -- library call's argument, #508.)
      keepFoldedArg e
      return some (← lockFreeQuery pos n sz p)
    | .error _ =>
      -- A size known only at run time is passed to the library.
      if !p.ty.ty.isPointer && !(← isNullPointerConstant p) then
        fail p.loc "atomic.operand-type" s!"argument 2 of '{n}' must be a pointer"
      let p ← if p.ty.ty.isPointer then pure p else castTo p.loc (.ofType (.pointer (.ofType .void))) p
      return some (← libatomicCall "__atomic_is_lock_free" #[e, voidPtr p] pos)
  | "__sync_bool_compare_and_swap" | "__sync_val_compare_and_swap" =>
    syncArgs 3
    let (_, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let old ← atomicValArg args 1 vt
    let new ← atomicValArg args 2 vt
    let wb := n == "__sync_val_compare_and_swap"
    -- Outside a function, the node of a lock-free object without the
    -- literal, `*(T *)0` in its place (as `fileScopeObj`, #62).
    if !(← tempsAvailable pos) then
      -- (`old`, which it drops, kept as written, #514.)
      keepFoldedArg old
      let e := derefAs (← castTo pos (.ofType (.pointer vt)) (intConstE 0 .int pos)) vt
      let cas := mk (.atomicCompareExchange obj e new false .seqCst .seqCst false wb) boolT
      if n == "__sync_bool_compare_and_swap" then return some cas
      return some (mk (.comma cas (readLvalue e)) vt)
    -- `expected` is a compound literal initialised with `old` (an operand,
    -- unsequenced with the others); afterwards it holds the value the
    -- object had. For `__sync_val_compare_and_swap` it is written on
    -- success too (`writeBack`), so that its value is the one read from
    -- the object, as GCC returns it, not `old`, which may be a pointer
    -- with the same address but another provenance (#163).
    -- On an object that is not lock-free, the generic compare-exchange
    -- does not write the expected value on success, so the value form is a
    -- loop that reads the object (`syncValCasLoop`).
    if wb && !lf then return some (← syncValCasLoop pos obj old new size)
    let val ← reserveVal old pos
    -- On an object that is not lock-free, `genCas` of the literal's
    -- address (`LowerAtomic.syncCas`).
    let lib ← if lf then pure none else do
      let val2 ← reserveVal new pos
      let fn ← libFn "__atomic_compare_exchange" pos
      pure (some (fn, size, val2))
    let casTy := match lib with
      | none => boolT
      | some (fn, _, _) => libFnRet fn
    return some (atomicOpE (.syncCas obj old new wb val lib) (if wb then vt else casTy) pos)
  | "__sync_lock_test_and_set" =>
    syncArgs 2
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let v ← atomicValArg args 1 vt
    if lf then return some (mk (.atomicExchange obj v .acquire false) vt)
    return some (← genExchange p v vt size (.const .acquire) pos)
  | "__sync_lock_release" =>
    syncArgs 1
    let (p, obj, vt, size, lf) ← atomicObjArg n args 0 1 true
    let z ← castTo pos vt (intConstE 0 .int pos)
    if lf then return some (mk (.atomicStore obj z .release false) voidT)
    return some (← genStore p z size (.const .release) pos)
  | "__sync_synchronize" =>
    nargs 0
    return some (mk (.atomicFence .seqCst) voidT)
  | _ => fail pos "unsupported.builtin" s!"the builtin '{n}' is not supported"

/-- Clang's `__c11_atomic_*` builtins, which Clang's `<stdatomic.h>` expands
to (Clang manual, *Language Extensions*, `__c11_atomic` builtins): the
first argument points to an `_Atomic` object, values are converted to its
non-atomic type as by assignment, and the orders are as for the `__atomic`
builtins. `__c11_atomic_init` is a relaxed store. -/
partial def c11Builtin (pos : SrcPos) (n : String) (args : Array Syntax.Expr) : ElabM AExpr := do
  let nargs (k : Nat) : ElabM Unit := do
    if args.size != k then fail pos "expr.builtin-args" s!"{n} takes {k} argument{if k == 1 then "" else "s"}"
  let voidT : QualType := .ofType .void
  let boolT := intType .bool
  let mk (node : ExprNode) (ty : QualType) : AExpr := mkE node ty .rvalue pos
  -- The `_Atomic` object.
  let object (write : Bool) : ElabM (AExpr × AExpr × QualType × Nat × Bool) := do
    let p ← elabRValue args[0]!
    let .pointer pt := p.ty.ty
      | fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must be a pointer to an _Atomic type"
    let .atomic .. := pt.ty
      | fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must be a pointer to an _Atomic type"
    let some lay ← layoutOf? pt.ty
      | fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must be a pointer to a complete type"
    let size := lay.size
    if write && pt.quals.const then
      fail p.loc "atomic.const-object" s!"argument 1 of '{n}' discards the 'const' qualifier"
    let obj := mkE (.deref p false) pt .lvalue p.loc
    return (p, obj, pt.valueType, size, lockFreeObj (← get) obj)
  let value (i : Nat) (vt : QualType) : ElabM AExpr := do
    convertAssign (← elabRValue args[i]!) vt s!"argument {i + 1} of '{n}'"
  let fetchOps := ["add", "sub", "and", "or", "xor"]
  if let some op := fetchOps.find? (n == "__c11_atomic_fetch_" ++ ·) then
    nargs 3
    let (p, obj, vt, _, _) ← object true
    if !(vt.ty.isInteger || vt.ty.isPointer) then
      fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must point to an atomic integer or pointer"
    if vt.ty == .int .bool then
      fail p.loc "atomic.operand-type" s!"argument 1 of '{n}' must not point to an atomic _Bool"
    let o ← memOrderArg args[2]! false
    return ← atomicFetchOp pos n op obj vt args[1]! true o (scaled := true)
  match n with
  | "__c11_atomic_init" =>
    nargs 2
    let (p, obj, vt, size, lf) ← object true
    let v ← value 1 vt
    if lf then return mk (.atomicStore obj v .relaxed false) voidT
    genStore p v size (.const .relaxed) pos
  | "__c11_atomic_load" =>
    nargs 2
    let (p, obj, vt, size, lf) ← object false
    let o ← memOrderArg args[1]! false
    checkLoadOrder o n pos
    if let (true, .const o) := (lf, o) then return mk (.atomicLoad obj o false) vt
    genLoad p vt size o pos
  | "__c11_atomic_store" =>
    nargs 3
    let (p, obj, vt, size, lf) ← object true
    let v ← value 1 vt
    let o ← memOrderArg args[2]! false
    checkStoreOrder o n pos
    if let (true, .const o) := (lf, o) then return mk (.atomicStore obj v o false) voidT
    genStore p v size o pos
  | "__c11_atomic_exchange" =>
    nargs 3
    let (p, obj, vt, size, lf) ← object true
    let v ← value 1 vt
    let o ← memOrderArg args[2]! false
    if let (true, .const o) := (lf, o) then return mk (.atomicExchange obj v o false) vt
    genExchange p v vt size o pos
  | "__c11_atomic_compare_exchange_strong" | "__c11_atomic_compare_exchange_weak" =>
    nargs 5
    let (p, obj, vt, size, lf) ← object true
    let e ← elabRValue args[1]!
    let ok := match e.ty.ty with
      | .pointer q => q.ty.same vt.ty
      | _ => false
    if !ok then
      fail e.loc "atomic.operand-type" s!"argument 2 of '{n}' must point to the object's non-atomic type"
    if let .pointer q := e.ty.ty then
      if q.quals.const then fail e.loc "atomic.const-object" s!"argument 2 of '{n}' discards the 'const' qualifier"
    let d ← value 2 vt
    let s ← memOrderArg args[3]! false
    let f ← memOrderArg args[4]! false
    checkCasOrders s f n pos
    let weak := n == "__c11_atomic_compare_exchange_weak"
    if let (true, true, .const s, .const f) := (lf, typedBuf e vt, s, f) then
      return mk (.atomicCompareExchange obj (derefAs e vt) d weak s f false false) boolT
    genCas p e d size s f pos
  | "__c11_atomic_thread_fence" | "__c11_atomic_signal_fence" =>
    nargs 1
    let (o, pre) ← memOrderOf args[0]! true
    return seqBefore pre (mk (if n == "__c11_atomic_thread_fence" then .atomicFence o else .atomicSignalFence o) voidT)
  | "__c11_atomic_is_lock_free" =>
    nargs 1
    let t ← target
    let e ← elabRValue args[0]!
    if !e.ty.ty.isInteger then fail e.loc "atomic.operand-type" s!"argument 1 of '{n}' must be an integer"
    let e ← castTo e.loc (intType t.sizeT) e
    let null := mkE (.conv .nullToPointer (intConstE 0 .int pos) false false []) (.ofType (.pointer (.ofType .void))) .rvalue pos
    match (evalIntConst (← get) e.toAstConst).run false with
    | .ok (sz, _) =>
      -- An object of a lock-free size is lock-free when aligned as its
      -- `_Atomic` type is, to its size (the size as written folded into
      -- the result, #508).
      if 0 ≤ sz && t.isLockFree sz.toNat then
        keepFoldedArg e
        return intConstE 1 .bool pos
      libatomicCall "__atomic_is_lock_free" #[e, null] pos
    | .error _ => libatomicCall "__atomic_is_lock_free" #[e, null] pos
  | _ => fail pos "unsupported.builtin" s!"the builtin '{n}' is not supported"

-- Compound literals and statement expressions

/-- A compound literal (C11 6.5.2.5): an automatic object of the enclosing
block inside a function, a static object at file scope. -/
partial def compoundLiteral (l : Syntax.Loc) (tn : TypeName) (items : Array InitItem)
    (braces : Syntax.Loc) : ElabM AExpr := do
  let pos := l.pos
  let (t0, bs) ← withBounds (elabTypeName (hooks ()) tn)
  -- C11 6.5.2.5p1.
  if t0.ty.isVLA then
    fail pos "expr.compound-literal-vla" "compound literal has variable size"
  -- The bounds of a variably modified type (a pointer to a variable
  -- length array) are evaluated with the literal, as with a cast.
  if !bs.isEmpty && !(← isVMM t0.ty) then
    fail pos "unsupported.vla" "a compound literal whose type name has variable length arrays is not supported"
  let pre ← if (← isVMM t0.ty) then boundStmts bs pos else pure #[]
  let init : Initializer := .list l items
  -- An array of unknown size: the list is typed once, against an unbounded
  -- array (`unboundedFor?`), and completes it.
  let unbounded := unboundedFor? t0 init
  let t := t0
  if t.ty.isFunction || t.ty.isVoid then
    fail pos "expr.compound-literal-type" "compound literal of function or void type"
  -- (An array of unknown size has its element's alignment.)
  let probe := match t.ty, unbounded with
    | .array e _, some _ => QualType.mk (.array e (.fixed 1)) t.quals none
    | _, _ => t
  let some lay ← qualLayoutOf? probe
    | fail pos "expr.compound-literal-type" "compound literal has an incomplete type"
  -- In a parameter declarator outside a function (`void h(int n, int
  -- a[(int){n}]);`, `int g(int n, int (*a)[(int){n}]) { ... }`), before
  -- the function's context exists: an automatic object all the same,
  -- which only a definition's entry evaluates (6.9.1p10; in a prototype
  -- the size is not evaluated, 6.7.6.2p5), as GCC 14 takes it (a black
  -- box: it accepts both with `-pedantic-errors`, and evaluates a
  -- definition's on entry). As the hidden bounds there, it is one of the
  -- definition's objects only if its entry has it (`State.protoLocals`,
  -- `functionBody`), declared at the start of the body (#510).
  let proto := (← getFn).isNone && (← currentScopeKind) == .prototype
  if (← getFn).isSome || proto then
    let name ← freshName "__compound_literal"
    modifyFn fun c => { c with usedNames := c.usedNames.insert name }
    let d? ← if proto then pure none else some <$> addLocal { name, type := t, align := lay.align, loc := pos }
    let (tree, w, m) ← elabInitializerW (unbounded.getD t) init
    let some d := d? | do
      let t ← if unbounded.isNone then pure t else completeArrayTo t tree.arrayLength pos
      let some lay ← qualLayoutOf? t
        | fail pos "expr.compound-literal-type" "compound literal has an incomplete type"
      modify fun s => { s with protoLocals := s.protoLocals.push { name, type := t, align := lay.align, loc := pos } }
      let w := w.atBraces braces.pos (spanOf braces)
      let lit := mkE (.compoundLit name (← autoInit pos t tree w m) none) t .lvalue pos
      if pre.isEmpty then return lit
      let pt : QualType := .ofType (.pointer t)
      return mkE (.deref (afterBounds pre (mkE (.addrOf lit) pt .rvalue pos) pos) false) t .lvalue pos
    let (t, d) ← if unbounded.isNone then pure (t, d) else do
      let t ← completeArrayTo t tree.arrayLength pos
      let some lay ← qualLayoutOf? t
        | fail pos "expr.compound-literal-type" "compound literal has an incomplete type"
      pure (t, ← completeLocal d t lay.align)
    -- (The list's braces, not the literal's position, which its
    -- diagnostics are at.)
    let w := w.atBraces braces.pos (spanOf braces)
    let lit := mkE (.compoundLit name (← autoInit pos t tree w m) (some d)) t .lvalue pos
    if pre.isEmpty then return lit
    -- An lvalue: the bounds are set by a statement expression before it,
    -- `*(({ pre }), &lit)`.
    let pt : QualType := .ofType (.pointer t)
    let addr := mkE (.addrOf lit) pt .rvalue pos
    return mkE (.deref (afterBounds pre addr pos) false) t .lvalue pos
  else
    let (t, oi) ← elabStaticInitSized t init pos
    let some lay ← qualLayoutOf? t
      | fail pos "expr.compound-literal-type" "compound literal has an incomplete type"
    let oi := { oi with init := oi.init.atBraces braces.pos (spanOf braces) }
    let sym ← freshOwned "__compound_literal"
    let g : Ast.GlobalVar :=
      { name := sym, symbol := sym, type := t, linkage := .none, status := .definition,
        threadLocal := false, align := lay.align,
        readOnly := isReadOnlyObject (← get) t, loc := pos }
    addSymbol sym (.global (← get).globals.size)
    modify fun st => { st with typedInits := st.typedInits.insert st.globals.size oi, globals := st.globals.push g }
    -- (The literal as written, around the reference to its object, #514.)
    return mkE (.staticCompoundLit (mkE (.var (.global sym)) t .lvalue pos)) t .lvalue pos

/-- A GNU statement expression: its value is that of the last expression
statement, labelled or not, if the body ends with one. -/
partial def statementExpression (pos : SrcPos) (body : Syntax.Stmt) : ElabM AExpr := do
  profileCheck pos .stmtExpr
  if (← getFn).isNone then
    fail pos "expr.stmt-expr-scope" "statement expressions are allowed only inside functions"
  let .compound bl items := body | fail pos "expr.stmt-expr" "malformed statement expression"
  let saved := (← getFn).map (·.stmtExprs) |>.getD []
  modifyFn fun c => { c with stmtExprs := c.nextStmtExpr :: c.stmtExprs, nextStmtExpr := c.nextStmtExpr + 1 }
  let off (e : AExpr) : AExpr := match e.rawNode with
    | .stmtExpr sc b v => .mk (.stmtExpr sc (#[TFenv.offSentinel] ++ b) v) e.ty e.cat e.loc e.span
    | _ => e
  let asm := (← get).asmStmtExprOperand
  modify fun s => { s with asmStmtExprOperand := false }
  let r ← tryCatch (withFenvScope (stmtExprBody pos bl items asm) TFenv.markE off) fun e => do
    modifyFn fun c => { c with stmtExprs := saved }
    throw e
  modifyFn fun c => { c with stmtExprs := saved }
  return r

partial def stmtExprBody (pos : SrcPos) (bl : Syntax.Loc) (items : Array BlockItem) (asm : Bool := false) :
    ElabM AExpr := do
  -- (One whose items are, but one, null statements without attributes:
  -- GCC takes its side effects as that item's, `State.aloneStmtExprs`.)
  if (items.filter fun | .stmt (.expr _ as none) => !as.isEmpty | _ => true).size ≤ 1 then
    modify fun s => { s with aloneStmtExprs := s.aloneStmtExprs.insert pos }
  withScope .block (block := bl.last + 1) do
    pushBlock
    let live := ((← getFn).map (·.vmLive)).getD []
    -- As in GCC, the value is that of the last item that is not a null
    -- statement, a pragma or a static assertion (`({ x;; })` is `x`'s):
    -- those after it are elaborated after it. A null statement with a
    -- `fallthrough` or GNU `assume` attribute is not one
    -- (`Syntax.attrsMakeStmt`): GCC makes a statement of it, which, as the
    -- last item, leaves the statement expression `void` (`({ 1L;
    -- __attribute__((fallthrough)); })`, #457), and, before the value,
    -- keeps it from being an lvalue.
    let inert : BlockItem → Bool
      | .stmt (.expr _ as none) => !Syntax.attrsMakeStmt as
      | .stmt (.pragma ..) | .decl (.staticAssert ..) => true
      | _ => false
    let split (skip : BlockItem → Bool) := match (List.range items.size).reverse.find? (fun i => !skip items[i]!) with
      | some k => (items.extract 0 k, items[k]?, items.extract (k + 1) items.size)
      | none => if items.isEmpty then (items, none, #[]) else (items.pop, items.back?, #[])
    -- GCC skips the declarations after the value too, but those that
    -- make a statement (`trailEnds`): `({ 1L; typedef int T; })` is a
    -- `long`, `({ 1L; int y; })` is `void`. Which they are is known only
    -- once they are elaborated, so they are taken as after the value if
    -- it is an expression statement, labelled or not (but a bound of the
    -- `--emit=c` naming convention, `reservedBoundAssign?`), and the value
    -- is made a statement below if one of them makes a statement.
    let declItem : BlockItem → Bool
      | .decl (.mk ..) => true
      | _ => false
    let (init, last, trail) :=
      let p := split fun it => inert it || declItem it
      let isValue := match p.2.1 with
        | some (.stmt s) => match labelledValue s with
          | some (_, e, _) => !isReservedBoundSyntax e
          | none => false
        | _ => false
      if isValue && p.2.2.any declItem then p else split inert
    let mut stmts ← blockItems init
    let mut value : Option AExpr := none
    -- As in GCC, a statement expression that is only its final expression
    -- statement (inert items aside) is the lvalue GCC folds that
    -- expression to, if it is one, under `stmtExprKeepsLvalue`'s
    -- conditions, and if the expression declares no structure, union or
    -- enumerated type or enumeration constant in its scope (GCC:
    -- `({ a[sizeof (struct { int i; })]; })` and `({ a[sizeof (struct T
    -- *)]; })`, with no `struct T` visible, are not lvalues); its value is otherwise the expression's, converted (C11
    -- 6.3.2.1p2–4).
    let alone := init.all (fun it => inert it || noOpDecl it) && trail.all (fun it => inert it || noOpDecl it)
    let mut cat : ValueCat := .rvalue
    let mut labelled := false
    let n := (← get).pragmas.size
    match last with
    -- A bound of the `--emit=c` naming convention followed by inert items
    -- (`({ f (); __vla_bound_0 = n++; ; })`, as `--emit=c` writes a
    -- statement expression without a value whose last statement sets a
    -- bound, `({ f (); typedef int T[n++]; })`) is that statement
    -- (`reservedBoundAssign?`), as in a block.
    | some it@(.stmt (.expr _ _ (some e))) =>
      if !trail.isEmpty && (← reservedBoundTarget e) then
        -- (Not when the value assigned is not an integer, which sets no
        -- bound: `({ __vla_bound_0 = 1.5; ; })` is that assignment's
        -- value, which is not an lvalue.)
        let ss ← blockItems #[it] false
        match ss.back? with
        | some (.expr v) =>
          stmts := stmts ++ ss.pop
          value := some v
        | _ => stmts := stmts ++ ss
      else
      -- (The expression statement's `assume` attributes, as `stmt` types
      -- them; #520.)
      if let .stmt (.expr _ as _) := it then assumeArgs as (onNull := false) (ignored := true)
      let raw ← elabRaw e
      let declares := (← get).scopes.back?.any fun sc =>
        !sc.tagNames.isEmpty || !sc.ordinaryNames.isEmpty || sc.typesDeclared > 0
      let st ← get
      match (if alone && !declares then gccFoldedLvalue? st st.fenvOn raw else none) with
      | some x =>
        -- `x` is a statement expression kept as a value below (in `raw`).
        let keptValue := x.cat != .lvalue
        if (keptValue && noOwnCompoundLit e) || stmtExprKeepsLvalue e x asm then
          -- A `sizeof` or `_Alignof` marked as having dropped a size
          -- expression (`erasedVM`) in what would be folded away stays in
          -- the document: the statement expression is then a value, as
          -- if it were not an lvalue, and a use of it that needs the
          -- lvalue is refused (`erasedVMLvalueUse`; `({ (sizeof (int
          -- (*)[++n]), x); })` reads `x` and does not increment `n`, as in
          -- GCC); but in a static initialiser, which keeps no marker
          -- (docs/AST.md, *Variably modified types*), it is folded. One of
          -- a structure or union type, whose array members a value would
          -- give as those of a temporary, is refused.
          let dropsMarker := keptValue ||
            (!st.inStaticInit && (erasedVMNodes raw).size != (erasedVMNodes x).size)
          if dropsMarker then
            if x.ty.ty.nonAtomic matches .composite _ then
              fail x.loc "unsupported.stmt-expr-lvalue-erased-vm"
                ("a statement expression that GCC folds to the lvalue of a structure or union, past a " ++
                 "'sizeof' or '_Alignof' of a variably modified type that is not evaluated, is not supported")
            modify fun s => { s with erasedVMLvalues := s.erasedVMLvalues.insert pos }
            value := some (← lvalueConv raw)
          else
          -- The rest of `raw` is dropped: the objects declared in the
          -- operands folded away are declared all the same (`dropped`;
          -- those `x` holds are not, `declareDropped`).
          dropped raw
          -- (The expression statement of an incomplete type is an error,
          -- as in GCC, though the lvalue is not read.)
          if !x.ty.ty.isVoid && !(← isComplete x.ty.ty) then
            fail x.loc "expr.incomplete" s!"use of a value of incomplete type '{← showType x.ty}'"
          -- The expression as written, folded to `x` (#508), unless it is
          -- `x` itself (an lvalue, which `gccFoldedLvalue?` gives as it is).
          -- `raw` holds `x`: what is folded in `x` is kept once, in `raw`
          -- (`unfoldE`), so that nested ones do not double at each level.
          value := some (if raw.cat == .lvalue then x else
            mkE (.folded raw (TypedSource.unfoldE x)) x.ty x.cat x.loc raw.span)
          cat := .lvalue
        else value := some (← lvalueConv raw)
      | none => value := some (← lvalueConv raw)
    | some (.stmt s) =>
      let leading := init.all fun | .stmt (.pragma ..) => true | _ => false
      match labelledValue s with
      | some (labels, e, as) =>
        -- A labelled final expression statement gives the value too, as
        -- in GCC (`({ goto L; L: 42; })` is an `int`): its labels label a
        -- null statement before the value, which a jump to them reaches
        -- as it would reach the expression statement. Its value is never
        -- an lvalue (GCC: "lvalue required" for `({ L: x; }) = 1`).
        stmts := stmts ++ (← blockItems #[.stmt labels] leading)
        -- (The expression statement's attributes, as `stmt` checks them.)
        checkStmtAttrs as
        assumeArgs as (onNull := false) (ignored := true)
        value := some (← elabRValue e)
        labelled := true
      | none => stmts := stmts ++ (← blockItems #[.stmt s] leading)
    | some it =>
      stmts := stmts ++ (← blockItems #[it] (init.all fun | .stmt (.pragma ..) => true | _ => false))
    | none => pure ()
    -- The pragmas in the value's type names are statements before it.
    stmts := stmts ++ (← takePragmasSince n).map .pragma
    -- (The items after the value are placed after the statements that
    -- compute it, below.)
    let mut trailStmts := #[]
    let mut ends := false
    for it in trail do
      match it with
      | .decl d =>
        -- (As `blockItems` elaborates it.)
        let n := (← get).pragmas.size
        let (ss, evaluates) ← recovering (elabDeclarationE d) (pure (#[], some false))
        trailStmts := trailStmts ++ (← takePragmasSince n).map .pragma ++ ss.map (fillTop (spanOf d.loc))
        if ← trailEnds d evaluates then ends := true
      | _ => trailStmts := trailStmts ++ (← blockItems #[it] false)
    -- A `void` value followed by inert items (`({ (void)f(); ; })`, as
    -- `--emit=c` writes a statement expression without a value) is a
    -- statement: its value is `void` either way. (Not one that may make a
    -- temporary: as the value, as in GCC, its temporaries live until the
    -- end of the enclosing full expression, and an expression statement's
    -- end at its end.) So is a value followed by a declaration that makes
    -- a statement (`trailEnds`), as in GCC, whose value is then `void`,
    -- and whose expression statement it then is (its temporaries
    -- included).
    if !trail.isEmpty && cat == .rvalue then
      if let some v := value then
        -- (The attributes of the expression statement, which the value
        -- does not have, are then checked.)
        if ends then
          if let some (.stmt s) := last then
            if let .expr _ as (some _) := afterLabels s then checkStmtAttrs as
        if ends || (v.ty.ty.isVoid && !mayMakeTemporary v) then
          -- (A labelled one is the labelled expression statement.)
          match (if labelled then stmts.back?.bind (relabelNull v) else none) with
          | some st => stmts := stmts.pop.push st
          | none => stmts := stmts.push (.expr v)
          value := none
    -- The variable length arrays of the body are freed at its end (by
    -- lowering, `TypedSource.LowerCtx.freeing`), after the value is
    -- computed: into a temporary of the statement expression, when there is
    -- one.
    let vlas ← vlasSince live
    modifyFn fun c => { c with vmLive := live }
    -- A `void` value (`({ int a[n]; L: (void)f(a); })`) is evaluated for
    -- its effects, before the arrays are freed, with no result temporary.
    if !vlas.isEmpty then
      if let some v := value then
        if v.ty.ty.isVoid then
          stmts := stmts.push (.expr v)
          value := none
    if !vlas.isEmpty then
      if let some v := value then
        let v ← if cat == .lvalue then lvalueConv v else pure v
        cat := .rvalue
        -- The value of an object other than the arrays is the same after
        -- they are freed.
        let plain := match v.node with
          | .conv .lvalue y _ _ _ => match y.unparen with
            | .mk (.var (.local x)) xt _ _ _ => !vlas.contains x && !xt.quals.volatile
            | _ => false
          | _ => false
        if plain then
          value := some v
          let (id, _, out) ← closeScope (vmBounds v.ty.ty) (stmts ++ trailStmts) value
          return mkE (.stmtExpr id out value) v.ty.unqual cat pos
        -- The value of a bit-field is kept with GCC's type of the field
        -- (`bitFieldOwnType`), which promotes as the field's value does.
        let s ← get
        let (v, vt) ← match (bitFieldValue? s v).bind (bitFieldOwnType s) with
          | some ot => pure (if v.ty.ty == ot then v else conv .assign v (.ofType ot), QualType.ofType ot)
          | none => pure (v, v.ty.unqual)
        -- Held in a temporary, which lowering makes and initialises at
        -- the end of the body (`TypedSource.ExprNode.stmtExprValue`).
        let tmpName ← freshTemp .stmtExprValue
        let al := (typeAlign? (← get) vt.ty).getD 1
        let d ← addLocal { name := tmpName, type := vt, align := al, loc := pos }
        -- The items after the value, and the declarations of the objects
        -- typing dropped (`closeScope`), are after its initialisation
        -- (`after`).
        let val := mkE (.stmtExprValue v d #[]) (vt.unqual.withWritten vt.written) .rvalue pos
        let ty := val.ty.unqual
        let (id, _, out) ← closeScope (vmBounds ty.ty) (stmts ++ trailStmts) (some val)
        let val := mkE (.stmtExprValue v d (out.extract stmts.size out.size)) val.ty .rvalue pos
        return mkE (.stmtExpr id (out.extract 0 stmts.size) (some val)) ty .rvalue pos
    -- A statement expression that is an lvalue is the lvalue itself after
    -- lowering: the objects typing made for its value (the bounds of a
    -- variably modified type name in it, also in an operand that is not
    -- evaluated) are the enclosing block's, as they are for the
    -- expression outside a statement expression.
    let mut keepAll : List String := []
    if cat == .lvalue then
      if let some c ← getFn then
        keepAll := ((c.blocks.back?.getD #[]).map (·.name)).toList
        let id := c.scopeIds.back?.getD 0
        let ds := c.dropped.getD id #[]
        if !ds.isEmpty then
          let parent := c.scopeIds[c.scopeIds.size - 2]?.getD 0
          modifyFn fun c => { c with dropped := (c.dropped.erase id).alter parent fun o => some (o.getD #[] ++ ds) }
    let ty := (value.map fun v => if cat == .lvalue then v.ty else v.ty.unqual).getD (.ofType .void)
    let (id, _, out) ← closeScope (vmBounds ty.ty ++ keepAll) (stmts ++ trailStmts) value
    return mkE (.stmtExpr id out value) ty cat pos

-- Initialisers

/-- The code units of a string literal that initialises the character
array type `t` (C11 6.7.9p14–15), or `none` if `e` is not such a string.
A literal longer than the array (its terminating null character aside) is
an error, or with `-fpermissive` a warning and the literal's first code
units, as many as the array has elements, as GCC does. A literal in
parentheses is an extension (6.7.9p14 names the literal, "optionally
enclosed in braces"), an error in the ISO dialects (`gnuOk`), as with GCC's
`-pedantic-errors`, which reports it at `atPos` (the start of the
initialiser, or the brace around it, #349). -/
partial def stringInitFor? (t : QualType) (e : Syntax.Expr) (atPos : Option SrcPos := none) :
    ElabM (Option (Array Nat)) := do
  let some (l, lit) := e.initString? | return none
  let .array elem len := t.ty | return none
  let some ek := intKindOf? (← get) elem.ty | return none
  if e.initStringParen then
    let pos := atPos.getD e.loc.pos
    -- (`gnuOk` at the initialiser's start: an `__extension__` of its own
    -- does not cover it, one before the declaration does, as in GCC.)
    if !(← gnuOk pos) then
      error pos "init.string-paren" "array initialized from parenthesized string constant"
  let (units, sk) ← stringUnits (← litDiagPos l) lit
  let isChar (k : IntKind) := k == .char || k == .schar || k == .uchar
  -- A wide literal needs an element type compatible with its own
  -- (`wchar_t`, `char16_t` or `char32_t`), not merely of the same size:
  -- `int` for `L""` on x86-64 but `unsigned int` on AArch64 (C11 6.7.9p15).
  let ok := if isChar sk then isChar ek else ek == sk
  if !ok then
    fail l.pos "init.string-type" "array of inappropriate type initialized from string constant"
  if let .fixed n := len then
    if units.size > n + 1 then
      -- A constraint violation (6.7.9p2). GCC warns and keeps the first `n`
      -- code units; so does `-fpermissive` here (#45).
      let note := if (← get).opts.permissive then
        s!" (truncated to {n} element{if n == 1 then "" else "s"})" else ""
      permissiveError l.pos "init.string-too-long" s!"initializer-string for array is too long{note}"
      return some (units.extract 0 n)
  return some units

/-- The string literal `e` initialising a character array
(`stringInitFor?`), as written (`TypedSource.Init.string`, #503): typed
with the parentheses around it, and not evaluated: its string is kept in
the source-only storage (`TypedSource.SourceOnly.strings`), under a
generated name of typing's own (`freshOwned` in the source role), as
`typedOnly` keeps one, so that the program's strings and names are as
without it. Its code units are `stringUnits`', without the diagnostic
that `stringInitFor?` gave already. -/
partial def stringWritten (e : Syntax.Expr) : ElabM AExpr := do
  match e with
  | .paren l x =>
    let (x, inner) := parenRun x 0
    let x ← stringWritten x
    return .mk (.paren x inner) x.ty x.cat x.loc (spanOf l)
  | .extension l x =>
    let x ← stringWritten x
    return .mk (.extension x) x.ty x.cat x.loc (spanOf l)
  | .string l lit =>
    let t ← target
    let ek := elemKind t (← isC23) lit.pfx
    let limit := 2 ^ t.intWidth ek
    let units := (encodeElems lit.pfx lit.elems).map (· % limit) |>.push 0
    modify fun s => { s with sourceDepth := s.sourceDepth + 1 }
    let sym ← freshOwned ".str"
    modify fun s => { s with sourceDepth := s.sourceDepth - 1,
                             sourceOnly.strings := s.sourceOnly.strings.push { symbol := sym, elem := ek, units } }
    return .mk (.stringLit sym) (.ofType (.array (intType ek) (.fixed units.size))) .lvalue l.pos (spanOf l)
  | _ => fail (exprPos e) "internal.init-string" "internal error: a string initialiser that is not a string literal"

/-- The initialisation of a flexible array member other than that of a
declared object with static or thread storage (`elabStaticInit`): an error
for an automatic object, as in GCC ("non-static initialization of a
flexible array member"), and unsupported otherwise (a member of a member,
a compound literal at file scope, a `constexpr` object; GCC accepts some
of these, without counting the elements in the object's size). -/
partial def flexibleInitError {α} (pos : SrcPos) : ElabM α := do
  if (← getFn).isSome && !(← get).inStaticInit then
    fail pos "init.flexible-nonstatic" "non-static initialization of a flexible array member"
  fail pos "unsupported.flexible-init" "initialization of a flexible array member is not supported here"

/-- GCC lets a compound literal of the object's type initialise it as if
it were the braced list (an extension, which makes such initialisers
constant). Returns the list when `e` is such a literal, unless the literal
has a volatile part and the initialiser is neither static nor `constexpr`. -/
partial def compoundAsList? (t : QualType) (e : Syntax.Expr) (outer : Option SrcPos := none) :
    ElabM (Option (QualType × Syntax.Loc × Syntax.Loc × Initializer × Option Nat)) := do
  let .compoundLit l tn items b := e.unparen | do
    -- GCC sees through `__extension__` too, so that an automatic array is
    -- not initialised from such a literal either (`init.array`, below),
    -- which `-fpermissive` would otherwise take as the start of brace
    -- elision (#349). Elsewhere the literal is elaborated as itself, a
    -- stricter choice than GCC's, which takes it as the list.
    if let .extension _ x := e.unparen then
      let s ← get
      if t.ty matches .array .. && !s.inStaticInit && !s.inConstexprInit then
        let _ ← compoundAsList? t x (outer.getD e.loc.pos)
    return none
  if !(← isGnu) then return none
  -- Elaborate the type name without keeping its effects; the literal is
  -- elaborated again, as an initialiser list or as itself. As a list, its
  -- type name is not elaborated again, so its profile errors are kept,
  -- and, when it declares a tag, an enumerator, a function (implicitly)
  -- or a label, which is in scope from there on (C17 6.2.1p4, p7; #344),
  -- its effects as for code checked but not evaluated (`State.discarding`:
  -- not the objects it made), but for the bounds of a variably modified
  -- type (`pendingBounds`), which nothing evaluates, and whose automatic
  -- objects are then declared as dropped. It is typed with names of
  -- typing's own (`sourceDepth`). Whether it declares anything is told by
  -- the sizes of the tables and their edits (`tableEdits`), in constant
  -- time.
  let s0 ← get
  set { s0 with sourceDepth := s0.sourceDepth + 1 }
  let ct ← tryCatch (some <$> withoutInitFlex (elabTypeName (hooks ()) tn)) fun _ => pure none
  let s1 ← get
  set (s0.withDigestsOf s1)
  let some ct := ct | return none
  -- The bounds as written, which nothing evaluates, are kept with the
  -- type name's written parts (`TypedSource.WrittenPart.boundSize`,
  -- #514).
  let bounds := (s1.pendingBounds.extract s0.pendingBounds.size s1.pendingBounds.size).map
    fun (b, x, _) => TypedSource.WrittenPart.boundSize b x
  let s1 := { s1 with writtenParts := s1.writtenParts ++ bounds }
  -- The literal stands for a list when its type, completed by its own
  -- initialiser (6.7.9p22), is the object's but for qualifiers, those of
  -- elements included (GCC 14, black-box tests, #444): `(const int[]){7,
  -- 8}` and `(const int[2]){7, 8}` initialise an `int a[2]` member, but
  -- `(int[]){7}` and `(const int[]){7}` do not, nor `(char[]){"ab"}` a
  -- `char a[4]` (its type is `char[3]`); they are then elaborated as
  -- themselves (the pointer they convert to). The list is elaborated for
  -- the object's type, its qualifiers. A literal of unknown bound for an
  -- array of `k` elements is returned with `k`: the list must initialise
  -- exactly that many (`ITree.arrayLength`), which `compoundListInit?`
  -- checks once it is elaborated, rather than counting them first, which
  -- would elaborate nested literals twice at each level. A literal of
  -- variable size (an array of variable length, or an array of them),
  -- which C does not allow (6.5.2.5p1), is elaborated as itself, which
  -- refuses it; one that is only variably modified, `(int (*)[n]){ p }`,
  -- is allowed.
  let rec varSize : CType → Bool
    | .array e n => n matches .variable _ || varSize e.ty
    | _ => false
  if varSize ct.ty then return none
  let (same, need) := match ct.ty, t.ty with
    | .array a .incomplete, .array b n =>
      (compatibleType s0 (unqualDeep a).ty (unqualDeep b).ty,
       match n with | .fixed k => some k | _ => none)
    | x@(.array ..), y@(.array ..) =>
      (compatibleType s0 (unqualDeep (.ofType x)).ty (unqualDeep (.ofType y)).ty, none)
    | x, y => (compatibleType s0 x y, none)
  -- An array with automatic storage is not initialised from a compound
  -- literal: GCC 14 refuses it, whatever the literal (black-box tests,
  -- #444); a static or `constexpr` one is.
  -- (Reported at the start of the initialiser, its parentheses included,
  -- as GCC does.)
  let arrayPos := outer.getD e.loc.pos
  if same && !s0.inStaticInit && !s0.inConstexprInit && t.ty matches .array .. then
    -- A literal of unknown bound is of the array's type only when its list
    -- completes it to the array's length (`compoundListInit?`): `(void
    -- *[]){0}` is a `void *[1]`, which initialises the first element of a
    -- `void *[2]` by brace elision, as in GCC 14 (the Codex review of
    -- #349). Its list is elaborated with every effect then undone.
    let exact ← match need with
      | none => pure true
      | some k => do
        let s ← get
        let r ← tryCatch (some <$> elabInitializer t (.list l items)) fun _ => pure none
        let ok := match r with
          | some (tree, _) => tree.arrayLength == k
          | none => false
        let ok := ok && (← get).errors == s.errors
        set (s.withDigestsOf (← get))
        pure ok
    if !exact then return none
    fail arrayPos "init.array" "array initialized from non-constant array expression"
  -- Not a literal with a volatile part (through `_Atomic` too) in an
  -- initialiser run at run time: its accesses are observable (C11
  -- 5.1.2.3p6), so it is elaborated as itself (#342). A static or
  -- `constexpr` initialiser makes no accesses, and is rewritten as GCC
  -- does. An array is not initialised from such a literal, as in GCC (which
  -- never rewrites an array's automatic initialiser).
  if same && !s0.inStaticInit && !s0.inConstexprInit &&
      (hasVolatilePart s0 ct || hasVolatilePart s0 (.ofType ct.ty.nonAtomic)) then
    if t.ty matches .array .. then
      fail arrayPos "init.array" "array initialized from non-constant array expression"
    return none
  if same then
    let labels := fun (s : State) => (s.fn.map (·.labels.size)).getD 0
    let declares := s1.composites.size != s0.composites.size || s1.enums.size != s0.enums.size ||
      s1.functions.size != s0.functions.size || s1.tableEdits != s0.tableEdits ||
      labels s1 != labels s0
    if declares then
      let s2 : State := State.discarding s0.discardBase s1
      let s2 := { s2 with pendingBounds := s0.pendingBounds, extUses := s0.usesSince s1 (keepFunctions := true) }
      -- (What the type name kept refers to the objects it declared by
      -- their symbols, `State.movedGlobals`.)
      set (match State.movedGlobals s0.globals.size s1 with
        | some m => s2.mapKeptSince m s0.typeofOperands.size s0.constExprs.size s0.writtenParts.size
        | none => s2)
      for (_, x, _) in s1.pendingBounds.extract s0.pendingBounds.size s1.pendingBounds.size do
        dropped x
    -- The `typeof` operands, constant expressions and written parts of
    -- the type name are kept: it is not typed again (#487, #508, #514). The string literals and
    -- objects they refer to are kept in the source-only storage
    -- (`State.keepSourceOnly`), with the names drawn for them (#508).
    else
      let (_, so, typeofs, consts, parts) := s0.keepSourceOnly s1 none
      let s2 := { (s0.withErrorsOf s1) with typeofOperands := s0.typeofOperands ++ typeofs,
                                             constExprs := s0.constExprs ++ consts,
                                             writtenParts := s0.writtenParts ++ parts }
      let o := s0.sourceOnly
      set (if so.strings.size == o.strings.size && so.globals.size == o.globals.size &&
            so.locals.size == o.locals.size && so.composites.size == o.composites.size &&
            so.enums.size == o.enums.size && so.functions.size == o.functions.size then s2
        else { s2.withNamesOf s1 with sourceOnly := so })
  -- (The literal's type as written: what it declares is kept, and when it
  -- declares nothing, the tables it names are as before.)
  return if same then some (ct, l, b, .list l items, need) else none

/-- The initialiser `e` of an object of type `t` that is a compound
literal standing for its list (`compoundAsList?`), elaborated as that
list; `none`, with nothing elaborated, when it is not one, or when the
list of a literal of unknown bound does not initialise exactly the
elements of the object's array (too few, or too many), or has errors
(then the literal is elaborated as itself, as GCC 14 does, #444). -/
partial def compoundListInit? (t : QualType) (e : Syntax.Expr) :
    ElabM (Option (ITree × TypedSource.Init)) := do
  let s ← get
  let some (ct, l, b, i, need) ← compoundAsList? t e | return none
  -- The parentheses around the literal, as written (#514).
  let keepParens : ElabM Unit := do
    let ps := parenSpans #[] e
    if !ps.isEmpty then keepWritten (.parens ps)
  let some k := need | do
    let (tree, w) ← elabInitializer t i
    keepParens
    return some (tree, compoundWritten ct l b w)
  let errs := (← get).errors
  let r ← tryCatch (some <$> elabInitializer t i) fun _ => pure none
  match r with
  | some (tree, w) =>
    if tree.arrayLength == k && (← get).errors == errs then
      keepParens
      return some (tree, compoundWritten ct l b w)
  | none => pure ()
  set (s.withDigestsOf (← get))
  return none

/-- Elaborate the initialiser of an object of type `t` (C11 6.7.9):
resolved (`ITree`), and as written (`TypedSource.Init`), its items not yet
marked `overridden` (`markWritten`). -/
partial def elabInitializer (t : QualType) (init : Initializer) (pre : Option AExpr := none) :
    ElabM (ITree × TypedSource.Init) := do
  -- An `__auto_type` initialiser, elaborated already (`autoTypeOf`).
  if let some v := pre then
    if (aggKind (← get) t).isSome && !compatibleType (← get) v.ty.ty t.ty.nonAtomic then
      fail v.loc "init.type" s!"incompatible types when initializing type '{← showType t}' using type '{← showType v.ty}'"
    let c ← convertAssign v t.unqual "initialization"
    let k ← exprInitKey c
    return (.expr c v k, .expr c k)
  if let .expr e := init then
    if let some r ← compoundListInit? t e then return r
  if let .array _ .incomplete := t.ty then flexibleInitError (initPos init)
  match init with
  | .expr e =>
    if let some units ← stringInitFor? t e then
      let k ← nextInitKey
      return (.string units k, .string (← stringWritten e) units k)
    match aggKind (← get) t with
    | some (.array ..) => fail (exprPos e) "init.array" "array initialized from a non-string expression"
    | some _ =>
      let v ← withoutInitFlex (elabRValue e)
      if compatibleType (← get) v.ty.ty t.ty.nonAtomic then
        let c ← convertAssign v t.unqual "initialization"
        let k ← exprInitKey c
        return (.expr c v k, .expr c k)
      fail v.loc "init.type" s!"incompatible types when initializing type '{← showType t}' using type '{← showType v.ty}'"
    | none =>
      if !(← isComplete t.ty) then fail (exprPos e) "init.incomplete" "variable has an incomplete type"
      let v ← withoutInitFlex (elabRValue e)
      let c ← convertAssign v t.unqual "initialization" (charSign := true) (castWritten := t.written)
      let k ← exprInitKey c
      return (.expr c v k, .expr c k)
  | .list l items =>
    if items.isEmpty then
      -- (GCC's `-pedantic` accepts them under `__extension__` and in system
      -- headers too.)
      if !(← isC23) && !(← gnuOk l.pos) then
        error l.pos "init.empty" "empty initializer braces are a C23 feature"
      let k ← nextInitKey
      return (.empty k, .empty k l.pos (spanOf l))
    -- A character array from a string literal in braces (6.7.9p14).
    if h : items.size = 1 then
      if let .mk #[] (.expr e) := items[0] then
        if let some units ← stringInitFor? t e l.pos then
          let k ← nextInitKey
          return (.string units k, .list #[.mk #[] #[] (.string (← stringWritten e) units k) .live (spanOf e.loc) none] l.pos (spanOf l))
    match aggKind (← get) t with
    | some _ => initList t l items
    | none =>
      if !(← isComplete t.ty) then fail l.pos "init.incomplete" "variable has an incomplete type"
      let .mk ds i := items[0]!
      if !ds.isEmpty then fail l.pos "init.designator" "designator in a scalar initializer"
      if items.size > 1 then error l.pos "init.excess" "excess elements in scalar initializer"
      let (tree, w) ← elabInitializer t i
      return (tree, .list #[.mk #[] #[] w .live (spanOf i.loc) none] l.pos (spanOf l))

/-- `elabInitializer`, with what its form as written needs (`InitMarks`). -/
partial def elabInitializerW (t : QualType) (init : Initializer) (pre : Option AExpr := none) :
    ElabM (ITree × TypedSource.Init × InitMarks) := do
  -- (Only the counters are read, so that the state is not shared, and
  -- copied at each change, while the initialiser is elaborated.)
  let k0 := (← get).initKey
  let o0 := (← get).initOverrides
  let d0 := (← get).initDisorder
  let n0 := (← get).initSymbols
  -- The literals that the tree may read in more than one place are this
  -- object's (`State.initMultiReads`): an initialiser elaborated inside
  -- another (a compound literal's, or a declaration's in a statement
  -- expression) is another object's, and the enclosing one's are kept for
  -- it. (Kept for every initialiser, the set grew with the translation
  -- unit, and a state held while it grew copied it at each insertion.)
  let saved := (← get).initMultiReads
  modify fun s => { s with initMultiReads := {} }
  let (tree, w) ← try elabInitializer t init pre
    finally modify fun s => { s with initMultiReads := saved }
  let k1 := (← get).initKey
  let o1 := (← get).initOverrides
  let d1 := (← get).initDisorder
  let n1 := (← get).initSymbols
  return (tree, w, { k0, k1, overrides := o1 != o0, ordered := d1 == d0, symbolFree := n1 == n0 })

/-- `c` with the declarations an initialiser `ITree` holds: a read of a
range temporary (`shareRangeValue`) holds the temporary and its value. -/
partial def ITree.held (temps : Std.HashMap String (AExpr × TypedSource.LocalDecl))
    (c : TypedSource.Collected) : ITree → TypedSource.Collected
  | .expr e src _ =>
    let c := TypedSource.Expr.collect 0 (TypedSource.Expr.collect 0 c e) src
    match e.node with
    | .conv .lvalue x _ _ _ =>
      match x.node with
      | .var (.local n) =>
        match temps[n]? with
        | some (v, d) =>
          -- The value once, however many elements read it.
          if (c.decl? d.index).isSome then c else TypedSource.Expr.collect 0 (c.add 0 d) v
        | none => c
      | _ => c
    | _ => c
  | .arr es => es.foldl (fun c (_, _, x) => x.held temps c) c
  | .struct ms => ms.foldl (fun c x => x.held temps c) c
  | .uni _ x => x.held temps c
  | .none | .empty _ | .string .. => c

/-- A braced initialiser list for an aggregate of type `t`, with
designators (6.7.9p17–19) and brace elision (6.7.9p20). An initialiser
that a later one overrides is dropped, and so are the objects made in it
(`declareDropped`): those made while typing the outermost list that its
tree does not hold. -/
partial def initList (t : QualType) (l : Syntax.Loc) (items : Array InitItem) :
    ElabM (ITree × TypedSource.Init) := do
  let some c ← getFn | initListItems t l items
  if c.initDepth > 0 then return ← initListItems t l items
  -- (Not `c.locals.size`, which keeps `c` alive while the list is typed,
  -- `localCount`.)
  let n0 ← localCount
  modifyFn fun c => { c with initDepth := 1, initGone := false }
  let (tree, w) ← tryCatch (initListItems t l items) fun e => do
    modifyFn fun c => { c with initDepth := 0 }
    throw e
  modifyFn fun c => { c with initDepth := 0 }
  let some c ← getFn | return (tree, w)
  if c.initGone then
    let held := tree.held c.rangeTemps {}
    declareDropped <| (Array.range (c.locals.size - n0)).filterMap fun k =>
      let i := n0 + k
      if (held.decl? i).isSome then none
      else c.locals[i]?.map fun v => { var := v, index := i, inBlock := (c.owners[i]?.getD 0) != 0 }
  return (tree, w)

/-- `initList`, its items: the tree, and the list as written, each item
with its designators and the subobject it initialises, at `l`. -/
partial def initListItems (t : QualType) (l : Syntax.Loc) (items : Array InitItem) :
    ElabM (ITree × TypedSource.Init) := do
  let mut tree := emptyTree (← get) t
  let mut cursor : Option (List (Nat × Nat)) := (firstChild (← get) t).map fun i => [(i, i)]
  let mut written : Array TypedSource.InitItem := Array.mkEmpty items.size
  let mut prev : Option (List (Nat × Nat)) := none
  for it in items do
    let .mk ds init := it
    let pos := initPos init
    let (target, wds) ← if ds.isEmpty then
        match cursor with
        | some p => pure (p, #[])
        | none => fail pos "init.excess" "excess elements in initializer"
      else resolveDesignators t ds
    let (tree', placed, v, w) ← placeItem t tree target init
    tree := tree'
    -- A GNU range in an automatic initialiser, as in GCC 14 (black-box
    -- tests, #349), which evaluates its value once and copies it to each
    -- element: an expression that is a compound literal of array type (in
    -- parentheses, after `__extension__`), converted to a pointer, is not
    -- allowed ("invalid use of non-lvalue array"), and a braced list for a
    -- subobject of array type must be constant, as in a static
    -- initialiser (`ITree.staticConstant`).
    if placed.any (fun (lo, hi) => lo < hi) && (← getFn).isSome && !(← get).inStaticInit &&
        !(← get).inConstexprInit then
      match init with
      | .expr e =>
        if let some lp := litPos e then
          if v.decaysLiteral lp then
            fail e.loc.pos "init.range-array" "invalid use of non-lvalue array"
      | .list bl _ =>
        let s ← get
        if (typeAt s t placed).any (·.ty matches .array ..) && !v.staticConstant s then
          fail bl.pos "init.array" "array initialized from non-constant array expression"
    let mut w := w
    -- The earlier reads of compound literals that the item split
    -- (`splitAlong`), as split.
    let splits := (← get).initSplits
    if !splits.isEmpty then
      modify fun s => { s with initSplits := #[] }
      for (e, k, r) in splits do
        written := written.map fun (.mk ds p x o isp dl) => .mk ds p (splitWritten e k r x) o isp dl
    -- A GNU range evaluates its initialiser once, the result going to
    -- every element (GCC manual, "Designated Inits"): its expressions with
    -- side effects, or that read an object (which the range's earlier
    -- stores may write, as each step is evaluated at its place), are
    -- evaluated into temporaries, which the elements read. Not in a static
    -- initialiser, at block scope too: its value is a constant, computed
    -- at translation time, and evaluating it again for each element is the
    -- same; an arm of a constant conditional that is not taken is never
    -- evaluated (`static int a[3] = { [0 ... 2] = 1 ? 7 : f() };` is
    -- accepted by GCC 14, #439). (In a `constexpr` initialiser the
    -- temporary is still made, which refuses such a value: GCC 14 refuses
    -- `constexpr int a[3] = { [0 ... 2] = 1 ? 7 : f() };`, not an integer
    -- constant expression, which `constexprProblem` does not see, though
    -- it accepts `constexpr double` so.)
    -- A compound literal of a parameter's size expression outside a
    -- function (`compoundLiteral`, #510) has no function to hold the
    -- temporary in: not supported (GCC 14 evaluates the value once).
    if placed.any (fun (lo, hi) => lo < hi) && v.anyNotConstant && (← getFn).isNone &&
        !(← get).inStaticInit then
      fail pos "unsupported.init-range"
        "a GNU range designator whose value is not constant, in a compound literal in a parameter's size expression outside a function, is not supported"
    if placed.any (fun (lo, hi) => lo < hi) && v.anyNotConstant && (← getFn).isSome &&
        !(← get).inStaticInit then
      let (shared, temps) ← (shareRangeValue v).run {}
      match tree.setAt (← get) t placed shared with
      | .ok (tree', _, _) => tree := tree'
      | .error msg => fail pos "unsupported.init-override" msg
      w := rangeWritten temps w
      modify fun s => { s with initSymbols := s.initSymbols + 1 }
    -- Empty braces for the whole of a flexible array member, which
    -- `placeItem` does not place, initialise nothing and override nothing.
    let use : TypedSource.ItemUse ← do
      if init matches .list .. && v matches .empty _ then
        if let some (c, ms) := (← get).initFlex then
          if t.ty == .composite c && placed.map (·.1) == [ms.size - 1] then pure .noop else pure .live
        else pure .live
      else pure .live
    -- (The item's span and its designator list's as written, #530.)
    let dl := match ds[0]?, ds.back? with
      | some a, some b => some (TypedSource.Span.ofPair a.loc.first b.loc.last)
      | _, _ => none
    written := written.push (.mk wds placed.toArray w use (spanOf it.loc) dl)
    if let some q := prev then
      if !pathAfter q placed then modify fun s => { s with initDisorder := s.initDisorder + 1 }
    prev := some placed
    cursor := advance (← get) t placed
  return (tree, .list written l.pos (spanOf l))

/-- The initialiser as written `w` of a GNU range's value, with each
expression that `shareRangeValue` evaluates into a temporary (by key,
`temps`) the range value of that temporary (`Init.rangeValue`). -/
partial def rangeWritten (temps : Std.HashMap Nat TypedSource.LocalDecl) : TypedSource.Init → TypedSource.Init
  | i@(.expr e k) => match temps[k]? with
    | some d => .rangeValue d e k
    | none => i
  | .list items l sp => .list (items.map fun (.mk ds p x o isp dl) => .mk ds p (rangeWritten temps x) o isp dl) l sp
  | .compound ty l sp i => .compound ty l sp (rangeWritten temps i)
  | i => i

/-- The subobject path a designator list names; a GNU range is one step
naming several elements. Also the designators as written, each index
typed. -/
partial def resolveDesignators (t : QualType) (ds : Array Designator) :
    ElabM (List (Nat × Nat) × Array TypedSource.Designator) := do
  let mut path : Array (Nat × Nat) := #[]
  let mut written : Array TypedSource.Designator := Array.mkEmpty ds.size
  let index (e : Syntax.Expr) : ElabM (AExpr × Int) := withoutInitFlex do
    let x ← (hooks ()).rvalue e
    return (x, ← constValue x "array index in initializer")
  for d in ds do
    let some ct := typeAt (← get) t path.toList | fail (designatorPos d) "init.designator" "invalid designator"
    match d with
    | .field l name =>
      let .composite id := ct.ty.nonAtomic
        | fail l.pos "init.designator" s!"field name '{name}' not in a structure or union initializer"
      let some steps ← findMember id name
        | fail l.pos "init.designator" s!"unknown field '{name}' specified in initializer"
      for (_, i) in steps do path := path.push (i, i)
      written := written.push (.member name l.pos (spanOf l))
    | .index l e =>
      let some (_, n) := arrayElem ct
        | fail l.pos "init.designator" "array index in a non-array initializer"
      let (x, k) ← index e
      noteInitExpr x
      if k < 0 || k ≥ n then fail l.pos "init.designator" "array index in initializer exceeds array bounds"
      path := path.push (k.toNat, k.toNat)
      written := written.push (.index x k.toNat (spanOf l))
    | .range l lo hi =>
      let some (_, n) := arrayElem ct
        | fail l.pos "init.designator" "array index range in a non-array initializer"
      let (xa, a) ← index lo
      let (xb, b) ← index hi
      noteInitExpr xa
      noteInitExpr xb
      if a < 0 || b ≥ n then fail l.pos "init.designator" "array index range in initializer exceeds array bounds"
      if a > b then fail l.pos "init.designator" "empty index range in initializer"
      path := path.push (a.toNat, b.toNat)
      written := written.push (.range xa xb a.toNat b.toNat (spanOf l))
  return (path.toList, written)

/-- Whether evaluating `e` reads an object (an lvalue conversion), besides
what it computes from constants and addresses. -/
partial def readsObject (e : AExpr) : Bool :=
  TypedSource.foldE (fun b x => b || x.node matches .conv .lvalue ..) (fun b _ => b) false e

/-- Whether the initialiser has an expression that is the compound literal
at `pos` (inside parentheses and `__extension__`), of array type,
converted to a pointer, which GCC does not allow as a GNU range's value in
an automatic initialiser (#349); not one inside another literal taken as
its list (`compoundAsList?`). -/
partial def ITree.decaysLiteral (pos : SrcPos) : ITree → Bool
  | .expr _ v _ => match v.node with
    | .conv .arrayDecay x _ _ _ => isLit x
    | _ => false
  | .arr es => es.any (·.2.2.decaysLiteral pos)
  | .struct es => es.any (·.decaysLiteral pos)
  | .uni _ t => t.decaysLiteral pos
  | _ => false
where
  isLit (x : AExpr) : Bool := match x.node with
    | .paren y _ | .extension y => isLit y
    | .compoundLit .. => x.loc == pos
    | _ => false

/-- The position of the compound literal that `e` is, inside parentheses
and `__extension__`. -/
partial def litPos : Syntax.Expr → Option SrcPos
  | .paren _ x | .extension _ x => litPos x
  | .compoundLit l .. => some l.pos
  | _ => none

/-- Whether every expression of the initialiser is constant as the
initialiser of an object with static storage is (`staticScalar`): GCC
14's condition for a GNU range's braced list for an array in an
automatic initialiser (#349). -/
partial def ITree.staticConstant (s : State) : ITree → Bool
  | .expr c _ _ => match (staticScalar s c.ty c).run (#[], none) with
    | .ok _ => true
    | .error _ => false
  | .arr es => es.all (·.2.2.staticConstant s)
  | .struct es => es.all (·.staticConstant s)
  | .uni _ t => t.staticConstant s
  | _ => true

/-- Whether the initialiser has an expression that has side effects or
reads an object (`readsObject`): one a GNU range evaluates once. -/
partial def ITree.anyNotConstant : ITree → Bool
  | .expr e _ _ => hasSideEffects e || readsObject e
  | .arr es => es.any (·.2.2.anyNotConstant)
  | .struct es => es.any (·.anyNotConstant)
  | .uni _ t => t.anyNotConstant
  | _ => false

/-- The initialiser `v` with each expression that has side effects or
reads an object (`readsObject`) replaced by a read of a fresh temporary,
recorded in the function context with the expression it holds (`ITree.held`),
so that a GNU range evaluates it once, at its first store; and, by the key
of each expression replaced, the temporary's declaration (`rangeWritten`). -/
partial def shareRangeValue (v : ITree) : StateT (Std.HashMap Nat TypedSource.LocalDecl) ElabM ITree := do
  match v with
  | .expr e _ key =>
    if !hasSideEffects e && !readsObject e then return v
    -- A read of an inner range's temporary (`[0 ... 1] = { [0 ... 1] = x }`)
    -- is already evaluated once: as the initialiser as written keeps it
    -- (`rangeWritten`, which leaves an `Init.rangeValue` as it is).
    if let .conv .lvalue x _ _ _ := e.node then
      if let .var (.local n) := x.node then
        if ((← getFn).map (·.rangeTemps.contains n)).getD false then return v
    let name ← freshTemp .range
    let ty := e.ty.unqual
    let align := ((← layoutOf? ty.ty).map (·.align)).getD 1
    let d ← addLocal { name, type := ty, align, loc := e.loc }
    modifyFn fun c => { c with usedNames := c.usedNames.insert name, rangeTemps := c.rangeTemps.insert name (e, d) }
    modifyThe (Std.HashMap Nat TypedSource.LocalDecl) (·.insert key d)
    let read := mkE (.conv .lvalue (mkE (.var (.local name)) ty .lvalue e.loc) false false []) ty .rvalue e.loc
    return .expr read read key
  | .arr es => return .arr (← es.mapM fun (lo, hi, x) => do return (lo, hi, ← shareRangeValue x))
  | .struct ms => return .struct (← ms.mapM shareRangeValue)
  | .uni i x => return .uni i (← shareRangeValue x)
  | .none | .empty _ | .string .. => return v

/-- The initialiser as written `w` of an automatic object or compound
literal of type `t` (`TypedSource.Init`), whose steps lowering makes, with
the items that later ones override entirely marked (`markWritten`, from
the resolved tree `tree`). -/
partial def autoInit (pos : SrcPos) (t : QualType) (tree : ITree) (w : TypedSource.Init) (m : InitMarks) :
    ElabM TypedSource.Init := do
  let s ← get
  if denseTooLarge s t tree then
    fail pos "unsupported.init-size" s!"an initialized array of more than {maxInitElements} elements is not supported"
  return markWritten m tree w

/-- The read `e` of a structure that is a compound literal with a volatile
part, or a member of one (`literalRead?`), which an initialiser keeps as a
compound literal (`compoundAsList?`), as the reads of its members, all with
its key, so that a later designator can override one of them (C11
6.7.9p19); lowering makes the first of them that is left evaluate the
literal, and the others read its object (`TypedSource.initSteps`). An
array member is read element by element. Not split when a member's read
is not an lvalue conversion (an atomic member's). -/
partial def splitLiteralRead? (e : AExpr) (key : Nat) : ElabM (Option ITree) := do
  let .conv .lvalue x _ _ _ := e.node | return none
  if (literalBase? x).isNone then return none
  let .composite c := x.ty.ty | return none
  let comp ← getComposite c
  if comp.isUnion || !hasVolatilePart (← get) x.ty then return none
  let mut ms := #[]
  for h : i in [0:comp.members.size] do
    let m := comp.members[i]
    -- (Unnamed bit-fields are not initialised, 6.7.9p9.)
    if m.name.isNone && m.bitField.isSome then ms := ms.push .none
    else
      let some l ← leaf (← memberAccess x [(c, i)] x.loc) | return none
      ms := ms.push l
  return some (.struct ms)
where
  leaf (lv : AExpr) : ElabM (Option ITree) := do
    match lv.ty.ty with
    | .array _ (.fixed n) =>
      let p ← lvalueConv lv
      let .pointer el := p.ty.ty | return none
      let mut es := #[]
      for k in [0:n] do
        let sum ← ptrAddE p (intConstE k .int lv.loc) false lv.loc
        let some l ← leaf (mkE (.deref sum true) el .lvalue lv.loc) | return none
        es := es.push (k, k, l)
      return some (.arr es)
    -- (A flexible array member has no elements.)
    | .array .. => return some .none
    | _ =>
      let r ← lvalueConv lv
      if !(r.node matches .conv .lvalue ..) then return none
      return some (.expr r r key)

/-- A split read of a compound literal (`splitLiteralRead?`) as written:
the list of the reads of its parts, at the literal's position, with the
span of the read, `span` (the lists inside it have none: no braces are
written for them), #527. -/
partial def splitWrittenForm (pos : SrcPos) (span : TypedSource.Span := {}) : ITree → TypedSource.Init
  | .expr e _ k => .expr e k
  | .struct ms => .list (items ms.toList.zipIdx) pos span
  | .arr es => .list (es.map fun (lo, hi, x) => .mk #[] #[(lo, hi)] (splitWrittenForm pos {} x) .live {} none) pos span
  | _ => .none
where
  items : List (ITree × Nat) → Array TypedSource.InitItem
    | [] => #[]
    | (.none, _) :: rest => items rest
    | (x, i) :: rest => #[.mk #[] #[(i, i)] (splitWrittenForm pos {} x) .live {} none] ++ items rest

/-- The initialiser as written `w` with the read `e` of key `k` replaced by
its split form `r` (`State.initSplits`). -/
partial def splitWritten (e : AExpr) (k : Nat) (r : TypedSource.Init) : TypedSource.Init → TypedSource.Init
  | i@(.expr x k') => if k' == k && x == e then r else i
  | .list items l sp => .list (items.map fun (.mk ds p x o isp dl) => .mk ds p (splitWritten e k r x) o isp dl) l sp
  | .compound ty l sp i => .compound ty l sp (splitWritten e k r i)
  | i => i

/-- `tree` with the reads of compound literals that the path `p` descends
into split into the reads of their members (`splitLiteralRead?`), each
split recorded for the initialiser as written (`State.initSplits`); `none`
when there is none to split, the tree then being unchanged. Each step takes
time logarithmic in the entries of an array (`firstEntryFrom`) and
rebuilds nothing when nothing is split, so that placing `n` items costs
`n log n`, not `n ^ 2` (#380). -/
partial def splitAlong (t : QualType) (tree : ITree) (p : List (Nat × Nat)) : ElabM (Option ITree) := do
  let (i, hi) :: rest := p | return none
  match tree with
  | .expr e _ key =>
    match ← splitLiteralRead? e key with
    | some tree' =>
      modify fun s => { s with
        initSplits := s.initSplits.push (e, key, splitWrittenForm e.loc e.span tree')
        initMultiReads := match literalRead? e with
          | some n => s.initMultiReads.insert n
          | none => s.initMultiReads }
      return some ((← splitAlong t tree' p).getD tree')
    | none => return none
  | .struct ms =>
    let some ct := childType (← get) t i | return none
    if h : i < ms.size then
      let some x ← splitAlong ct ms[i] rest | return none
      return some (.struct (ms.set i x))
    else return none
  | .arr es =>
    if i != hi then return none
    let some ct := childType (← get) t i | return none
    -- The entries are disjoint and in increasing order: the one that holds
    -- element `i`, if any, is the first that ends at or after it.
    let j := firstEntryFrom es i
    if h : j < es.size then
      let (lo, hi', x) := es[j]
      if lo != i || hi' != i then return none
      let some x' ← splitAlong ct x rest | return none
      return some (.arr (es.set j (lo, hi', x')))
    else return none
  | .uni j x =>
    let some ct := childType (← get) t i | return none
    if j == i then
      let some x' ← splitAlong ct x rest | return none
      return some (.uni j x')
    else return none
  | _ => return none

/-- Initialise the subobject at `p` from one list element; an expression
for an aggregate subobject descends into its first subobject (brace
elision). Returns the tree, the path actually initialised and the
initialiser placed there, resolved and as written. -/
partial def placeItem (t : QualType) (tree : ITree) (p : List (Nat × Nat)) (init : Initializer) :
    ElabM (ITree × List (Nat × Nat) × ITree × TypedSource.Init) := do
  let pos := initPos init
  let set (tree : ITree) (p : List (Nat × Nat)) (vw : ITree × TypedSource.Init) :
      ElabM (ITree × List (Nat × Nat) × ITree × TypedSource.Init) := do
    let (v, w) := vw
    let tree := (← splitAlong t tree p).getD tree
    match tree.setAt (← get) t p v with
    | .ok (tree', lost, gone) =>
      -- A range's entry may be split into pieces that each hold `v`.
      if p.any (fun (lo, hi) => lo < hi) then
        let ls := v.literalsRead
        if !ls.isEmpty then modify fun s => { s with initMultiReads := s.initMultiReads.insertMany ls }
      -- The read of a part of a compound literal that another read still
      -- evaluates (`splitLiteralRead?`) loses nothing. Only a literal that
      -- may be read in more than one place (`State.initMultiReads`) can be
      -- read in the tree after its read here is replaced, so that the tree
      -- is searched only for those: searched at every override, placing
      -- `n` items took time quadratic in `n` (#380).
      let lost ← if !lost || !gone.all (·.onlyLiteralReads) then pure lost else do
        let multi := (← get).initMultiReads
        let names := gone.flatMap (·.literalsRead)
        if names.isEmpty then pure false
        else if !names.all multi.contains then pure true
        else
          let kept := tree'.literalsRead
          pure !(names.all kept.contains)
      if lost then
        warn pos "init.override" "initialized field with side effects overwritten"
      if !gone.isEmpty then
        modifyFn fun c => { c with initGone := true }
        modify fun s => { s with initOverrides := s.initOverrides + 1 }
      return (tree', p, v, w)
    | .error msg => fail pos "unsupported.init-override" msg
  match init with
  | .list .. =>
    let some st := typeAt (← get) t p | fail pos "init.designator" "invalid initializer position"
    let (v, w) ← elabInitializer st init
    -- Empty braces for the whole of a flexible array member give it no
    -- elements, and GCC lets them override nothing: an earlier initialiser
    -- of the member keeps its elements, and their count.
    if v matches .empty _ then
      if let some (c, ms) := (← get).initFlex then
        if t.ty == .composite c && p.map (·.1) == [ms.size - 1] then
          -- Not placed, the braces are marked `noop` (`initListItems`).
          modify fun s => { s with initOverrides := s.initOverrides + 1 }
          return (tree, p, v, w)
    set tree p (v, w)
  | .expr e =>
    -- The path and the type at its end are extended step by step, so that
    -- a deep descent takes time linear in its depth.
    let some st0 := typeAt (← get) t p | fail pos "init.designator" "invalid initializer position"
    let mut path := p.toArray
    let mut st := st0
    let mut cached : Option AExpr := none
    -- The descent is bounded by the depth of the type.
    for _ in [0:4096] do
      if let .array _ .incomplete := st.ty then flexibleInitError pos
      if let some units ← stringInitFor? st e then
        let k ← nextInitKey
        return ← set tree path.toList (.string units k, .string (← stringWritten e) units k)
      if let some (v, w) ← compoundListInit? st e then
        return ← set tree path.toList (v, w)
      let s ← get
      match aggKind s st with
      | none =>
        let v ← match cached with
          | some v => pure v
          | none => withoutInitFlex (elabRValue e)
        let c ← convertAssign v st.unqual "initialization" (charSign := true) (castWritten := st.written)
        let k ← exprInitKey c
        return ← set tree path.toList (.expr c v k, .expr c k)
      | some (.array ..) =>
        let some i := firstChild s st | fail pos "init.excess" "excess elements in initializer"
        let some ct := childType s st i | fail pos "init.designator" "invalid initializer position"
        path := path.push (i, i)
        st := ct
      | some _ =>
        let v ← match cached with
          | some v => pure v
          | none => withoutInitFlex (elabRValue e)
        cached := some v
        if compatibleType (← get) v.ty.ty st.ty.nonAtomic then
          let c ← convertAssign v st.unqual "initialization"
          let k ← exprInitKey c
          return ← set tree path.toList (.expr c v k, .expr c k)
        let s ← get
        let some i := firstChild s st | fail pos "init.excess" "excess elements in initializer"
        let some ct := childType s st i | fail pos "init.designator" "invalid initializer position"
        path := path.push (i, i)
        st := ct
    -- GCC has no such limit, so this is an implementation limit (#64).
    fail pos "unsupported.init-depth"
      "brace elision through more than 4096 levels of subobjects is not supported"

/-- The initialiser of an object with static or thread storage: both forms.
With `flexOK` (a declared object, not a compound literal), the object's
flexible array member may be initialised, as GCC allows as an extension
(#214; GCC manual, *Arrays of Length Zero*): its elements, `n` of them,
follow the structure, whose extent is then `sizeof` the structure plus
`n` elements (`GlobalInit.flexCount`), as GCC lays it out. -/
partial def elabStaticInit (t : QualType) (init : Initializer) (pre : Option AExpr := none)
    (flexOK : Bool := false) : ElabM TypedSource.StaticObjInit := do
  -- While the initialiser is resolved, its traversal sees the member as an
  -- array long enough for any initialiser (`State.initFlex`; expressions
  -- inside it see the declared type); the conversion to the typed form
  -- then sees it with its `n` elements, in a copy of the state that is not
  -- kept. The composite cannot contain itself, so only this object's
  -- initialiser is affected.
  -- (Only the members of the composite are held, not the state: what the
  -- initialiser keeps, `keepWritten`, is then not copied.)
  let comps := (← get).composites
  let flex := if flexOK && pre.isNone && init matches .list .. then
      (TypedSource.flexibleMember? comps t).map fun (c, i, e) => (c, i, e, comps[c]!.members)
    else none
  let declared := match flex with
    | some (_, i, _, ms) => ms[i]!.type
    | none => default
  let sized (e : QualType) (n : Nat) : QualType := .mk (.array e (.fixed n)) declared.quals declared.written
  let members (n : Nat) : Option (Nat × Array Member) := flex.map fun (c, i, e, ms) =>
    (c, ms.modify i fun m => { m with type := sized e n })
  let saved := (← get).inStaticInit
  let savedFlex := (← get).initFlex
  modify fun s => { s with inStaticInit := true, initFlex := members maxInitElements }
  let (tree, w, m) ← try elabInitializerW t init pre
    finally modify fun s => { s with inStaticInit := saved, initFlex := savedFlex }
  -- The number of elements the member's initialiser gives.
  let n := match flex, tree with
    | some (_, i, _, _), .struct ms =>
      match ms[i]? with
      | some (.arr es) => (es.back?.map (·.2.1 + 1)).getD 0
      | some (.string us _) => us.size
      | _ => 0
    | _, _ => 0
  let some (_, _, elemTy, _) := (if n == 0 then none else flex)
    | -- Not a flexible array member's initialiser.
      let s ← get
      if denseTooLarge s t tree then
        fail (initPos init) "unsupported.init-size" s!"an initialized array of more than {maxInitElements} elements is not supported"
      match (staticWritten s m t tree w).run (#[], none) with
      | .ok (w, overflows, free) =>
        for p in overflows do
          warn p "const.overflow" "integer overflow in constant expression"
        noteSymbolFree m w
        return { init := w, freeFloat := free }
      | .error (p, id, msg) => fail p id msg
  -- GCC's `-pedantic` diagnoses it.
  if !(← gnuOk (initPos init)) then
    fail (initPos init) "init.flexible-member"
      "initialization of a flexible array member (a GNU extension) requires a gnu* dialect or '__extension__'"
  let esz := ((← layoutOf? elemTy.ty).map (·.size)).getD 0
  let size := ((← layoutOf? t.ty).map (·.size)).getD 0
  let tg ← target
  if size + n * esz > tg.intMax tg.ptrdiffT then
    fail (initPos init) "decl.array-too-large" "size of array exceeds the maximum object size"
  do
    let s0 ← get
    let s := match members n with
      | some (c, ms) => { s0 with composites := s0.composites.modify c fun C => { C with members := ms } }
      | none => s0
    if denseTooLarge s t tree then
      fail (initPos init) "unsupported.init-size" s!"an initialized array of more than {maxInitElements} elements is not supported"
    match (staticWritten s m t tree w).run (#[], none) with
    | .ok (w, overflows, free) =>
      for p in overflows do
        warn p "const.overflow" "integer overflow in constant expression"
      noteSymbolFree m w
      return { init := w, freeFloat := free, flexCount := n }
    | .error (p, id, msg) => fail p id msg

/-- `elabStaticInit` of an object of type `t`, which may be an array of
unknown size that its braced list completes (`unboundedFor?`): the list is
typed once, against an unbounded array, and the completed type returned
with the initialiser; `t` itself for any other. -/
partial def elabStaticInitSized (t : QualType) (init : Initializer) (pos : SrcPos)
    (pre : Option AExpr := none) (flexOK : Bool := false) :
    ElabM (QualType × TypedSource.StaticObjInit) := do
  let some u := unboundedFor? t init | return (t, ← elabStaticInit t init pre flexOK)
  let saved := (← get).inStaticInit
  let savedFlex := (← get).initFlex
  modify fun s => { s with inStaticInit := true, initFlex := none }
  let (tree, w, m) ← try elabInitializerW u init pre
    finally modify fun s => { s with inStaticInit := saved, initFlex := savedFlex }
  let t ← completeArrayTo t tree.arrayLength pos
  let s ← get
  if denseTooLarge s t tree then
    fail (initPos init) "unsupported.init-size" s!"an initialized array of more than {maxInitElements} elements is not supported"
  match (staticWritten s m t tree w).run (#[], none) with
  | .ok (w, overflows, free) =>
    for p in overflows do
      warn p "const.overflow" "integer overflow in constant expression"
    noteSymbolFree m w
    return (t, { init := w, freeFloat := free })
  | .error (p, id, msg) => fail p id msg

-- Declarations

/-- A declaration at file or block scope. At block scope, returns the
initialisation statements of the automatic objects it declares. -/
partial def elabDeclaration (d : Syntax.Declaration) : ElabM (Array TypedSource.Stmt) :=
  return (← elabDeclarationE d).1

/-- `elabDeclaration`, and whether `d` has no declarators and its
specifiers evaluate something, as GCC 14's do (`trailEnds`): the bounds of
a variable length array type they write (`__typeof__(int[n])`,
`_Atomic(int (*)[n])`), or the operand of `typeof` of a variably modified
type when it is an identifier (`__typeof__(a)`, for a variable length
array `a` or a pointer to one, also in `__typeof__(__typeof__(a))`; not
a typedef name, `__typeof__(VT)`, whose bounds are evaluated already).
`none` for another operand of such a type, where the frontend cannot tell
(GCC: `__typeof__(*p)` evaluates something, `__typeof__(&a)` does not). -/
partial def elabDeclarationE (d : Syntax.Declaration) : ElabM (Array TypedSource.Stmt × Option Bool) := do
  let H := hooks ()
  match d with
  | .staticAssert l c msg => staticAssert H l c msg; return (#[], some false)
  | .mk l specs inits =>
    -- An attribute declaration with only empty specifiers (`[[]];` or
    -- `__attribute__(());`) declares nothing and needs no diagnostic.
    if specs.isEmpty && inits.isEmpty then return (#[], some false)
    -- The bounds of variable length array types in the specifiers
    -- (`typeof(int[n])`) are evaluated once, before the declarators'.
    let (s, sb) ← withBounds (elabSpecs H specs l.pos inits.isEmpty .decl)
    if inits.isEmpty then
      if !declaresTag specs then
        warn l.pos "decl.does-not-declare" "declaration does not declare anything"
        -- The type its specifiers give, as written, which no entity has
        -- (`typedef int T; T;`): at the declaration's span (#530).
        keepWritten (.typeName none s.type l.pos (spanOf l))
      -- They are evaluated without a declarator too, as in GCC
      -- (`__typeof__(int[n++]);` increments `n`): in an expression
      -- statement, as a type name's are, since no identifier has the
      -- type (a jump past the declaration is allowed, as in GCC).
      let pre ← boundStmts sb l.pos
      let out : Array TypedSource.Stmt := if pre.isEmpty then #[] else
        let zero := intConstE 0 .int l.pos
        #[.expr (afterBounds pre (mkE (.conv .toVoid zero false false []) (.ofType .void) .rvalue l.pos) l.pos)]
      let ops := typeofOperands specs
      let evaluates ←
        if sb.any (!·.1.isEmpty) then pure (some true)
        else if ops.isEmpty || !(← isVMM s.type.ty) then pure (some false)
        else pure (if ops.all (·.unparen matches .ident ..) then some true else none)
      return (out, evaluates)
    if s.autoType && inits.size > 1 then
      fail l.pos "decl.auto-type" "'__auto_type' may only be used with a single declarator"
    let mut out ← declBounds sb l.pos
    for idecl in inits do
      -- Only a declaration whose own specifiers define an anonymous
      -- structure or union can give it an aligned typedef's alignment
      -- (`declOne`); an earlier typedef's type is shared with what used it.
      out := out ++ (← recovering (declOne s idecl (inits.size > 1 || !hasAnonymousComposite specs))
        (pure #[]))
      -- A redeclaration that bound nothing new (`State.pendingDeprecation`).
      if let some (n, p, dep) := (← get).pendingDeprecation then
        modify fun st => { st with pendingDeprecation := none }
        noteDeclaration n p dep
    return (out, some false)

/-- One declarator of a declaration; `shared` when the declaration has
others, which share its specifiers' type, or when its specifiers do not
define the anonymous structure or union they denote. -/
partial def declOne (s : Specs) (idecl : InitDeclarator) (shared : Bool := false) : ElabM (Array TypedSource.Stmt) := do
  let H := hooks ()
  let .mk l lead decl asmLabel' attrs0 init := idecl
  let asmLabel := asmLabel'.map (·.2)
  -- (The assembler name as written, which the symbol or the register
  -- holds, `TypedSource.WrittenPart.text`, #524.)
  if let some (ml, lit) := asmLabel' then keepAsmLabel ml lit
  -- Outside a function definition, the declarator owns the symbols
  -- generated in it (`State.declOwner`, `State.owner`; the first of its
  -- declaration is already the owner, `elabExternal`).
  if (← get).definition.isNone then
    if let some n := declaratorName decl then noteDeclOwner n init.isSome
  -- Attributes before the declarator apply to the declared entity, as
  -- those after it do (GCC manual, "Attribute Syntax"). Each is processed
  -- in source order, as what it declares is visible to what follows.
  let la ← processAttrs H .decl lead
  let (d, db) ← withBounds (declarator H s.type decl .decl)
  let (d, pre) ← if s.autoType then autoTypeOf s decl d init l.pos else pure (d, none)
  let (d, a) ← declAttrs H s la attrs0 d l.pos
  let some (name, pos) := d.name
    | fail l.pos "decl.no-name" "declaration without a name"
  declDeprecation s la attrs0 name pos a
  declChecks s a d pos
  if s.storage == some .typedef then
    return ← declTypedef s a d db init name pos l shared
  match d.type.ty with
  | .function ft => declFunctionName s a d decl init asmLabel name pos ft
  | _ =>
  if s.isInline || s.noreturn || (s.storage == some .register && s.alignas.isSome) then
    objectSpecChecks s name pos
  let file ← atFileScope
  -- GCC rejects `section` on a block-scope object that is not `static`,
  -- `extern` and `constexpr` ones included: "section attribute cannot be
  -- specified for local variables" (also when an assembler name makes the
  -- object another one's, lean-c-frontend#153).
  if !file && s.storage != some .static && a.sectionName.isSome then
    failLocalSection name pos
  if s.constexpr then
    return ← constexprObject s d.type a name pos (declTokens decl) (asmName asmLabel) init pre
  if file || s.storage == some .extern then
    return ← declLinkedObject H s a d decl init pre asmLabel name pos file
  -- A local explicit register variable (GCC manual, *Local Register
  -- Variables*).
  let asmReg ← match asmLabel with
    | none => pure none
    | some lit => localAsmRegister s a d name pos lit
  if s.threadLocal && s.storage != some .static then
    failThreadLocalBlock name pos
  let a ← tlsModelCheck s a pos
  if (← lookupOrdinaryHere name).isSome then
    failRedefinition name pos
  if (← isVMM d.type.ty) then
    if s.storage == some .static then
      return ← declStaticVM s a d decl db init pre name pos
  if d.type.ty.isVLA then
    return ← declVLAObject s a d db init name pos
  let bstmts ← declBounds db pos
  -- An array of unknown size that a braced list completes (C11 6.7.9p22)
  -- is in scope from the end of its declarator (6.2.1p7) with its
  -- incomplete type, which it has until the end of its initialiser; the
  -- list is typed once (`unboundedFor?`), the object then completed. A
  -- string completes it first.
  let incompleteAt := !(← isComplete d.type.ty)
  let sized := (init.bind (unboundedFor? d.type)).isSome
  let t ← if sized then pure d.type else completeFromInit H d.type init pos
  if t.ty.isVoid then failVoidObject name pos
  if !sized && (← layoutOf? t.ty).isNone then
    failIncompleteObject name pos
  let align ← objectAlign t s a pos incompleteAt
  if s.storage == some .static then
    return ← declBlockStatic s a t decl init pre name pos sized incompleteAt align
  declAutomatic s a t init pre name pos sized incompleteAt align asmReg bstmts

/-- The assembler name of a declarator as written (`declOne`). -/
@[noinline] partial def keepAsmLabel (ml : Syntax.Loc) (lit : StrLit) : ElabM Unit :=
  keepWritten (.text "asm" 0 (strLitText lit) ml.pos (.ofPair ml.first ml.last))

/-- Outside a function definition, the declarator named `n` owns the
symbols generated in it (`declOne`). -/
@[noinline] partial def noteDeclOwner (n : String) (hasInit : Bool) : ElabM Unit :=
  modify fun st =>
    if st.declOwnerFirst then { st with declOwnerFirst := false }
    else let (o, st) := st.owner n hasInit; { st with declOwner := some o }

/-- The attributes of a declarator `d` (`declOne`): those of the specifiers
`s`, those before the declarator (`la`), the declarator's and those after it
(`attrs0`), merged in GCC's order, and the declarator's type with their
`mode` and `may_alias`. -/
@[noinline] partial def declAttrs (H : Hooks) (s : Specs) (la : AttrInfo) (attrs0 : Array Syntax.Attribute)
    (d : Declared) (lpos : SrcPos) : ElabM (Declared × AttrInfo) := do
  -- (Without attributes, what follows gives none and leaves the type as it
  -- is: no `mode`, no `may_alias`.)
  if attrs0.isEmpty && la.isEmpty && s.attrs.isEmpty && d.attrs.isEmpty then return (d, {})
  -- `common` and `nocommon`: GCC takes the declarator's and those after
  -- it first, then those before the declarator, then the specifiers'; the
  -- first wins, and a later conflicting one is ignored with a warning.
  let before := ((s.attrs.merge la).merge d.attrs).noreturns.size
  let a0 ← processAttrs H .decl attrs0
    { ((s.attrs.merge la).merge d.attrs) with common := d.attrs.common, modes := #[] }
  -- The `noreturn` attributes and those conflicting with it, in the order
  -- GCC 14 applies them (the first of conflicting ones wins): the
  -- declarator's (`Declared.addNoreturns`), those after it, those before
  -- it, then the specifiers' (`elabSpecs`).
  let a0 := { a0 with noreturns := d.attrs.noreturns ++
    a0.noreturns.extract before a0.noreturns.size ++ la.noreturns ++ s.attrs.noreturns }
  let mut common := a0.common
  for c in [la.common, s.attrs.common] do
    match common, c with
    | some x, some y =>
      if x != y then
        let nm (b : Bool) := if b then "common" else "nocommon"
        warn lpos "attr.ignored" s!"ignoring attribute '{nm y}' because it conflicts with attribute '{nm x}'"
    | none, some y => common := some y
    | _, _ => pure ()
  let a := { a0 with common }
  -- The alignment of a typedef: GCC applies the declarator's attributes and
  -- those after it in order, then those before the declarator (`lead`),
  -- then the specifiers' (so the first of these with an `aligned` wins).
  let a := { a with lastAligned := s.attrs.lastAligned <|> la.lastAligned <|> a.lastAligned }
  let d := { d with type := ← applyMode d.type (declModes s.attrs d.attrs a0 la) }
  let d := { d with type := ← applyMayAlias d.type (declMayAlias s.attrs d.attrs a0 la) }
  return (d, a)

/-- The declarator is a use of a deprecated typedef name or tag in the
specifiers, unless the declaration is deprecated itself by an attribute
among the specifiers, before the declarator or after it (GCC 14; not by a
C23 one after the identifier). What it declares is deprecated from where
its name is bound (`State.pendingDeprecation`). -/
@[noinline] partial def declDeprecation (s : Specs) (la : AttrInfo) (attrs0 : Array Syntax.Attribute)
    (name : String) (pos : SrcPos) (a : AttrInfo) : ElabM Unit := do
  let isDeprecatedAttr (x : Syntax.Attribute) : Bool :=
    let .mk _ ns n _ std := x
    normAttrName n == "deprecated" && (!std || ns.isNone || ns == some "gnu" || ns == some "__gnu__")
  if s.attrs.deprecated.isNone && la.deprecated.isNone && !attrs0.any isDeprecatedAttr then
    warnSpecDeprecated s pos
  modify (·.setPendingDeprecation (some (name, pos, a.deprecated.map (·.1))))

/-- The checks of a declarator's attributes that do not depend on what it
declares (`declOne`). -/
@[noinline] partial def declChecks (s : Specs) (a : AttrInfo) (d : Declared) (pos : SrcPos) : ElabM Unit := do
  -- `common` and `nocommon` apply to objects only (GCC warns, and ignores
  -- them, on a typedef or a function).
  if let some c := a.common then
    if s.storage == some .typedef || d.type.ty matches .function _ then
      warn pos "attr.ignored" s!"'{if c then "common" else "nocommon"}' attribute ignored"
  -- C11 6.7.6.3p3: an identifier list only in a function definition.
  if let some ns := d.krNames then
    if !ns.isEmpty then
      error pos "decl.identifier-list" "parameter names (without types) in a function declaration"
  if let some tp := a.transparentUnion then
    if s.storage != some .typedef then
      fail tp "unsupported.attribute" "attribute 'transparent_union' is only supported on a union definition or a typedef (GCC ignores it here)"

/-- A typedef declarator (`declOne`). -/
@[noinline] partial def declTypedef (s : Specs) (a : AttrInfo) (d : Declared) (db : Array (String × AExpr × SrcPos))
    (init : Option Initializer) (name : String) (pos : SrcPos) (l : Syntax.Loc) (shared : Bool) :
    ElabM (Array TypedSource.Stmt) := do
  if init.isSome then fail pos "decl.typedef-init" s!"typedef '{name}' is initialized"
  -- GCC: "section attribute not allowed for" a typedef (#140).
  if a.sectionName.isSome then
    error pos "attr.section-not-allowed" s!"section attribute not allowed for '{name}'"
  if s.isInline || s.noreturn then
    error pos "decl.typedef-specifier" "function specifier in a typedef"
  if s.alignas.isSome then error pos "decl.typedef-alignas" "_Alignas in a typedef"
  let mut d := d
  if let some al := a.lastAligned then
    -- GCC gives the typedef'd type the alignment without changing its
    -- size (the last `aligned` wins, and it may lower the alignment of
    -- an aligned typedef's type to the type's own). The type records it
    -- as `Quals.align` (docs/AST.md, *Aligned types*). An anonymous
    -- structure or union that only this declarator names (glibc's
    -- `__pthread_unwind_buf_t`, defined in this declaration) gets the
    -- alignment itself instead, as before `Quals.align`.
    let some natural := (← layoutOf? d.type.ty).map (·.align)
      | fail pos "unsupported.attribute" "attribute 'aligned' on a typedef of an incomplete or variably modified type is not supported"
    if al < natural then
      fail pos "unsupported.attribute"
        s!"attribute 'aligned' on a typedef lowering the alignment of '{← showType d.type}' to {al} is not supported"
    let legacy ← match d.type.ty with
      | .composite id =>
        let c ← getComposite id
        if !shared && c.tag.isNone && c.complete && d.type.quals.align == 0 then
          if al > c.align then setComposite id { c with align := al }
          pure true
        else pure false
      | _ => pure false
    if !legacy then
      d := { d with type := d.type.withAlign (if al == natural then 0 else al) }
  if let some tp := a.transparentUnion then
    -- GCC makes the typedef's type a copy of the union that is
    -- transparent. For an untagged union that the declaration defines
    -- and that only this declarator names (glibc's `__SOCKADDR_ARG`),
    -- that is the union itself, which is made transparent; any other
    -- union keeps its type, which the copy is incompatible with, and is
    -- not supported.
    match d.type.ty with
    | .composite id =>
      let c ← getComposite id
      if shared || c.tag.isSome || !c.complete then
        fail tp "unsupported.attribute"
          "attribute 'transparent_union' on a typedef is only supported for an untagged union that the declaration defines, with no other declarator"
      if !c.isUnion then
        fail tp "unsupported.attribute" "attribute 'transparent_union' on a structure (GCC ignores it there)"
      makeTransparent id tp
    | _ => fail tp "unsupported.attribute" "attribute 'transparent_union' on a typedef of a type that is not a union"
  if s.constexpr then fail pos "decl.constexpr-storage" "'constexpr' used with 'typedef'"
  match ← lookupOrdinaryHere name with
  | some (.typedef old) =>
    -- GCC accepts a redefinition whose type differs only in the
    -- alignments of aligned typedefs (at any depth). The name keeps its
    -- type, with the larger of the two alignments at the top (a plain
    -- redefinition keeps an aligned typedef's alignment; GCC 11).
    -- So does it one that differs only in `may_alias` (at any depth); the
    -- name keeps its first type (GCC 14: after `typedef double D;
    -- typedef double D __attribute__((may_alias));`, `D` is not
    -- `may_alias`, and the other way round it is).
    if !old.dropAlign.dropMayAlias.same d.type.dropAlign.dropMayAlias then
      fail pos "decl.typedef-redefinition" s!"conflicting types for typedef '{name}'"
    if d.type.quals.align > old.quals.align then
      bindOrdinary name (.typedef (old.withAlign d.type.quals.align))
    -- C11 6.7p3 allows the redefinition; C99 6.7p3 does not, and GCC
    -- accepts it in C99 as an extension.
    if !(← c11Ok pos) then
      error pos "dialect.c11-typedef-redefinition"
        s!"ISO C99 does not allow the redefinition of typedef '{name}' (it requires -std=c11, a GNU dialect or '__extension__')"
    -- C11 6.7p3: only a typedef name of a type that is not variably
    -- modified may be redefined.
    if (← isVMM old.ty) then
      fail pos "decl.typedef-redefinition" s!"redefinition of typedef '{name}' of variably modified type"
  | some _ => fail pos "decl.redeclared" s!"'{name}' redeclared as a different kind of symbol"
  | none => bindOrdinary name (.typedef (d.type.withWritten (some name)))
  -- The type as written (the name's type has the name as its spelling,
  -- and a redefinition keeps the first's), with its typedef names (#514).
  keepWritten (.typeName (some name) d.type pos (spanOf l))
  modify fun st => { st with adjustedNames := withAdjusted st.adjustedNames name d.type }
  if d.type.quals.mayAlias then
    -- (Also when a redefinition keeps the name's first type: the name
    -- is then only refused in more `typeof` operands than it need be.)
    modify fun st => { st with mayAliasTypedefs := st.mayAliasTypedefs.insert name }
  -- A variably modified typedef's bounds are evaluated here, once
  -- (6.7.8p3).
  let out ← declBounds db pos
  -- One that sets no bound (`typedef Row Alias;`) leaves no statement,
  -- but its scope begins here all the same: no jump may enter it
  -- (6.8.6.1p1, 6.8.4.2p2; #150).
  if db.all (·.1.isEmpty) && (← getFn).isSome && (← isVMM d.type.ty) then
    pushLive (← freshName "__vm_typedef") false
  -- The declaration as written, in a body (`TypedSource.Stmt.typedef`).
  if (← getFn).isSome then return out.push (.typedef name d.type)
  return out

/-- C11 6.7.6.2p2: an identifier of variably modified type has no
linkage. -/
@[noinline] partial def failVMLinkage (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "decl.vm-linkage" s!"'{name}' has a variably modified type and linkage"

/-- A declarator of a function (`declOne`). -/
@[noinline] partial def declFunctionName (s : Specs) (a : AttrInfo) (d : Declared) (decl : Declarator)
    (init : Option Initializer) (asmLabel : Option StrLit) (name : String) (pos : SrcPos) (ft : FunType) :
    ElabM (Array TypedSource.Stmt) := do
  if (← isVMM d.type.ty) then failVMLinkage name pos
  if s.constexpr then fail pos "decl.constexpr-function" s!"function '{name}' declared constexpr"
  if init.isSome then fail pos "decl.function-init" s!"function '{name}' is initialized like a variable"
  if asmLabel.isSome then asmLabelCheck pos
  let idx ← declareFunction name pos (declTokens decl) ft s a (asmName asmLabel) false d.type.written
    (resultAlign := d.resultAlign)
  -- Declared with a qualified function type (`const FT f;`): the
  -- qualifiers, merged with those of its other declarations
  -- (`FunctionDecl.typeQuals`, #384).
  let q : Quals := { const := d.type.quals.const, volatile := d.type.quals.volatile }
  if !q.isNone then
    let st0 ← get
    if let some f := st0.functions[idx]? then
      let new := f.typeQuals.union q
      -- (A change counts as a table edit, for a probe to tell that it
      -- declared something, `compoundAsList?`.)
      if new != f.typeQuals then
        modify fun st => { st with functions := st.functions.set! idx { f with typeQuals := new },
                                   tableEdits := st.tableEdits + 1 }
  return #[]

/-- The checks of an object's function specifiers and alignment specifier
(`declOne`). -/
@[noinline] partial def objectSpecChecks (s : Specs) (name : String) (pos : SrcPos) : ElabM Unit := do
  if s.isInline || s.noreturn then
    error pos "decl.object-function-specifier" s!"function specifier on variable '{name}'"
  -- No alignment specifier, `_Alignas(0)` included, on a `register`
  -- declaration (C11 6.7.5p2).
  if s.storage == some .register && s.alignas.isSome then
    error pos "decl.alignas-register" s!"alignment specified for 'register' object '{name}'"

@[noinline] partial def failLocalSection (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "attr.section-not-allowed" s!"section attribute cannot be specified for the local variable '{name}'"

@[noinline] partial def failThreadLocalBlock (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "decl.thread-local-block" s!"'_Thread_local' on the block-scope object '{name}', which is neither static nor extern"

@[noinline] partial def failRedefinition (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "decl.redeclared" s!"redefinition of '{name}'"

@[noinline] partial def failVoidObject (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "decl.void-object" s!"variable '{name}' declared void"

@[noinline] partial def failIncompleteObject (name : String) (pos : SrcPos) : ElabM Unit :=
  fail pos "decl.incomplete-object" s!"storage size of '{name}' isn't known"

/-- An object declared at file scope or `extern` (`declOne`). -/
@[noinline] partial def declLinkedObject (H : Hooks) (s : Specs) (a : AttrInfo) (d : Declared) (decl : Declarator)
    (init : Option Initializer) (pre : Option AExpr) (asmLabel : Option StrLit) (name : String) (pos : SrcPos)
    (file : Bool) : ElabM (Array TypedSource.Stmt) := do
  if file && s.storage == some .register && asmLabel.isSome then
    failUnsupported pos .registerVariable "unsupported.global-register" s!"the global register variable '{name}' is not supported (GCC manual, Global Register Variables)"
  if (← isVMM d.type.ty) then failVMLinkage name pos
  if asmLabel.isSome then asmLabelCheck pos
  let idx ← declareObject H name pos (declTokens decl) d.type s a (asmName asmLabel) init
  if let some i := init then
    if file then
      let g := (← get).globals[idx]!
      let (t, oi) ← elabStaticInitSized g.type i pos pre (flexOK := true)
      let align ← if sameQualType t g.type then pure g.align else pure (max g.align (← objectAlign t s a pos (incompleteAt := true)))
      let ro := isReadOnlyObject (← get) t
      modify fun st => { st with globals := st.globals.modify idx ({ · with type := t, align, readOnly := ro }),
                                 typedInits := st.typedInits.insert idx oi }
      -- Completed in this scope too, after its initialiser
      -- (`Scope.linkedTypes`).
      if let some v ← visibleLinkedType? name (.global idx) then
        let st ← get
        -- (The object's own type, as such, when the declaration gave the
        -- object its type here.)
        setLinkedType name (.global idx)
          (if sameQualType v g.type || !compatibleQual st v t then t else compositeQual st v t)
  return #[]

/-- The register of a block-scope object declared with an assembler name
`lit` (GCC manual, *Local Register Variables*). GCC ignores the label, with
a warning, on an automatic object not declared `register`, and makes it
the symbol of a static one. -/
@[noinline] partial def localAsmRegister (s : Specs) (a : AttrInfo) (d : Declared) (name : String) (pos : SrcPos)
    (lit : StrLit) : ElabM (Option String) := do
  if s.storage != some .register then
    failAsmLabel pos "unsupported.asm-label" s!"assembler name on the block-scope object '{name}', which is not declared 'register' (an explicit register variable)"
  -- Rejected by the profile, it is elaborated as a plain `register`
  -- object, without its register (whose checks would only add
  -- errors).
  if ← rejects .registerVariable then
    profileError pos .registerVariable
    pure none
  else
    let label ← asmText pos "the register name of an explicit register variable" lit
    pure (some (← regVarRegister s a name pos d.type label))

/-- A block-scope `static` object of variably modified type (`declOne`). -/
@[noinline] partial def declStaticVM (s : Specs) (a : AttrInfo) (d : Declared) (decl : Declarator)
    (db : Array (String × AExpr × SrcPos)) (init : Option Initializer) (pre : Option AExpr)
    (name : String) (pos : SrcPos) : ElabM (Array TypedSource.Stmt) := do
  if d.type.ty.isVLA then
    fail pos "decl.vla-static" s!"storage size of '{name}' isn't constant"
  -- A static object of variably modified type, such as a pointer to a
  -- variable length array (6.7.6.2p2 allows it in a block): its bounds
  -- are set each time the declaration is reached; the lifted global has
  -- a type without them, compatible with every value they take: the
  -- variable length arrays incomplete (`staticVMType?`), or where that
  -- is no type (`int (*)[n][m]`) of unspecified size, `[*]`.
  let gt := (staticVMType? d.type.ty).getD (eraseBoundsT d.type.ty)
  staticVMObject s a name pos (declTokens decl) d.type gt db init pre

/-- A variable length array object (6.7.6.2p4), allocated when the
declaration is reached (6.2.4p7). It has no initialiser (6.7.9p3). -/
@[noinline] partial def declVLAObject (s : Specs) (a : AttrInfo) (d : Declared)
    (db : Array (String × AExpr × SrcPos)) (init : Option Initializer) (name : String) (pos : SrcPos) :
    ElabM (Array TypedSource.Stmt) := do
  if init.isSome then
    fail pos "init.vla" s!"variable-sized object '{name}' may not be initialized"
  let t := d.type
  let bstmts ← declBounds db pos
  let elemSize ← vlaElemSize t pos
  let align ← objectAlign t s a pos
  let un ← uniqueLocal name
  let v : Ast.LocalVar :=
    { name := un, source := name, type := t, align, explicitAlign := explicitAlignOf s a, loc := pos,
      notRegisterable := s.alignas.isSome }
  -- (Not in its block's list: `vlaAlloc` and `vlaFree` manage it.)
  let d ← addLocal v (inBlock := false)
  if s.storage == some .register then
    modifyFn fun c => { c with registers := c.registers.insert un }
  bindOrdinary name (.local un t)
  pushLive un true
  return (bstmts.push (.declare d)).push (.vlaObject un t elemSize align pos)

/-- A block-scope static object, lifted to a global with a fresh name
(`declOne`). -/
@[noinline] partial def declBlockStatic (s : Specs) (a : AttrInfo) (t : QualType) (decl : Declarator)
    (init : Option Initializer) (pre : Option AExpr) (name : String) (pos : SrcPos) (sized incompleteAt : Bool)
    (align : Nat) : ElabM (Array TypedSource.Stmt) := do
  let sym ← freshOwned name
  let dl ← declaredAt (declTokens decl) <| withAlignSpecs
    { loc := pos, scope := .block, status := .definition, storage := .static, spelling := .ofObject t } s a
  let idx := (← get).globals.size
  let g : Ast.GlobalVar :=
    { name, symbol := sym, type := t, linkage := .none, status := .definition,
      threadLocal := s.threadLocal, tlsModel := a.tlsModel, align, explicitAlign := explicitAlignOf s a,
      attrs := symbolAttrs a, loc := pos, declLocs := #[dl] }
  modify fun st => { st with globals := st.globals.push g }
  addSymbol sym (.global idx)
  bindOrdinary name (.global idx)
  -- Without an initialiser, it is zero.
  let (t, oi) ← match init with
    | some i => elabStaticInitSized t i pos pre (flexOK := true)
    | none => pure (t, { init := .none })
  let align ← if sized then objectAlign t s a pos incompleteAt else pure align
  let ro := isReadOnlyObject (← get) t
  modify fun st => { st with globals := st.globals.modify idx ({ · with type := t, align, readOnly := ro }),
                             typedInits := st.typedInits.insert idx oi }
  return #[]

/-- An automatic object (`declOne`). Its scope begins at the end of its
declarator, so the initialiser can refer to it (6.2.1p7). -/
@[noinline] partial def declAutomatic (s : Specs) (a : AttrInfo) (t : QualType) (init : Option Initializer)
    (pre : Option AExpr) (name : String) (pos : SrcPos) (sized incompleteAt : Bool) (align : Nat)
    (asmReg : Option String) (bstmts : Array TypedSource.Stmt) : ElabM (Array TypedSource.Stmt) := do
  let un ← uniqueLocal name
  -- An alignment specifier, `_Alignas(0)` included, makes it an object
  -- that could not be declared `register` (C17 6.7.5p2).
  let d ← addLocal { name := un, source := name, type := t, align, explicitAlign := explicitAlignOf s a, loc := pos,
                     asmRegister := asmReg, notRegisterable := s.alignas.isSome }
  let vm ← isVMM t.ty
  if s.storage == some .register then
    modifyFn fun c => { c with registers := c.registers.insert un }
  if let some r := asmReg then
    modifyFn fun c => { c with asmRegs := c.asmRegs.insert un r }
  bindOrdinary name (.local un t)
  -- The scope of a variably modified object begins here, for the jump
  -- rules (6.8.6.1p1), whether or not its declarator set bounds.
  -- (Lowering gives its `vmDecl`, `TypedSource.declareAst`, from
  -- `LocalDecl.vmScope`.)
  if vm then pushLive un false
  -- The declaration point (6.8p3): reaching it initialises the object, or,
  -- without an initialiser, makes its value indeterminate (6.7.9p10), so
  -- it is an `init` statement either way, with no steps for the latter.
  match init with
  | none => return (bstmts.push (.declare { d with vmScope := vm })).push (.init un #[])
  | some i =>
    let (tree, w, m) ← elabInitializerW ((unboundedFor? t i).getD t) i pre
    let (t, d) ← if !sized then pure (t, d) else do
      let t ← completeArrayTo t tree.arrayLength pos
      let d ← completeLocal d t (← objectAlign t s a pos incompleteAt)
      bindOrdinary name (.local un t)
      pure (t, d)
    -- Each value is evaluated at its own step, in step order, one that
    -- names the object included (docs/AST.md, *Initialisers*).
    return (bstmts.push (.declare { d with vmScope := vm })).push (.initObject un t (← autoInit pos t tree w m))

/-- A block-scope static object of variably modified type `t`: a global of
type `gt` (`staticVMType?`), referred to with type `t` (`FnCtx.staticViews`),
whose bounds `db` are set when the declaration is reached. Its tokens
are `dt`. -/
partial def staticVMObject (s : Specs) (a : AttrInfo) (name : String) (pos : SrcPos) (dt : DeclTokens) (t : QualType)
    (gt : CType) (db : Array (String × AExpr × SrcPos)) (init : Option Initializer)
    (pre : Option AExpr) : ElabM (Array TypedSource.Stmt) := do
  let bstmts ← declBounds db pos
  let gq : QualType := .mk gt t.quals none
  let some lay ← layoutOf? gt | fail pos "internal.vla" "no layout for a static pointer"
  let align ← objectAlign gq s a pos
  let sym ← freshOwned name
  let dl ← declaredAt dt <| withAlignSpecs
    { loc := pos, scope := .block, status := .definition, storage := .static, spelling := .ofObject t } s a
  let idx := (← get).globals.size
  let g : Ast.GlobalVar :=
    { name, symbol := sym, type := gq, linkage := .none, status := .definition,
      threadLocal := s.threadLocal, tlsModel := a.tlsModel, align, explicitAlign := explicitAlignOf s a,
        attrs := symbolAttrs a, loc := pos, declLocs := #[dl] }
  modify fun st => { st with globals := st.globals.push g }
  addSymbol sym (.global idx)
  bindOrdinary name (.global idx)
  modifyFn fun c => { c with staticViews := c.staticViews.insert idx t }
  -- Without an initialiser, it is zero.
  let oi ← match init with
    | some i => elabStaticInit gq i pre
    | none => pure { init := .none }
  let ro := isReadOnlyObject (← get) gq
  modify fun st => { st with globals := st.globals.modify idx ({ · with readOnly := ro }),
                             typedInits := st.typedInits.insert idx oi }
  -- The scope of the identifier begins here, for the jump rules.
  pushLive (linkKey false idx) false
  return bstmts.push (.vmStatic (linkKey false idx) t)

/-- The type of an object declared with GCC's `__auto_type`: that of its
initialiser after lvalue conversion and decay, which drops qualifiers and
atomicity, with the declaration's qualifiers and `_Atomic` (GCC manual,
*Typeof*). The declarator is a plain identifier. The initialiser is
elaborated once, here, before the declared name is in scope; the converted
value is returned for the declaration to use. -/
partial def autoTypeOf (s : Specs) (decl : Declarator) (d : Declared) (init : Option Initializer)
    (pos : SrcPos) : ElabM (Declared × Option AExpr) := do
  let .mk ptrs dd := decl
  if !ptrs.isEmpty || !(dd matches .name ..) then
    fail pos "decl.auto-type" "'__auto_type' requires a plain identifier as declarator"
  if s.storage == some .typedef then fail pos "decl.auto-type" "'__auto_type' in a typedef"
  let some (.expr e) := init
    | fail pos "decl.auto-type" "'__auto_type' requires an initialized data declaration"
  let x ← elabRaw e
  if isBitFieldOperand x then fail pos "decl.auto-type" "'__auto_type' used with a bit-field initializer"
  let v ← lvalueConv x
  bitFieldTypeCheck pos v "the initializer of __auto_type"
  let t ← operandType v
  if t.ty.isVoid then fail pos "decl.void-object" "variable declared void"
  let base := t.unqual.withWritten t.written
  -- GCC keeps `may_alias` (`__auto_type v = d;` for `D d`; `operandMayAlias`).
  let base := if ← operandMayAlias x pos "__auto_type" then base.withQuals { mayAlias := true } else base
  let base ← match s.autoAtomic with
    | some l =>
      -- (The inferred type, which the qualifier makes atomic, as
      -- `elabSpecs` keeps it: `TypedSource.WrittenPart.atomicBase`, #518.)
      keepWritten (.atomicBase base l.pos (.ofPair l.first l.last))
      makeAtomic base l.pos
    | none => pure base
  let ty ← qualifyShared base s.autoQuals
  let ty ← if s.autoAtomic.isSome || !s.autoQuals.isNone then atomicVariant ty true pos else pure ty
  checkRestrict ty pos
  return ({ d with type := ty }, some v)

/-- The scalar initialisers of `t` with their member paths, reversed
(`FnCtx.freeConstants`). -/
partial def freeConstantLeaves (t : ITree) (p : List Nat := []) : Array (List Nat × AExpr) :=
  match t with
  | .expr e _ _ => #[(p.reverse, e)]
  | .struct ms => Id.run do
    let mut out := #[]
    for h : i in [0:ms.size] do out := out ++ freeConstantLeaves ms[i] (i :: p)
    return out
  | .uni i m => freeConstantLeaves m (i :: p)
  | _ => #[]

/-- An object declared `constexpr` (C23 6.7.1): `const`, initialised by
constant expressions that its member types represent exactly, and usable as
a named constant. At file scope it has internal linkage; at block scope it
is automatic unless also `static`. -/
partial def constexprObject (s : Specs) (t0 : QualType) (a : AttrInfo) (name : String)
    (pos : SrcPos) (dt : DeclTokens) (asmLabel : Option String) (init : Option Initializer)
    (pre : Option AExpr := none) : ElabM (Array TypedSource.Stmt) := do
  let H := hooks ()
  if asmLabel.isSome then
    failAsmLabel pos "unsupported.asm-label" s!"assembler name on the constexpr object '{name}'"
  let some i := init
    | fail pos "decl.constexpr-uninitialized" s!"constexpr object '{name}' is not initialized"
  -- An underspecified declaration may not redeclare (C23 6.7.1p12).
  if (← lookupOrdinaryHere name).isSome then
    fail pos "decl.constexpr-redeclared" s!"constexpr object '{name}' is already declared in this scope"
  -- An array of unknown size that a braced list completes: the list is
  -- typed once (`unboundedFor?`). The name is not in scope there (C23
  -- 6.2.1p7).
  let incompleteAt := !(← isComplete t0.ty)
  let sized := (unboundedFor? t0 i).isSome
  let t ← if sized then pure t0 else completeFromInit H t0 init pos
  if t.ty.isVoid then fail pos "decl.void-object" s!"variable '{name}' declared void"
  -- No part of it is variably modified (C23 6.7.1). As GCC does, the
  -- declaration is still typed, its scope beginning below, so that a jump
  -- into it is diagnosed too.
  let vm ← isVMM t.ty
  if vm then
    error pos "decl.constexpr-variably-modified" s!"constexpr object '{name}' has variably modified type"
  if hasForbiddenConstexprQual (← get) t then
    fail pos "decl.constexpr-qualifier" s!"invalid qualifiers for constexpr object '{name}'"
  let t ← qualifyShared t { const := true }
  if !sized && (← layoutOf? t.ty).isNone then
    fail pos "decl.incomplete-object" s!"storage size of '{name}' isn't known"
  let a ← tlsModelCheck s a pos
  -- (No tag is declared in it: C23 6.7.1p12, 6.7.2.3; GCC rejects them
  -- all, in statement expressions too; `structSpec`, `enumSpec`.)
  let saved := (← get).inConstexprInit
  modify fun s => { s with inConstexprInit := true }
  let (tree, w, m) ← try elabInitializerW ((unboundedFor? t i).getD t) i pre
    finally modify fun s => { s with inConstexprInit := saved }
  let t ← if sized then completeArrayTo t tree.arrayLength pos else pure t
  let align ← objectAlign t s a pos incompleteAt
  let st ← get
  if denseTooLarge st t tree then
    fail pos "unsupported.init-size" s!"an initialized array of more than {maxInitElements} elements is not supported"
  let (ti, free) ← match (staticTyped st t tree).run (#[], none) with
    | .ok (ti, overflows, free) =>
      -- The value checks come first: an overflow in an integer member is an
      -- error, not the warning of an ordinary static initialiser.
      if let some (p, msg) := constexprProblem st t none tree then fail p "decl.constexpr-value" msg
      for p in overflows do warn p "const.overflow" "integer overflow in constant expression"
      pure (ti, free)
    | .error (p, id, msg) =>
      fail p (if id == "init.not-constant" then "decl.constexpr-not-constant" else id) msg
  -- Its value, which named constants read (as lowering makes it).
  let si := ti.dense st.staticCtx t
  let file ← atFileScope
  if file || s.storage == some .static then
    let sym ← if file then pure name else freshOwned name
    let dl ← declaredAt dt <| withAlignSpecs
      { loc := pos, scope := if file then .file else .block, status := .definition,
        storage := declStorage s, spelling := .ofObject t } s a
    let idx := (← get).globals.size
    let g : Ast.GlobalVar :=
      { name, symbol := sym, type := t, linkage := if file then .internal else .none,
        status := .definition, threadLocal := false, tlsModel := a.tlsModel, align,
        explicitAlign := explicitAlignOf s a,
        attrs := symbolAttrs a, loc := pos, readOnly := true, declLocs := #[dl] }
    modify fun st => { st with globals := st.globals.push g, constants := st.constants.insert (linkKey false idx) si,
                               typedInits := st.typedInits.insert idx { init := staticWrittenOf m tree ti w, freeFloat := free } }
    if file then
      modify fun st =>
        let st := st.noteLinked name
        { st with linked := st.linked.insert name (.global idx) }
    bindOrdinary name (.global idx)
    return #[]
  let un ← uniqueLocal name
  let d ← addLocal { name := un, source := name, type := t, align, explicitAlign := explicitAlignOf s a,
                     loc := pos, notRegisterable := s.alignas.isSome }
  if s.storage == some .register then
    modifyFn fun c => { c with registers := c.registers.insert un }
  modifyFn fun c => { c with constants := c.constants.insert un si }
  if free.isSome then
    modifyFn fun c => { c with freeConstants := c.freeConstants.insert un (freeConstantLeaves tree) }
  bindOrdinary name (.local un t)
  -- (As `autoObject`: the jump rules, 6.8.6.1p1.)
  if vm then pushLive un false
  return #[.declare { d with vmScope := vm }, .initObject un t (← autoInit pos t tree w m)]

-- Statements

partial def pushBlock : ElabM Unit := modifyFn fun c =>
  { c with blocks := c.blocks.push #[], scopeIds := c.scopeIds.push c.nextScope, nextScope := c.nextScope + 1 }

/-- Close the innermost scope, whose statements are `ss`, keeping the
objects `keep` (by name: the hidden bounds of a statement expression's
value, read after it) in the enclosing one. Returns its number
(`TypedSource.Stmt.block`), whether it has objects, and its statements,
with a `declare` for each object made in code typing dropped
(`declareDropped`) that `ss` and the value `v` do not hold. -/
partial def closeScope (keep : List String) (ss : Array TypedSource.Stmt) (v : Option AExpr := none) :
    ElabM (Nat × Bool × Array TypedSource.Stmt) := do
  -- Take what is needed before popping, so that the context is not shared
  -- while it is modified (sharing would copy it).
  let some c ← getFn | return (0, false, ss)
  let id := c.scopeIds.back?.getD 0
  let decls := c.blocks.back?.getD #[]
  let ds := c.dropped.getD id #[]
  -- The objects declared here are no longer pending (`droppedIdx`): when
  -- this scope is in code typing drops too (`sizeof (({ sizeof ((int){n});
  -- }))`), dropping it declares them again, at the body's end, as the
  -- objects declared in it (#509).
  modifyFn fun c => { c with blocks := c.blocks.pop, scopeIds := c.scopeIds.pop,
                             dropped := if ds.isEmpty then c.dropped else c.dropped.erase id,
                             droppedIdx := ds.foldl (fun s d => s.erase d.index) c.droppedIdx }
  -- An object of variably modified type that typing dropped (`sizeof
  -- ((int (*)[n]){0})`, `sizeof (int (*)[!!(int (*)[n]){0} + 1])`) is in
  -- the function's list only (`LocalDecl.inBlock`), as an object of a
  -- dropped scope is: its bounds are never set, and a block that listed it
  -- would begin the scope of a variably modified identifier, which a jump
  -- into the block (a `case` label) must not pass (C11 6.8.6.1p1), nor
  -- would `--emit=c` declare it without reading its unset bounds (#509).
  let dds := (droppedDeclares ds ss v).map fun st => match st with
    | .declare d => if (TypedSource.typeBounds d.var.type.ty).isEmpty then st else .declare { d with inBlock := false }
    | st => st
  let vmIdx := dds.filterMap fun st => match st with
    | .declare d => if d.inBlock then none else some d.index
    | _ => none
  if !vmIdx.isEmpty then
    modifyFn fun c => { c with owners := vmIdx.foldl (fun o i => if i < o.size then o.set! i 0 else o) c.owners }
  let decls := decls.filter fun x => !vmIdx.contains x.index
  let ss := ss ++ dds
  if !keep.isEmpty then
    let kept := decls.filter (keep.contains ·.name)
    if !kept.isEmpty then
      modifyFn fun c =>
        let p := c.scopeIds.back?.getD 0
        { c with blocks := if c.blocks.isEmpty then c.blocks else c.blocks.modify (c.blocks.size - 1) (· ++ kept),
                 owners := kept.foldl (fun o d => o.set! d.index p) c.owners }
  return (id, !decls.isEmpty, ss)

/-- Drop the innermost scope (on an error). -/
partial def popBlock : ElabM Unit :=
  modifyFn fun c => { c with blocks := c.blocks.pop, scopeIds := c.scopeIds.pop }

/-- Run `x` as a block of its own (C11 6.8.2p2, 6.8.4p3, 6.8.5p5): a new
scope, and the lifetime of any compound literal in it. -/
partial def asBlock (x : ElabM TypedSource.Stmt) : ElabM TypedSource.Stmt := do
  withScope .block do
    pushBlock
    let r ← tryCatch x fun e => do popBlock; throw e
    let (id, has, ss) ← closeScope [] #[r]
    return if has then .block id ss else r

/-- The items of a compound statement. `leading`: the items start the
compound statement, so that its pragmas before the first declaration or
statement are at its start (`PragmaPlace.blockStart`). -/
partial def blockItems (items : Array BlockItem) (leading : Bool := true) : ElabM (Array TypedSource.Stmt) := do
  let mut out := #[]
  let mut leading := leading
  for it in items do
    -- The pragmas inside an item (among the members of a structure it
    -- defines, in a declaration or a type name) that no block inside it
    -- took are statements before it.
    let n := (← get).pragmas.size
    match it with
    | .stmt (.pragma l text) =>
      elabPragma l.pos text (if leading then .blockStart else .other)
      out := out.push (.pragma { text, loc := l.pos })
    | .stmt s =>
      leading := false
      let st ← elabStmt s
      out := (out ++ (← takePragmasSince n).map TypedSource.Stmt.pragma).push st
    | .decl d =>
      leading := false
      let ss := (← recovering (elabDeclaration d) (pure #[])).map (fillTop (spanOf d.loc))
      out := out ++ (← takePragmasSince n).map .pragma ++ ss
  return out

/-- Run `x`, the elaboration of a compound statement's items, restoring
the state of the floating-point environment's pragmas after it (C11
7.6.1p2: a pragma at the start of a compound statement lasts to its end).
The result is marked with `markR` (`TFenv.mark`) when the compound
statement's state is on and the enclosing one's is off, and made to begin
with `TFenv.offSentinel` by `offR` in the opposite case. -/
partial def withFenvScope (x : ElabM α) (markR offR : α → α) : ElabM α := do
  let s0 ← get
  let (on0, rn0) := (s0.fenvOn, s0.fenvRoundNearest)
  let restore : ElabM Unit := modify fun s => { s with fenvOn := on0, fenvRoundNearest := rn0 }
  let r ← tryCatch x fun e => do restore; throw e
  let on := (← get).fenvOn
  restore
  if on && !on0 then return markR r
  if on0 && !on then return offR r
  return r

/-- `withFenvScope` for the items of a block. -/
partial def blockScope (x : ElabM (Array TypedSource.Stmt)) : ElabM (Array TypedSource.Stmt) :=
  withFenvScope x TFenv.mark (#[TFenv.offSentinel] ++ ·)

partial def condition (c : Syntax.Expr) : ElabM AExpr := do
  let v ← elabRValue c
  requireScalar v "the controlling expression"
  return v

/-- The arguments of the GNU `assume` attributes among `attrs`, those of a
statement or a label, typed as GCC 14 types them and kept as written
(`keepAttrArgs`, #520), each of them, whatever their number, all in one
scope (with those of GNU `fallthrough`, below). On a null
statement (`onNull`), where the attribute is GCC's, its one argument (any
other number is an error there, `checkStmtAttrs`) must have scalar type, as a controlling
expression must, but is not converted from an array or a function first,
with GCC's messages ("used struct type value where scalar is required"; GCC
14 crashes on a function); elsewhere GCC ignores the attribute after
typing it, with a warning (`ignored`; the parser has warned about those
before a statement other than a null, an expression or a labelled one,
`Syntax.Stmt.attributed`). The standard `[[assume (e)]]` is not GCC's:
its argument is not typed (GCC 14 ignores it with a warning, as it does
every C23 attribute it ignores on a statement, `[[maybe_unused]];`; the
frontend ignores those silently). The arguments of GNU `fallthrough`
(`__attribute__((fallthrough (e)))`; the C23 spellings take none, a
syntax error) are typed and kept the same way, without the scalar check,
wherever the attribute is (GCC 14 types them, an undeclared name is an
error, and warns that the attribute has them, `checkStmtAttrs`, #544).
So are those of every other GNU attribute GCC knows, which it ignores
there, but for an identifier it takes as one (`Syntax.ignoredAttrArgs`:
`__attribute__((hot (missing)));` and `[[gnu::aligned (missing)]];` are
errors, "'missing' undeclared"; `__attribute__((mode (DI)));` and
`__attribute__((foo (missing)));` are not; #548). The indices in `attrs`
of the attributes with an argument in error, and of those with an argument
that is the integer constant 0 (`keepAttrArgsFailing`). -/
partial def assumeArgsFailing (attrs : Array Syntax.Attribute) (onNull ignored : Bool) :
    ElabM (Array Nat × Array Nat) := do
  -- (Nothing to type without attributes, as on almost every statement.)
  if attrs.isEmpty then return (#[], #[])
  let x86 ← targetX86
  let mut xs : Array (String × Nat × ElabM AExpr) := #[]
  -- (The index in `attrs` of the attribute of each of `xs`.)
  let mut owners : Array Nat := #[]
  let mut ignoredAt : Array SrcPos := #[]
  for h : j in [0:attrs.size] do
    let a@(.mk loc ns name args std) := attrs[j]
    let isAssume := normAttrName name == "assume" && (!std || ns == some "gnu" || ns == some "__gnu__")
    if !isAssume then
      for (i, e) in ignoredAttrArgs a x86 do
        xs := xs.push (normAttrName name, i, elabRaw e)
        owners := owners.push j
      continue
    -- (Every argument is typed; another number than one is an error on
    -- a null statement, `checkStmtAttrs`, where one is checked as a
    -- scalar.)
    let .exprs es := args | continue
    let check := onNull && es.size == 1
    for h : i in [0:es.size] do
      xs := xs.push <| ("assume", i, do
        let x ← elabRaw es[i]
        if !check then return x
        let notScalar (m : String) : ElabM AExpr := fail loc.pos "expr.type" m
        let base := match x.ty.ty with
          | .atomic b _ _ => b
          | t => t
        match base with
        | .array .. => notScalar "used array that cannot be converted to pointer where scalar is required"
        | .function _ => notScalar "used function designator where scalar is required (GCC 14 crashes on it)"
        | .void => notScalar "void value not ignored as it ought to be"
        | .composite c =>
          let k := if (← getComposite c).isUnion then "union" else "struct"
          notScalar s!"used {k} type value where scalar is required"
        | _ =>
          let v ← lvalueConv x
          requireScalar v "the argument of 'assume'"
          return v)
      owners := owners.push j
    if ignored then ignoredAt := ignoredAt.push loc.pos
  let (failed, zero) ← if xs.isEmpty then pure (#[], #[]) else keepAttrArgsFailing xs
  for pos in ignoredAt do warn pos "attr.ignored" "attribute 'assume' ignored"
  return (failed.filterMap (owners[·]?), zero.filterMap (owners[·]?))

/-- `assumeArgsFailing`, for the arguments alone. -/
partial def assumeArgs (attrs : Array Syntax.Attribute) (onNull ignored : Bool) : ElabM Unit :=
  discard <| assumeArgsFailing attrs onNull ignored

partial def elabStmt (st : Syntax.Stmt) : ElabM TypedSource.Stmt :=
  recovering (return fillTop (spanOf st.loc) (← stmt st)) (pure .null)

partial def loopBody (body : Syntax.Stmt) : ElabM TypedSource.Stmt := do
  modifyFn fun c => { c with loopDepth := c.loopDepth + 1, breakDepth := c.breakDepth + 1 }
  let restore := modifyFn fun c => { c with loopDepth := c.loopDepth - 1, breakDepth := c.breakDepth - 1 }
  let r ← tryCatch (asBlock (elabStmt body)) fun e => do
    restore
    throw e
  restore
  return r

partial def stmt (st : Syntax.Stmt) : ElabM TypedSource.Stmt := do
  let some c ← getFn | fail default "internal.stmt" "statement outside a function"
  match st with
  | .labeled l name as s =>
    checkStmtAttrs as (label := some name)
    -- (GCC types `assume`'s argument on a label, and ignores it.)
    let (failed, zero) ← assumeArgsFailing as (onNull := false) (ignored := true)
    checkLabelAligned as name failed zero
    if c.labels.contains name then
      error l.pos "stmt.duplicate-label" s!"duplicate label '{name}'"
    modifyFn fun c => { c with labels := c.labels.insert name l.pos, labelStmtExprs := c.labelStmtExprs.insert name c.stmtExprs,
                               labelLives := c.labelLives.insert name c.vmLive }
    return .label name (← elabStmt s)
  | .case l e s =>
    let v ← keptConstInt (hooks ()) .caseLabel e "case label"
    let v ← addCase l.pos v v
    caseLabelAt l.pos
    return .case v v (← elabStmt s)
  | .caseRange l lo hi s =>
    -- The endpoints are converted to the promoted type of the controlling
    -- expression, as a single label's value is (C11 6.8.4.2p5), before the
    -- range is tested for emptiness: for an `unsigned int` controlling
    -- expression, `4294967296UL ... 1` is `0 ... 1`, as in GCC.
    let a ← wrapCase (← keptConstInt (hooks ()) .caseLow lo "case label")
    let b ← wrapCase (← keptConstInt (hooks ()) .caseHigh hi "case label")
    if a > b then
      -- The label is no switch target, but its statement can still be
      -- reached by falling through or through another label.
      if c.switches.isEmpty then
        error l.pos "stmt.case-outside" "case label not within a switch statement"
      caseLabelScope l.pos
      warn l.pos "stmt.empty-range" "empty range specified"
      return ← elabStmt s
    let a' ← addCase l.pos a b
    caseLabelAt l.pos
    return .case a' b (← elabStmt s)
  | .default l s =>
    match c.switches.back? with
    | none => error l.pos "stmt.default-outside" "'default' label not within a switch statement"
    | some sw =>
      if sw.hasDefault then
        error l.pos "stmt.duplicate-default" "multiple default labels in one switch"
      let upd (sw : SwitchCtx) : SwitchCtx := { sw with hasDefault := true }
      modifyFn fun c => { c with switches := c.switches.modify (c.switches.size - 1) upd }
    caseLabelAt l.pos
    return .default (← elabStmt s)
  | .compound l items =>
    -- `c` is read before `pushBlock`, so that it is no longer shared when
    -- the context is modified (sharing would copy its arrays at each block).
    let live := c.vmLive
    withScope .block (block := l.last + 1) do
      pushBlock
      let body ← tryCatch (blockScope (blockItems items)) fun e => do
        popBlock; throw e
      -- The end of the block ends the lifetimes of the variable length
      -- arrays it allocated (6.2.4p7; lowering frees them,
      -- `TypedSource.LowerCtx.freeing`).
      modifyFn fun c => { c with vmLive := live }
      let (id, _, body) ← closeScope [] body
      return .block id body
  | .expr _ as none =>
    checkStmtAttrs as (null := true)
    assumeArgs as (onNull := true) (ignored := false)
    return .null
  | .expr _ as (some e) =>
    checkStmtAttrs as
    assumeArgs as (onNull := false) (ignored := true)
    -- Setting a `__vla_bound` object (in the reserved name space) of the
    -- --emit=c output sets a bound.
    if let some (u, r) ← reservedBoundAssign? e then
      pushLive u false
      return .vlaBound u r none
    return .expr (← elabRValue e)
  | .if _ cnd t e =>
    asBlock do
      let cnd ← condition cnd
      let t ← asBlock (elabStmt t)
      -- (A written `else ;` is `some null`, an omitted one `none`, #527.)
      let e ← match e with
        | some e => some <$> asBlock (elabStmt e)
        | none => pure none
      return .ite cnd t e
  | .switch l e body =>
    asBlock do
      if ← rejects .unstructuredSwitch then
        for p in unstructuredLabels body do profileError p .unstructuredSwitch
      let v ← elabRValue e
      if !v.ty.ty.isInteger then fail l.pos "stmt.switch-type" "switch quantity not an integer"
      let v ← promote v
      let some k := intKindOf? (← get) v.ty.ty | fail l.pos "stmt.switch-type" "switch quantity not an integer"
      modifyFn fun c => { c with switches := c.switches.push { kind := k, stmtExprs := c.stmtExprs, live := c.vmLive },
                                 breakDepth := c.breakDepth + 1 }
      let restore := modifyFn fun c => { c with switches := c.switches.pop, breakDepth := c.breakDepth - 1 }
      let b ← tryCatch (asBlock (elabStmt body)) fun ex => do restore; throw ex
      restore
      return .switch v b
  | .while _ cnd body =>
    asBlock do
      let cnd ← condition cnd
      return .while cnd (← loopBody body)
  | .doWhile _ body cnd =>
    asBlock do
      let b ← loopBody body
      return .doWhile b (← condition cnd)
  | .for l init cnd step body =>
    let live := c.vmLive
    withScope .block (block := l.last + 1) do
      pushBlock
      let r ← tryCatch (do
          let (initStmts, kind) ← match init with
            | .none => pure (#[], Ast.ForInit.none)
            | .expr e => pure (#[TypedSource.Stmt.expr (← elabRValue e)], .expr)
            | .decl d =>
              if let .mk _ specs _ := d then
                if specs.any (fun | .storage _ sc => sc != .auto && sc != .register | _ => false) then
                  error l.pos "stmt.for-decl" "declaration of a non-automatic object in a 'for' loop initial declaration"
              let n := (← get).pragmas.size
              let ss := (← recovering (elabDeclaration d) (pure #[])).map (fillTop (spanOf d.loc))
              -- Pragmas among the members of a structure the declaration
              -- defines are statements before its own.
              let ss := (← takePragmasSince n).map .pragma ++ ss
              -- The objects it declares, by their unique names.
              let mut objs : Array String := #[]
              if let .mk _ _ inits := d then
                for .mk _ _ decl _ _ _ in inits do
                  if let some nm := declaratorName decl then
                    if let some (.local u _) ← lookupOrdinary nm then
                      if !objs.contains u then objs := objs.push u
              -- C11 6.8.5p3: it declares objects (GCC rejects one that
              -- declares only a tag).
              if objs.isEmpty then
                error l.pos "stmt.for-decl" "the 'for' loop initial declaration declares no object"
                pure (ss, .none)
              else pure (ss, .decl objs)
          let cnd ← cnd.mapM condition
          let step ← step.mapM elabRValue
          let b ← loopBody body
          pure (initStmts, TypedSource.Stmt.for cnd step b kind))
        fun e => do popBlock; throw e
      let (initStmts, loop) := r
      modifyFn fun c => { c with vmLive := live }
      -- A loop with a first clause has its block, which holds the clause
      -- (`Ast.ForInit`).
      let (id, has, body) ← closeScope [] (initStmts.push loop)
      if initStmts.isEmpty && !has && init matches .none then return loop
      return .block id body
  | .goto l name =>
    modifyFn fun c => { c with gotos := c.gotos.push (name, l.pos), gotoStmtExprs := c.gotoStmtExprs.push c.stmtExprs,
                               gotoLives := c.gotoLives.push c.vmLive }
    return .goto name
  | .computedGoto l e =>
    -- GNU's computed `goto`: the operand converts to `void *` (GCC
    -- accepts any pointer, and a null pointer constant).
    let t ← elabRValue e
    let t ← if t.ty.ty.isPointer then pure (voidPtr t)
      else if ← isNullPointerConstant t then convertAssign t (.ofType (.pointer (.ofType .void))) "computed goto"
      else fail (exprPos e) "stmt.computed-goto-type" "computed goto must be pointer type"
    modifyFn fun c => { c with computedGotos := c.computedGotos.push l.pos }
    return .computedGoto t
  | .continue l =>
    if c.loopDepth == 0 then fail l.pos "stmt.continue-outside" "continue statement not within a loop"
    -- (Lowering frees the variable length arrays a jump leaves,
    -- `TypedSource.LowerCtx.exit`.)
    return .continue
  | .break l =>
    if c.breakDepth == 0 then fail l.pos "stmt.break-outside" "break statement not within loop or switch"
    return .break
  | .return l e =>
    match e with
    | none =>
      if !c.ret.ty.isVoid then
        error l.pos "stmt.return-no-value" "'return' with no value, in function returning non-void"
      return .ret none
    | some e =>
      let v ← elabRValue e
      if c.ret.ty.isVoid then
        -- An expression of type `void` (`return g();` with `void g(void)`)
        -- is a GNU extension (C11 6.8.6.4p1 makes it a constraint
        -- violation; GCC accepts it, a pedantic error), which lowering
        -- gives as the two statements `e; return;` (the tree keeps the
        -- `return` as written, #527). A value of another type is an error, as GCC's
        -- `-Wreturn-mismatch` makes it from GCC 14.
        if !v.ty.ty.isVoid then
          fail l.pos "stmt.return-value" "'return' with a value, in function returning void"
        if !(← gnuOk l.pos) then
          fail l.pos "stmt.return-value"
            "ISO C forbids 'return' with an expression, in a function returning void (a void expression requires a gnu* dialect)"
        return .ret (some v)
      return .ret (some (← convertAssign v c.ret.unqual "return" (charSign := true) (castWritten := c.ret.written)))
  | .asm a => asmStatement a
  | .pragma l text =>
    pragma l text
    return .pragma { text, loc := l.pos }
  | .withPragma l text s =>
    -- The pragma applies to the statement; it is diagnosed like any other,
    -- and kept before it.
    pragma l text
    let s ← stmt s
    return .seq #[.pragma { text, loc := l.pos }, s]
  | .attributed _ as s =>
    -- Attributes GCC ignores (the parser warned), but for the argument of
    -- `assume`, which it types (#520). The statement keeps its own span.
    assumeArgs as (onNull := false) (ignored := false)
    elabStmt s

/-- An operand of an `asm` statement in a register: a scalar of at most the
target's register size (not `long double`, whose values are unsupported). -/
partial def asmRegType (t : CType) : ElabM Bool := do
  if !t.isScalar || (← unsupportedLongDouble t) then return false
  match typeLayout (← get) t with
  | some l => return l.size ≤ (← target).asm.regOperandSize
  | none => return false

/-- The register of a GCC local explicit register variable `name` of type
`t`, declared `register` with the `asm` label `label` (GCC manual, *Local
Register Variables*): a register of one of the target's classes, by its
canonical name (`AsmTarget.regVarName`), a general register for an integer or
pointer type and an SSE (or SIMD and floating-point) register for `float` and
`double` (`AsmTarget.regVarOK`); the type an integer (not wider than a
register, `asmRegType`), pointer, `float` or `double` type (so not atomic),
not `volatile` (GCC warns that its accesses may be removed), and without an
alignment of its own. -/
partial def regVarRegister (s : Specs) (a : AttrInfo) (name : String) (pos : SrcPos) (t : QualType)
    (label : String) : ElabM String := do
  let tg ← target
  let r ← match tg.asm.regVarName label with
    | .reg r => pure r
    | .unsupported =>
      fail pos "unsupported.asm-register" s!"the register '{label}' of the register variable '{name}' is not supported (for {tg.name})"
    | .invalid => fail pos "asm.register-name" s!"invalid register name '{label}' for the register variable '{name}' (for {tg.name})"
  let ty := t.ty
  let kindOK := match ty with
    | .int _ | .enum _ | .pointer _ | .float .float | .float .double => true
    | _ => false
  if !kindOK || !(← asmRegType ty) then
    fail pos "unsupported.asm-register" s!"the register variable '{name}' has type '{← showType t}': only an integer, pointer, float or double of at most {tg.asm.regOperandSize} bytes is supported"
  if t.quals.volatile then
    fail pos "unsupported.asm-register" s!"the register variable '{name}' is volatile (GCC: optimization may eliminate its reads and writes)"
  if t.quals.const then
    fail pos "unsupported.asm-register" s!"the register variable '{name}' is const (GCC may use its value, not the register, for an asm operand)"
  if (explicitAlignOf s a).isSome || t.quals.align != 0 then
    fail pos "unsupported.asm-register" s!"an alignment on the register variable '{name}' is not supported"
  let float := ty matches .float _
  if !tg.asm.regVarOK float r then
    fail pos "unsupported.asm-register" s!"the register variable '{name}' of type '{← showType t}' in '{label}' is not supported: {if float then "a floating variable must be in a floating-point register" else "an integer or pointer variable must be in a general register"}"
  return r

/-- Whether an operand of type `t` with constraint `c` is in memory although
`c` allows a register: `c` allows memory, and `t` is an aggregate (a
structure, union or array) of a known size other than 1, 2, 4, 8 and 16
bytes. GCC uses memory for such an object (it has no machine mode a
register holds); it may use a register for one of those sizes. -/
partial def asmMemAggregate (c : AsmConstraint) (t : CType) : ElabM Bool := do
  if !c.hasMem then return false
  match t with
  | .composite _ | .array .. =>
    match typeLayout (← get) t with
    | some l => return !([1, 2, 4, 8, 16].contains l.size)
    | none => return false
  | _ => return false

/-- Check that every place of a constraint is one the target has. -/
partial def asmPlacesOnTarget (pos : SrcPos) (text : String) (c : AsmConstraint) : ElabM Unit := do
  let t ← target
  for pl in c.places do
    if let .reg cls := pl then
      if !t.asm.hasClass cls then
        fail pos "asm.constraint" s!"the constraint \"{text}\": '{cls.letter}' is not a register class of {t.name}"

/-- Report a constraint that does not parse. -/
partial def asmConstraintError {α} (pos : SrcPos) (what text : String) : AsmConstraint.ParseError → ElabM α
  | .invalid why => fail pos "asm.constraint" s!"invalid asm {what} constraint \"{text}\": {why}"
  | .unsupported why =>
    fail pos "unsupported.asm-constraint" s!"the asm {what} constraint \"{text}\" is outside the supported subset: {why}"

/-- Reject the machine-specific letters of the constraint `text`, as
written, with `--reject=machine-constraint` (#114; GCC manual, *Machine
Constraints*): `N` (x86-64's unsigned 8-bit immediate, and on AArch64
another, unsupported, constraint) and the target's register classes other
than `r`. -/
partial def asmMachineCheck (pos : SrcPos) (text : String) : ElabM Unit := do
  let t ← target
  let machine (ch : Char) : Bool :=
    ch == 'N' || (ch != 'r' && (AsmReg.ofLetter? ch).any t.asm.hasClass)
  let ls := (text.toList.filter machine).eraseDups
  if !ls.isEmpty then
    let letters := ", ".intercalate (ls.map fun c => "'" ++ c.toString ++ "'")
    profileCheck pos .machineConstraint s!"the constraint \"{text}\": {letters}"

/-- Resolve x86-64's `N` constraint (`AsmTarget.byteImm`), an unsigned
8-bit immediate, in the constraint `text` of an output (`none`) or of input
`n` with operand `e`: it becomes `n` (`AsmConstraint.resolveByteImm`) for
an output, where an immediate is dropped or rejected as for `n`, and for an
input whose operand is an integer constant expression that `N` accepts
(`AsmConstraint.byteImmFits`); otherwise it is dropped, and an input with
no other place is rejected, as GCC rejects it ("impossible constraint"). The
operand is elaborated to find its value, and elaborated again by the
caller. -/
partial def asmByteImm (pos : SrcPos) (text : String) (input : Option (Nat × Syntax.Expr)) :
    ElabM String := do
  let t ← target
  if !t.asm.byteImm then
    -- Already reported by `asmMachineCheck` under `--reject=machine-constraint`.
    if ← rejects .machineConstraint then throw ()
    fail pos "unsupported.asm-constraint" s!"the asm constraint \"{text}\" is outside the supported subset: the constraint letter 'N' (on {t.name})"
  let some (n, e) := input | return AsmConstraint.resolveByteImm text true
  -- Only probed: the operand is elaborated again with its constraint, as
  -- memory without reading it when `N` is dropped. An integer constant is
  -- never an lvalue, and an expression that does not elaborate is not one.
  let s0 ← get
  let x? ← tryCatch (some <$> elabRaw e) fun _ => pure none
  let s1 ← get
  set (s0.withDigestsOf s1)
  let fitsOf (x : AExpr) : Bool :=
    x.cat != .lvalue && x.ty.ty.isInteger && match (evalIntConstExpr s1 x.toAstConst).run false with
    | .ok (v, false) =>
      let w := match x.ty.ty with
        | .int k => 8 * (t.intLayout k).size
        | .enum id => match s1.enums[id]? with
          | some ei => 8 * (t.intLayout ei.compatible).size
          | none => 0
        | _ => 0
      w > 0 && AsmConstraint.byteImmFits w v
    | _ => false
  let fits := (x?.map fitsOf).getD false
  let r := AsmConstraint.resolveByteImm text fits
  if r.isEmpty then
    fail pos "asm.immediate" s!"asm operand {n} has the constraint \"{text}\", an unsigned 8-bit immediate, but is not an integer constant from 0 to 255 (as a signed value of its type)"
  return r

/-- Whether an lvalue designates (part of) an object declared `register`,
whose address cannot be taken. -/
partial def asmInRegister (x : AExpr) : ElabM Bool := do
  match x.node with
  | .stmtExpr _ _ (some v) => if x.cat == .lvalue then asmInRegister v else return false
  | .member b _ _ => asmInRegister b
  | .var (.local n) =>
    match ← getFn with
    | some c => return c.registers.contains n
    | none => return false
  | _ => return false

/-- The explicit register variable (`LocalVar.asmRegister`), with its
register, that an `asm` operand is: an output that is the variable, or an
input that is its value (`AsmPinOperand.var`). -/
partial def asmRegVarOf (x : AExpr) : ElabM (Option (String × String)) := do
  let n? := match x.node with
    | .var (.local n) => some n
    | .conv .lvalue y _ _ _ =>
      match y.node with
      | .var (.local n) => some n
      | _ => none
    | _ => none
  match n?, ← getFn with
  | some n, some c => return (c.asmRegs[n]?).map (n, ·)
  | _, _ => return none

/-- Whether an `asm` operand names an explicit register variable without
being one (`AsmPinOperand.mentions`). -/
partial def asmMentionsRegVar (x : AExpr) : ElabM Bool := do
  if (← asmRegVarOf x).isSome then return false
  match ← getFn with
  | some c => return x.namesLocal (c.asmRegs.contains ·)
  | none => return false

/-- Whether some part of an object type is `const` (an element of an
array, or a member). -/
partial def asmConstWithin (q : Ast.QualType) : ElabM Bool := do
  if q.quals.const then return true
  match q.ty with
  | .array e _ => asmConstWithin e
  | .composite id => hasConstMember id
  | _ => return false

/-- An `asm` operand that may be in memory, `e`, elaborated as `elabRaw`
does: a statement expression (through parentheses and `__extension__`)
whose final expression is a qualified, non-atomic lvalue is that lvalue,
as in GCC 14 (black-box tests: `"+m" (({ v; }))` writes a `volatile int
v`, and a `const` one is a read-only output; `stmtExprKeepsLvalue`). -/
partial def asmOperandRaw (e : Syntax.Expr) : ElabM AExpr := do
  let rec isStmtExpr : Syntax.Expr → Bool
    | .paren _ x | .extension _ x => isStmtExpr x
    | .stmtExpr .. => true
    | _ => false
  if isStmtExpr e then modify fun s => { s with asmStmtExprOperand := true }
  let x ← tryCatch (elabRaw e) fun err => do
    modify fun s => { s with asmStmtExprOperand := false }
    throw err
  modify fun s => { s with asmStmtExprOperand := false }
  return x

/-- Check an operand in memory (`asmMemOperand` of `LeanCFrontend.Check`): an
lvalue designating an object, not a bit-field, not atomic, and not declared
`register`. If its constraint allows only memory (`memOnly`), the operand
takes the address of the object it designates, which then could not have
been declared `register` (`noteAddress`, `LocalVar.notRegisterable`), in an
`asm` evaluated or not (in an unevaluated statement expression too). GCC
rejects such an operand of a `register` object ("address of register
variable requested"), and accepts one whose constraint allows a register,
`"=rm"` of an aggregate too big for one included (which this elaborator
rejects, above). -/
partial def asmMemoryOperand (pos : SrcPos) (what : String) (x : AExpr) (memOnly : Bool) :
    ElabM Unit := do
  erasedVMLvalueUse x what
  if x.cat != .lvalue || x.ty.ty.isFunction then
    fail pos "asm.memory-input" s!"{what} is in memory, but is not directly addressable (not an lvalue)"
  if isBitField x then
    fail pos "asm.bit-field" s!"{what} is a bit-field, which has no address for a memory constraint"
  if x.ty.ty.isAtomic then
    fail pos "unsupported.asm-atomic" s!"{what} is an atomic object"
  if ← asmInRegister x then
    fail pos "expr.register-address" s!"{what} is in memory, but is a register variable, whose address cannot be taken"
  if memOnly then noteAddress pos x false

/-- Whether an expression converts a pointer to an integer (so it may be
an address that GCC folds, `(long)&g + 4`). -/
partial def asmMentionsAddress (e : AExpr) : Bool :=
  match e.node with
  | .conv .pointerToInt _ _ _ _ => true
  | .conv _ x _ _ _ | .unary _ _ x | .logNot x => asmMentionsAddress x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .logAnd a b | .logOr a b | .comma a b =>
    asmMentionsAddress a || asmMentionsAddress b
  -- (As the commas and `vlaBoundExpr`s it lowers to.)
  | .vmTypeName pre x => !pre.any (·.isVlaBound) && asmMentionsAddress x
  | .cond c a b => asmMentionsAddress c || asmMentionsAddress a || asmMentionsAddress b
  | _ => false

/-- Whether a pointer is the address of (a part of) a thread-local object,
plus an offset. -/
partial def asmThreadLocalAddr (s : State) (e : AExpr) : Bool :=
  match e.node with
  | .addrOf x | .conv .arrayDecay x _ _ _ | .conv .pointerToPointer x _ _ _ | .member x _ _ => asmThreadLocalAddr s x
  | .ptrAdd p _ _ _ => asmThreadLocalAddr s p
  | .var (.global sym _) =>
    let idx := if sym.startsWith "\x00g" then (sym.drop 2).toNat?
      else match s.symbols[sym]? with
        | some (.global idx) => some idx
        | _ => none
    ((idx.bind (s.globals[·]?)).map (·.threadLocal)).getD false
  | _ => false

/-- The constant `v` of the operand `x` of an `asm` immediate, which is
kept as written (`TypedSource.ExprNode.folded`, #514). -/
partial def asmFolded (x : AExpr) (v : Int) : AExpr :=
  let c := mkE (.intConst v) x.ty.unqual .rvalue x.loc x.span
  mkE (.folded x c) c.ty c.cat c.loc x.span

/-- The pointer constant `c` that the operand `x` of an `asm` immediate
folds to (its conditions decided, `foldPtrConds`), with `x` kept as
written (`TypedSource.ExprNode.folded`, #514): always, as comparing them
would walk their types as trees (the Codex review). -/
partial def asmFoldedPtr (x c : AExpr) : AExpr :=
  mkE (.folded x c) c.ty c.cat c.loc x.span

/-- The operand `x` (an rvalue) of an immediate-only input `n`: an integer
constant expression, folded; or, on a target with symbolic immediates
(`AsmTarget.symbolicImm`) and when the constraint has `i` (`symbolic`; GCC
rejects an address for `n`), a pointer constant (an address constant, the
address of a static object or function plus an offset, or an
integer-valued pointer: `StaticInit.ptrConst`), or such a constant
converted to an integer of pointer size, `(long)&g`, as a static
initialiser may be (GCC prints the symbol, `%c0` without the `$`). An
address of a thread-local object is not a constant. -/
partial def asmImmediate (pos : SrcPos) (n : Nat) (symbolic : Bool) (x : AExpr) : ElabM AExpr := do
  let s ← get
  let t ← target
  if t.asm.symbolicImm && symbolic then
    if x.ty.ty.isPointer then
      match ptrConst s x with
      | some (.label ..) =>
        fail pos "unsupported.asm-immediate" s!"asm operand {n} has an immediate-only constraint, and is the address of a label"
      | some _ => return asmFoldedPtr x (foldPtrConds s x (keepConds := false))
      | none =>
        if asmThreadLocalAddr s x then
          fail pos "unsupported.asm-immediate" s!"asm operand {n} has an immediate-only constraint, and is the address of a thread-local object (which GCC accepts only without PIE or PIC)"
        fail pos "asm.immediate" s!"asm operand {n} has an immediate-only constraint, but is not a constant (an address constant or an integer-valued pointer constant)"
    if x.ty.ty.isInteger then
      if let .conv .pointerToInt a c _ _ := x.node then
        if (typeLayout s x.ty.ty).map (·.size) == some t.pointer.size then
          if (ptrConst s a).any (!· matches .label ..) then
            return asmFoldedPtr x
              (.mk (.conv .pointerToInt (foldPtrConds s a (keepConds := false)) c false []) x.ty x.cat x.loc x.span)
  if t.asm.symbolicImm && symbolic && x.ty.ty.isInteger && asmMentionsAddress x then
    if let .error (.notConstant ..) := (evalIntConstExpr s x.toAstConst).run false then
      fail pos "unsupported.asm-immediate" s!"asm operand {n} has an immediate-only constraint, and is an integer computed from an address other than its conversion to an integer of pointer size"
  if !x.ty.ty.isInteger then
    fail pos "unsupported.asm-immediate" s!"asm operand {n} has an immediate-only constraint, but is not of integer type{if t.asm.symbolicImm then " or a pointer" else " (symbolic immediates are not supported on " ++ t.name ++ ")"}"
  let v ← constValue x s!"asm operand {n} (an immediate)"
  return asmFolded x v

/-- A GNU `asm` statement (GCC manual, *Extended Asm*), with the constraints
of the documented subset (`LeanCFrontend.Asm`). -/
partial def asmStatement (a : Syntax.AsmStmt) : ElabM TypedSource.Stmt := do
  let .mk l quals tmpl extended outs ins clobs labels := a
  let pos := l.pos
  if quals.contains .goto || !labels.isEmpty then
    fail pos "unsupported.asm-goto" "asm goto is not supported"
  let (template, bytes) ← asmTemplate pos tmpl (← litDiagPos l)
  if !extended then
    return .asm { template, bytes, basic := true, volatile := true, loc := pos } #[] #[]
  let t ← target
  let regSize := t.asm.regOperandSize
  -- Outputs.
  let mut outInfo : Array Ast.AsmOutput := #[]
  let mut outEs : Array AExpr := #[]
  for h : k in [0:outs.size] do
    let .mk ol name ctext e := outs[k]
    let opos := ol.pos
    let text ← asmText opos "an asm constraint" ctext (← litDiagPos ol)
    -- `N` is an immediate, which an output never is (`asmByteImm`).
    let written := text
    asmMachineCheck opos written
    let text ← if text.toList.contains 'N' then asmByteImm opos text none else pure text
    let (mode, c) ← match AsmConstraint.parseOutput text with
      | .ok r => pure r
      | .error e => asmConstraintError opos "output" written e
    asmPlacesOnTarget opos text c
    let x ← asmOperandRaw e
    -- A write-only aggregate that no register can hold (`asmMemAggregate`)
    -- is in memory even where the constraint allows a register. (GCC
    -- rejects a read-write one through a pointer, `"+rm"(*p)`, and accepts
    -- one that is a named object: not supported.)
    let inReg := c.hasReg && !(mode == .write && (← asmMemAggregate c x.ty.ty))
    if inReg then
      checkModifiable x s!"asm output {k}"
    else
      -- In memory only: the object itself, an array or of incomplete type
      -- included.
      erasedVMLvalueUse x s!"asm output {k}"
      if x.cat != .lvalue || x.ty.ty.isFunction then
        fail opos "expr.not-lvalue" s!"lvalue required as asm output {k}"
      if ← asmConstWithin x.ty then
        fail opos "expr.read-only" s!"asm output {k} is (or has a part that is) read-only"
    if x.ty.ty.isAtomic then
      fail opos "unsupported.asm-atomic" s!"asm output {k} is an atomic object"
    if inReg && !(← asmRegType x.ty.ty) then
      fail opos "unsupported.asm-operand" s!"asm output {k} cannot be in a register: its type is not a scalar of at most {regSize} bytes{if c.hasMem then " (nor, written only, an aggregate whose size is not 1, 2, 4, 8 or 16 bytes, which is in memory)" else ""}"
    if c.hasMem && isBitField x then
      fail opos "asm.bit-field" s!"asm output {k} is a bit-field, which has no address for a memory constraint"
    if !inReg then asmMemoryOperand opos s!"asm output {k}" x (!c.hasReg)
    outInfo := outInfo.push { name, mode, constraint := c,
                              written := if written == c.renderOutput mode then none else some written }
    outEs := outEs.push x
  -- Inputs.
  let mut inInfo : Array Ast.AsmInput := #[]
  let mut inEs : Array AExpr := #[]
  for h : k in [0:ins.size] do
    let .mk il name ctext e := ins[k]
    let ipos := il.pos
    let n := outs.size + k
    let text ← asmText ipos "an asm constraint" ctext (← litDiagPos il)
    let written := text
    asmMachineCheck ipos written
    let text ← if text.toList.contains 'N' then asmByteImm ipos text (some (n, e)) else pure text
    let c ← match AsmConstraint.parseInput text with
      | .ok r => pure r
      | .error e => asmConstraintError ipos "input" written e
    let x ← match c.matching? with
      | some m =>
        match outInfo[m]? with
        | none => fail ipos "asm.matching" s!"the matching constraint of asm operand {n} names operand {m}, which is not an output"
        | some o =>
          if o.mode != .write then
            fail ipos "asm.matching" s!"the matching constraint of asm operand {n} names the read-write ('+') output {m}"
          if !o.constraint.hasReg || !(← asmRegType outEs[m]!.ty.ty) then
            fail ipos "unsupported.asm-matching" s!"the matching constraint of asm operand {n} names output {m}, which is not in a register"
          if inInfo.any (·.constraint.matching? == some m) then
            fail ipos "asm.matching" s!"asm operand {n} and an earlier input both match output {m}"
          let x ← elabRValue e
          if !(← asmRegType x.ty.ty) then
            fail ipos "unsupported.asm-operand" s!"asm operand {n} cannot be in a register: its type is not a scalar of at most {regSize} bytes"
          pure x
      | none =>
        asmPlacesOnTarget ipos text c
        if c.hasMem && !c.hasReg then
          let x ← asmOperandRaw e
          asmMemoryOperand ipos s!"memory input {n}" x true
          pure x
        else
          let raw ← asmOperandRaw e
          if c.hasMem && raw.cat == .lvalue && !raw.ty.ty.isArray && !raw.ty.ty.isFunction &&
              !isBitField raw && !(← asmRegType raw.ty.ty) then
            -- Too big for a register, so in memory (an array would be
            -- passed by its address, in a register).
            if raw.ty.ty.isAtomic then
              fail ipos "unsupported.asm-atomic" s!"asm input {n} is an atomic object"
            if ← asmInRegister raw then
              fail ipos "unsupported.asm-operand" s!"asm operand {n} is a register variable too big for a register"
            pure raw
          else
          let x ← lvalueConv raw
          if !(← asmRegType x.ty.ty) then
            fail ipos "unsupported.asm-operand" s!"asm operand {n} cannot be in a register or an immediate: its type is not a scalar of at most {regSize} bytes"
          if c.hasReg then pure x
          else asmImmediate ipos n (c.places.contains .imm) x
    inInfo := inInfo.push { name, constraint := c,
                            written := if written == c.renderInput then none else some written }
    inEs := inEs.push x
  -- Clobbers.
  let mut clobbers : Array String := #[]
  let mut percentClobbers : Array Nat := #[]
  for cl in clobs do
    let raw ← asmText pos "an asm clobber" cl
    let nm := asmClobberName raw
    if nm != raw then percentClobbers := percentClobbers.push clobbers.size
    if nm != "memory" && nm != "cc" && (t.asm.clobberRegs.lookup nm).isNone then
      if t.asm.unsupportedClobbers.contains nm then
        fail pos "unsupported.asm-clobber" s!"the register '{raw}' is not supported in asm clobbers (for {t.name})"
      fail pos "asm.clobber" s!"unknown register name '{raw}' in asm clobbers (for {t.name})"
    clobbers := clobbers.push nm
  let info : Ast.AsmInfo :=
    { template, bytes, volatile := quals.contains .volatile || outInfo.isEmpty, outputs := outInfo,
      inputs := inInfo, clobbers, loc := pos, percentClobbers }
  -- Explicit register variables among the operands (`AsmTarget.pinProblem`).
  let mut outPins : Array (AsmOutputMode × AsmPinOperand) := #[]
  for (o, x) in outInfo.zip outEs do
    outPins := outPins.push
      (o.mode, { constraint := o.constraint, var := ← asmRegVarOf x, mentions := ← asmMentionsRegVar x })
  let mut inPins : Array AsmPinOperand := #[]
  for (i, x) in inInfo.zip inEs do
    inPins := inPins.push
      { constraint := i.constraint, var := ← asmRegVarOf x, mentions := ← asmMentionsRegVar x }
  let fn ← getFn
  let opName (k : Nat) : String :=
    let v := if k < outPins.size then outPins[k]!.2.var else (inPins[k - outPins.size]?).bind (·.var)
    match v with
    | some (n, _) => s!"asm operand {k} ('{(fn.bind fun c => (c.locals.find? (·.name == n)).map (·.source)).getD n}')"
    | none => s!"asm operand {k}"
  match t.asm.pinProblem outPins.toList inPins.toList clobbers.toList with
  | none => pure ()
  | some (.mentions k) =>
    fail pos "unsupported.asm-register-operand" s!"{opName k} is an expression that uses a register variable: only the variable itself is supported as an operand (GCC treats some such expressions as the variable, in its register)"
  | some (.clobbered k r) =>
    fail pos "asm.register-clobber" s!"the register variable of {opName k} is in '{r}', which the asm clobbers"
  | some (.notAllowed k r) =>
    fail pos "unsupported.asm-register-operand" s!"{opName k} is a register variable in '{r}', which its constraint does not allow, or a matching input whose output need not be in '{r}' (GCC then uses another register)"
  | some (.conflict k l r) =>
    fail pos "asm.register-conflict" s!"{opName k} and {opName l} are both in '{r}', which GCC rejects (invalid hard register usage, or impossible constraints)"
  | some (.shared k l r) =>
    fail pos "unsupported.asm-register-operand" s!"{opName k} and {opName l} would share '{r}', with different values or as outputs"
  for h : k in [0:info.constraints.length] do
    let c := info.constraints[k]
    if t.asm.regsClobbered clobbers.toList c then
      -- An input that may be an immediate and is an integer constant
      -- expression is one (GCC accepts it whatever the optimisation).
      if k ≥ outs.size && c.hasImm then
        if let some x := inEs[k - outs.size]? then
          if x.ty.ty.isInteger then
            if let .ok (v, _) := (evalIntConstExpr (← get) x.toAstConst).run false then
              inEs := inEs.set! (k - outs.size) (asmFolded x v)
              continue
          -- So is one that may be an `i` immediate and is a symbolic one
          -- (`asmImmediate`) without pointer arithmetic, such as `&g`
          -- (`Expr.plainAddress`: GCC computes `&a[1]` or `(long)&g` into a
          -- register, which the clobbers take).
          if t.asm.symbolicImm && c.places.contains .imm && x.ty.ty.isPointer then
            let s ← get
            if (ptrConst s x).isSome && !asmThreadLocalAddr s x then
              let x' := foldPtrConds s x (keepConds := false)
              if (x'.toAst (← get).lowerCtx).plainAddress then
                inEs := inEs.set! (k - outs.size) (asmFoldedPtr x x')
                continue
      if c.places.all AsmPlace.isReg then
        fail pos "asm.clobber-conflict" s!"the clobbers take every register the constraint of asm operand {k} allows"
      fail pos "unsupported.asm-clobber-conflict" s!"the clobbers take every register the constraint of asm operand {k} allows (whether GCC uses its other places depends on its register allocation)"
  if info.weight > 30 then
    fail pos "asm.too-many-operands" "more than 30 operands in asm (a '+' output counts twice)"
  let names := info.operandNames
  if let some d := names.find? (fun nm => names.count nm > 1) then
    fail pos "asm.operand-name" s!"duplicate asm operand name '{d}'"
  for r in asmTemplateRefs template do
    let targetPunct := match r with
      | .punct ch => t.asm.punctuation.contains ch
      | _ => false
    if !info.refOK r && !targetPunct then
      match r with
      | .num m => fail pos "asm.operand-number" s!"operand number {m} out of range in the asm template ({outs.size + ins.size + info.readWriteCount} operands, counting the implicit inputs of '+' outputs)"
      | .name nm => fail pos "asm.operand-name" s!"undefined named operand '{nm}' in the asm template"
      | .bad why => fail pos "asm.template" s!"invalid asm template: {why}"
      | .punct ch =>
        -- x86-64's `%&` (the local-dynamic TLS base) is accepted only
        -- with local-dynamic references; GCC rejects every other one.
        if t.asm.unsupportedPunctuation.contains ch then
          fail pos "unsupported.asm-template" s!"the asm template uses '%&', which is outside the supported subset"
        fail pos "asm.template" s!"invalid asm template: '%{ch}' is not an operand code of {t.name}"
  return .asm info outEs inEs

/-- Record a `case` range in the innermost `switch`, converted to its
promoted type; returns the converted low value. -/
partial def addCase (pos : SrcPos) (lo hi : Int) : ElabM Int := do
  let some c ← getFn | return lo
  let some sw := c.switches.back?
    | do error pos "stmt.case-outside" "case label not within a switch statement"; return lo
  let lo ← wrapCase lo
  let hi ← wrapCase hi
  -- The recorded ranges are disjoint, so only the one starting last at or
  -- before `hi` can overlap `lo..hi`.
  let clash : Bool := match sw.cases.getEntryLE? hi with
    | some (_, b) => lo ≤ b
    | none => false
  if clash then
    error pos "stmt.duplicate-case" "duplicate case value"
  let upd (sw : SwitchCtx) : SwitchCtx :=
    if clash then sw else { sw with cases := sw.cases.insert lo hi }
  modifyFn fun c => { c with switches := c.switches.modify (c.switches.size - 1) upd }
  return lo

/-- Record a `case` or `default` label. A label inside a statement
expression that the `switch` is outside is not a valid jump target (GCC
manual, "Statement Exprs"). -/
partial def caseLabelAt (pos : SrcPos) : ElabM Unit := do
  caseLabelScope pos
  modifyFn fun c => { c with caseLabels := c.caseLabels.push pos }

/-- The scope rules of a `case` or `default` label, which also hold for an
empty case range, though it is no switch target (GCC). -/
partial def caseLabelScope (pos : SrcPos) : ElabM Unit := do
  let some c ← getFn | return
  if let some sw := c.switches.back? then
    if sw.stmtExprs != c.stmtExprs then
      error pos "stmt.jump-into-stmt-expr" "switch jumps into a statement expression"
    else if sw.live != c.vmLive then
      error pos "stmt.jump-into-vm-scope" "switch jumps into the scope of an identifier with variably modified type"

partial def wrapCase (v : Int) : ElabM Int := do
  let some c ← getFn | return v
  match c.switches.back? with
  | some sw => return wrapTo (← target) sw.kind v
  | none => return v

-- Function definitions

/-- The declared types of K&R parameters (C11 6.9.1p6). Each declaration
is in the scope of the parameters declared before it, so a later one sees
an earlier one (`int b[sizeof a]`); they bind nothing outside. A parameter
declared twice, with a storage class other than `register`, or with an
initialiser is an error. Per parameter, at the position in `names` of the
first parameter of its name (`index`, the first position of each name):
its declared type, whether it is `register`, its adjusted type (with the
qualifiers in the brackets of an array declarator, 6.7.6.3p7) and whether
those brackets have `static`; `none` if it is not declared.

(By position, through the table `index` that `functionBody` makes as it
reserves the names, not tables of their own: with many parameters, each
table of all their names misses in the caches at each of them, #593.) -/
partial def krParamTypes (decls : Array Syntax.Declaration) (names : Array (String × SrcPos))
    (index : Std.HashMap String Nat) :
    ElabM (Array (Option (QualType × Bool × QualType × Bool)) × Array (String × AExpr × SrcPos) ×
      Std.HashMap String (Array String) × Std.HashMap String (Option String)) := do
  let H := hooks ()
  withScope .block do
    let mut out : Array (Option (QualType × Bool × QualType × Bool)) := Array.replicate names.size none
    -- The names declared that are not parameters' (an error), for their
    -- redefinitions.
    let mut others : Std.HashSet String := {}
    -- The bounds of the variably modified parameters, in declaration order.
    let mut bounds : Array (String × AExpr × SrcPos) := #[]
    -- Those each parameter's declaration sets (`ownBounds`), for the
    -- parameters whose declarations set some.
    let mut own : Std.HashMap String (Array String) := {}
    -- The parameters declared `deprecated`, with the message if any.
    let mut deps : Std.HashMap String (Option String) := {}
    for d in decls do
      match d with
      | .staticAssert l _ _ => error l.pos "decl.kr-declarations" "static assertion among parameter declarations"
      | .mk l specs inits =>
        let (s, sb) ← withBounds (elabSpecs H specs l.pos inits.isEmpty .decl)
        bounds := bounds ++ sb
        if s.autoType then fail l.pos "decl.auto-type" "'__auto_type' in a parameter declaration"
        if (s.storage.isSome && s.storage != some .register) || s.threadLocal then
          error l.pos "decl.param-storage" "storage class specified for a parameter"
        if s.constexpr then error l.pos "decl.constexpr-param" "'constexpr' on a parameter"
        if s.isInline || s.noreturn || s.alignas.isSome then
          error l.pos "decl.param-specifier" "invalid specifier for a parameter"
        for idecl in inits do
          let .mk il lead decl lbl attrs init := idecl
          if lbl.isSome then
            fail il.pos "unsupported.asm-label" "assembler name on a parameter declaration"
          -- (A parameter's declarator: qualifiers and `static` may be in
          -- the brackets of its array declarator, 6.7.6.3p7, #165.)
          let (dd, db) ← withBounds (declarator H s.type decl .param)
          bounds := bounds ++ db
          -- The attributes before and after the declarator, as on a
          -- prototype's parameter: `mode` gives the declared type, before
          -- the adjustment (`int x __attribute__((mode(DI)));` is a `long`).
          let la ← processAttrs H .param lead { s.attrs.merge dd.attrs with modes := #[] }
          let ta ← processAttrs H .param attrs { la with modes := #[] }
          rejectSection ta dd.name
          warnSpecDeprecated s ((dd.name.map (·.2)).getD il.pos)
          warnIgnoredParamAttrs ta dd.type ((dd.name.map (·.2)).getD il.pos)
          let dd := { dd with type := ← applyMode dd.type (declModes s.attrs dd.attrs ta la) }
          -- `may_alias` applies after the adjustment, as on a prototype's
          -- parameter.
          let maPos := declMayAlias s.attrs dd.attrs ta la
          let adjusts := dd.type.ty matches .array .. | .function _
          let dd ← if adjusts then pure dd else do pure { dd with type := ← applyMayAlias dd.type maPos }
          let some (n, p) := dd.name | error il.pos "decl.no-name" "parameter declaration without a name"; continue
          if init.isSome then error p "decl.param-init" s!"parameter '{n}' is initialized"
          -- (A table, so that n declarations take linear time, #206.)
          let slot := index[n]?
          if slot.isNone then
            error p "decl.kr-declarations" s!"declaration for parameter '{n}' but no such parameter"
          let again := match slot with
            | some k => (out[k]?.join).isSome
            | none => others.contains n
          if again then
            error p "decl.redeclared" s!"redefinition of parameter '{n}'"
          else
            let adj := adjustParam dd.type dd.arrayQuals
            let adj ← match dd.arrayAtomic with
              | some p => makeAtomic adj p
              | none => pure adj
            let adj ← if adjusts then applyMayAlias adj maPos else pure adj
            bindOrdinary n (.local n adj)
            match slot with
            | some k => out := out.set! k (some (dd.type, s.storage == some .register, adj, dd.arrayStatic))
            | none => others := others.insert n
            if !sb.isEmpty || !db.isEmpty then own := own.insert n (ownBounds (sb ++ db))
            if let some (msg, _) := ta.deprecated then
              deps := deps.insert n msg
              -- (For the later declarations of the list, as in a prototype.)
              noteDeclaration n p (some msg)
    return (out, bounds, own, deps)

/-- A function definition (C11 6.9.1). -/
partial def elabFunctionDef (f : Syntax.FunctionDef) : ElabM Unit := do
  -- The definition's generated names are its own, from its declarator on
  -- (`State.definition`, `freshLocalSlot`, `freshOwned`; issue #405).
  let enter (st : State) : State :=
    let (o, st) := match declaratorName f.decl with
      | some n => st.owner n true
      | none => ("", st)
    { st with definitions := st.definitions + 1, localNames := {},
              definition := some (o, st.definitions + 1) }
  let leave (st : State) : State := { st with definition := none, localNames := {} }
  whileDefining enter leave (functionDefinition f)

/-- `elabFunctionDef`, with the definition's names begun. -/
partial def functionDefinition (f : Syntax.FunctionDef) : ElabM Unit := do
  let H := hooks ()
  let s ← elabSpecs H f.specs f.loc.pos false .decl
  if s.autoType then fail f.loc.pos "decl.auto-type" "'__auto_type' in a function definition"
  modify fun st => { st with protoLocals := #[], paramScopeDeps := #[] }
  -- The bounds of the definition's own parameters are evaluated on entry
  -- (6.9.1p10), not kept as a prototype's are (`ownDef`, #508, #539).
  let d ← declarator H s.type f.decl .decl (ownDef := true)
  let deps0 := (← get).paramScopeDeps
  let some (name, pos) := d.name | fail f.loc.pos "decl.no-name" "function definition without a name"
  let .function ft := d.type.ty
    | fail pos "decl.not-function" s!"'{name}' is defined like a function but is not one"
  if d.params.isNone && d.krNames.isNone then
    fail pos "decl.function-typedef" "function definition declared through a typedef"
  -- `--empty-params-as-void` (#430, #460): the definition's own empty
  -- identifier list (`void f() { ... }`, not an identifier list and not a
  -- `()` of its return type) refuses the calls of `name` with arguments
  -- (`expr.call-args`), as C23 6.7.6.3p13 makes it `(void)` (where
  -- `funParams` makes it so already). The type stays C17's, without a
  -- prototype, so that every type-sensitive construct (compatibility,
  -- composites, `_Generic`) means what it means without the option: the
  -- option only refuses programs. The calls are refused at the end
  -- (`State.argCalls`, `finish`), by the last definition: one that
  -- replaces a `gnu_inline` definition with `()` and has parameters (or an
  -- identifier list) clears the mark, as its calls reach it in GCC.
  if (← get).opts.emptyParamsAsVoid then
    let empty := !ft.prototyped && d.krNames.isNone && d.params.isSome && ft.params.isEmpty && !ft.variadic
    modify fun st => { st with emptyParamDefs :=
      if empty then st.emptyParamDefs.insert name else st.emptyParamDefs.erase name }
  if s.storage == some .typedef then
    fail pos "decl.typedef-definition" "function definition declared 'typedef'"
  if s.constexpr then fail pos "decl.constexpr-function" s!"function '{name}' declared constexpr"
  if !ft.ret.ty.isVoid && !(← isComplete ft.ret.ty) then
    error pos "decl.incomplete-return" "return type is an incomplete type"
  if ← unsupportedLongDouble ft.ret.ty then
    errorUnsupported pos .longDouble "unsupported.long-double"
      (if ft.ret.ty == .complex .longDouble then "functions returning long double _Complex are not supported"
       else "functions returning long double are not supported")
  else if ft.ret.ty.isLongDouble then profileCheck pos .longDouble
  if let some ps := d.params then
    for p in ps do
      -- (Through the memo of the types found not variably modified, which
      -- have no `[*]`: the parameters may share a deep type, #206.)
      if (← isVMM p.declared.ty) && hasUnspecifiedBound p.declared.ty then
        error p.pos "decl.vla-star" "'[*]' not allowed in other than function prototype scope"
      -- Nor in a type name in its sizes (`int a[sizeof (int[*])]`), whose
      -- size would be evaluated on entry (#63 review).
      else if let some sp := p.stars[0]? then
        error sp "decl.vla-star" "'[*]' not allowed in other than function prototype scope"
      if p.name.isNone then
        if !(← isC23) then error p.pos "decl.param-name" "parameter name omitted"
      if !(← isComplete p.adjusted.ty) then
        error p.pos "decl.incomplete-param" "parameter has incomplete type"
  if !f.krDecls.isEmpty && d.krNames.isNone then
    error pos "decl.kr-declarations" "old-style parameter declarations in a prototyped definition"
  let a ← processAttrs H .decl #[] (s.attrs.merge d.attrs)
  -- The declarator's `noreturn`-related attributes apply before the
  -- specifiers' (as in `declOne`).
  let a := { a with noreturns := d.attrs.noreturns ++ s.attrs.noreturns }
  -- `mode` applies to the function, as on its declarations (GCC rejects a
  -- floating mode there).
  let _ ← applyMode (.ofType (.function ft)) (declModes s.attrs d.attrs)
  let _ ← applyMayAlias (.ofType (.function ft)) (declMayAlias s.attrs d.attrs)
  if let some tp := a.transparentUnion then
    fail tp "unsupported.attribute" "attribute 'transparent_union' is only supported on a union definition or a typedef (GCC ignores it here)"
  -- A definition of the function already made (a `gnu_inline` one this
  -- one replaces), as it is before this one is declared (#514).
  let prior : Option (Nat × TypedSource.FunctionDecl) ← do
    match ← lookupOrdinary name with
    | some (.function i) => pure (((← get).functions[i]?.filter (·.body.isSome)).map (i, ·))
    | _ => pure none
  let idx ← declareFunction name pos (declTokens f.decl) ft s a none true (resultAlign := d.resultAlign)
  -- A definition is a use of a deprecated typedef name or tag in its
  -- specifiers, deprecated itself or not (GCC 14); it is deprecated from
  -- here, its body included.
  warnSpecDeprecated s pos
  noteDeclaration name pos (a.deprecated.map (·.1))
  -- In the GNU dialects GCC compiles the calls of `alloca` of a type it
  -- takes as its builtin's (`allocaDecl`) as the builtin or as calls of
  -- this definition depending on the optimisation level (at `-O0` the
  -- builtin, at `-O2` the definition, inlined; #365).
  -- A definition of another type is an ordinary function, as in GCC.
  if name == "alloca" && (← allocaFunction? idx).isSome then
    fail pos "unsupported.builtin"
      "a definition of 'alloca' with external linkage, of a type GCC takes as its builtin's, in a GNU dialect (GCC compiles its calls as the builtin or as calls of the definition, depending on the optimisation level)"
  -- Likewise a definition with external linkage of a function spelt as a
  -- builtin (`builtinSpelling`, #477), whatever its type, which GCC 14
  -- calls in place of the builtin for some calls, earlier ones included,
  -- and not for others (`__builtin_popcount (v)` of a `volatile` operand
  -- calls the builtin at `-O0` and the definition at `-O2`).
  if builtinSpelling (← get).opts name && ((← get).functions[idx]?.map (·.linkage)) == some .external then
    fail pos "unsupported.builtin-redeclaration"
      s!"a definition of '{name}' with external linkage is not supported (GCC 14 calls the built-in function '{name}' or this definition, depending on the call and the optimisation level)"
  -- An inline definition that may be one only: `gnu_inline` with `extern`,
  -- or C99's, depending on the other declarations (`finish`).
  let inlineDef := s.isInline && ((← get).functions[idx]?.map (·.linkage)) == some .external &&
    (!a.gnuInline || s.storage == some .extern)
  -- The parameters' and the body's scope, the body's block (C11 6.2.1p4).
  let body ← withScope .block (block := f.body.loc.last + 1) do
    let (ords, tags) := d.paramScope
    for (n, b) in ords do bindOrdinary n b
    -- With the deprecations of the enumeration constants among them.
    let depth := (← get).scopes.size - 1
    -- (The names bound, as a set, only when there are deprecations:
    -- not a scan of `ords` for each, #539.)
    let bound : Std.HashSet String := if deps0.isEmpty then {} else ords.foldl (fun s (n, _) => s.insert n) {}
    for (n, info) in deps0 do
      if bound.contains n then
        modify fun st => { st with deprecations := { st.deprecations with
          byScope := st.deprecations.byScope.insert (n, depth) info } }
    for (n, b) in tags do bindTag n b
    -- A `return` converts its value to the function's result type, the
    -- composite of its declarations' (`declareFunction`), as the checker
    -- reads it: an earlier declaration may give it an alignment that the
    -- definition does not write, and GCC keeps (`int
    -- (__attribute__((aligned(32))) *f(void)); int *f(void) { ... }`
    -- returns a pointer to an `int` aligned to 32, #548). (The
    -- definition's own, with its typedef names, when it is the same type.)
    let ret := match (← get).functions[idx]?.map (·.type.ret) with
      | some r => if QualType.same r ft.ret then ft.ret else r
      | none => ft.ret
    -- (The names used made at the size of the parameters' at least: its
    -- rehashing as it grew took passes over every parameter's name, #593.)
    let nparams := match d.krNames with
      | some ns => ns.size
      | none => (d.params.map (·.size)).getD 0
    let fc : FnCtx := { name, ret, variadic := ft.variadic, inlineDef, blocks := #[#[]], scopeIds := #[1], nextScope := 2, index := idx,
                        usedNames := Std.HashSet.emptyWithCapacity nparams }
    -- The body's own unevaluated `typeof` operands, constant expressions
    -- and written parts go with it.
    let typeofs0 := (← get).typeofOperands
    let consts0 := (← get).constExprs
    let parts0 := (← get).writtenParts
    modify fun st => { st with fn := some fc, typeofOperands := #[], constExprs := #[], writtenParts := #[],
                               addrTaken := {} }
    let r ← tryCatch (functionBody idx name ft d f) fun e => do
      modify fun st => { st with fn := none, typeofOperands := typeofs0, constExprs := consts0,
                                 writtenParts := parts0 }
      throw e
    let typeofs := (← get).typeofOperands
    let consts := (← get).constExprs
    let parts := (← get).writtenParts
    modify fun st => { st with fn := none, typeofOperands := typeofs0, constExprs := consts0,
                               writtenParts := parts0 }
    pure { r with typeofOperands := typeofs.filterMap id,
                  constExprs := TypedSource.ConstExpr.sourceOrder consts,
                  writtenParts := TypedSource.WrittenPart.sourceOrder parts }
  -- A `gnu_inline` definition this one replaces is kept as written, as
  -- it was, by where its body starts (#514).
  modify fun st =>
    let replaced := match prior, st.definedAt[idx]? with
      | some (i, old), some k => if i == idx then st.replacedFunctions.push (k, old) else st.replacedFunctions
      | _, _ => st.replacedFunctions
    { st with functions := st.functions.modify idx ({ · with body := some body }),
              replacedFunctions := replaced, definedAt := st.definedAt.insert idx f.body.loc.first }

partial def functionBody (idx : Nat) (name : String) (ft : FunType) (d : Declared) (f : Syntax.FunctionDef) :
    ElabM TypedSource.FunctionBody := do
  let t ← target
  let mut ps : Array Ast.Param := #[]
  let mut knr := false
  -- The bounds of the parameters' declarations, evaluated on entry.
  let mut pbounds : Array (Array (String × AExpr × SrcPos) × List String) := #[]
  -- Whether a parameter has a variable outer bound (`Param.outerBound`).
  let mut varOuter := false
  -- With the alignment of an aligned typedef (`Quals.align`).
  let layoutAlign (q : QualType) : ElabM Nat := do
    return ((← qualLayoutOf? q).map (·.align)).getD 1
  match d.krNames with
  | some names =>
    knr := true
    -- The parameters keep their names, reserved before their declarations
    -- are typed: an object declared in one (in a statement expression) may
    -- not take one (`LocalVar.notRegisterable` is by name).
    -- (By position, not in a set of the names: the first of two parameters
    -- of the same name takes it. With many parameters, each table of all
    -- their names misses in the caches at each of them, #593.)
    let mut reserved : Array Bool := Array.emptyWithCapacity names.size
    -- The first position of each name, and that of each parameter's
    -- (`krParamTypes`).
    let mut index : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity names.size
    let mut first : Array Nat := Array.emptyWithCapacity names.size
    for h : i in [0:names.size] do
      let n := names[i].1
      if !(← getFn).any (·.usedNames.contains n) then
        modifyFn fun c => { c with usedNames := c.usedNames.insert n }
        reserved := reserved.push true
      else reserved := reserved.push false
      let (prev, index') := index.getThenInsertIfNew? n i
      index := index'
      first := first.push (prev.getD i)
    let (declared, kb, own, deps) ← krParamTypes f.krDecls names index
    -- The bounds the declared types use (only for `contains`). (A type
    -- that is not variably modified has none, #206.)
    let mut used : List String := []
    -- The promoted types, and whether a typedef name wrote a type. (Each
    -- in this one pass over the parameters: each pass over every
    -- parameter misses in the caches when a definition has many, #593.)
    let mut promoted : Array QualType := Array.emptyWithCapacity names.size
    let mut anyWritten := false
    ps := Array.emptyWithCapacity names.size
    for h : i in [0:names.size] do
      let (n, p) := names[i]
      let k := first[i]?.getD i
      let dn := (declared[k]?).join
      let (ty, reg) ← match dn with
        | some (_, reg, adj, _) =>
          -- (Once per name: not again for a repeated parameter.)
          if k == i then
            if ← isVMM adj.ty then used := vmBounds adj.ty ++ used
          pure (adj, reg)
        | none =>
          discard <| permerror .implicitInt p "decl.implicit-int" s!"type of '{n}' defaults to 'int'"
          pure (intType .int, false)
      -- The default argument promotions; an enumerated type promotes as
      -- its compatible integer type. An atomic type promotes as its base,
      -- to the atomic version of the promoted base (as GCC promotes it:
      -- `_Atomic short` to `_Atomic int`, which a prototype must match);
      -- the caller passes a value of the promoted base.
      let st ← get
      let promote (b : CType) : Option CType := match b, intKindOf? st b with
        | .float .float, _ => some (.float .double)
        | _, some k => some (.int (promoteKind t k))
        | _, none => none
      let incoming : QualType := match ty.ty with
        | .atomic b _ _ => match promote b with
          -- An atomic enumerated type whose compatible type does not
          -- promote stays as it is, as in GCC (`_Atomic enum E`).
          | some b' => if b' == b || (intKindOf? st b).any (fun k => b' == .int k) then ty.unqual
            else ((atomicOf? st b').map .ofType).getD ty.unqual
          | none => ty.unqual
        | t' => ((promote t').map .ofType).getD ty.unqual
      -- (Its reserved name, the first time.)
      let un ← if reserved[i]?.getD false then pure n else uniqueLocal n
      if (← lookupOrdinaryHere n).isSome then error p "decl.param-duplicate" s!"redefinition of parameter '{n}'"
      bindOrdinary n (.local un ty)
      if !deps.isEmpty then
        if let some msg := deps[n]? then noteDeclaration n p (some msg)
      if reg then
        -- (A later declaration of the list may have taken its address.)
        if (← get).addrTaken.contains un then
          error p "expr.register-address" "address of register variable requested"
        modifyFn fun c => { c with registers := c.registers.insert un }
      let outerBound := match dn with
        | some (dt, _, _, static) => outerBoundOf dt.ty (own.getD n #[]) static
        | none => none
      if outerBound matches some { len := .variable _, .. } then varOuter := true
      ps := ps.push { var := { name := un, source := n, type := ty, align := ← layoutAlign ty, loc := p },
                      incoming, outerBound }
      promoted := promoted.push incoming
      anyWritten := anyWritten || ty.written.isSome
    -- (`used` has the bounds of the parameters' types only: a declaration
    -- of a name that is not a parameter is an error.)
    pbounds := #[(kb, used)]
    -- The definition must agree with a prototype seen earlier; one seen
    -- later is checked against the recorded promoted types (C11
    -- 6.7.6.3p15).
    let st ← get
    if let some fd := st.functions[idx]? then
      if fd.type.prototyped && !protoMatchesKr st fd.type promoted then
        error f.loc.pos "decl.conflicting-types" s!"old-style definition of '{name}' does not match its prototype"
    -- (GCC's built-in function of the name may make it forget them.)
    match ← oldStyleBuiltin idx name promoted names with
    | .kept => modify fun st => { st with krDefs := st.krDefs.insert idx promoted }
    | .forgotten => forgetKr idx
    | .builtinProto => modify fun st => { st with krBuiltinProto := st.krBuiltinProto.insert idx }
    -- The typedef names the parameters' declarations were written with
    -- (`docs/AST.md`, *Typedef names*): on this definition's `DeclLoc`, and
    -- on the parameters of the function's type, composed with a
    -- prototype, whose type is the one declared (`typedef int I; int
    -- f(int); int f(x) I x { ... }`), not one the promotion changes.
    if anyWritten then
      let written := ps.map (·.var.type.written)
      modify fun st => { st with functions := st.functions.modify idx fun fd =>
        let locs := fd.declLocs.modify (fd.declLocs.size - 1) fun dl =>
          { dl with spelling := { dl.spelling with params := written } }
        let .mk r fps v pr := fd.type
        let fps := if pr && fps.length == ps.size then
            (fps.zip ps.toList).map fun (q, p) =>
              if q.ty == p.var.type.ty then q.withWritten p.var.type.written else q
          else fps
        { fd with declLocs := locs, type := .mk r fps v pr } }
  | none =>
    ps := Array.emptyWithCapacity ((d.params.map (·.size)).getD 0)
    for p in d.params.getD #[] do
      let un ← uniqueLocal (p.name.getD "__param")
      if let some n := p.name then
        if (← lookupOrdinaryHere n).isSome then error p.pos "decl.param-duplicate" s!"redefinition of parameter '{n}'"
        bindOrdinary n (.local un p.adjusted)
        if p.deprecated.isSome then noteDeclaration n p.pos p.deprecated
      if p.register then modifyFn fun c => { c with registers := c.registers.insert un }
      ps := ps.push { var := { name := un, source := p.name.getD "", type := p.adjusted,
                               align := max (← layoutAlign p.adjusted)
                                 (if p.declared.ty.isArray || p.declared.ty.isFunction then 1
                                  else p.declared.quals.align), loc := p.pos,
                               -- The address a later parameter's declarator takes.
                               notRegisterable := p.addrTaken },
                      incoming := p.adjusted,
                      outerBound := outerBoundOf p.declared.ty (ownBounds p.bounds) p.outerStatic }
      if ps.back?.bind (·.outerBound) matches some { len := .variable _, .. } then varOuter := true
    -- A definition with `()` before C23 is old-style too: it has no
    -- parameters, which a prototype must agree with.
    if !ft.prototyped then
      let st ← get
      if let some fd := st.functions[idx]? then
        if fd.type.prototyped && !protoMatchesKr st fd.type #[] then
          error f.loc.pos "decl.conflicting-types" s!"old-style definition of '{name}' does not match its prototype"
      match ← oldStyleBuiltin idx name #[] #[] with
      | .kept => modify fun st => { st with krDefs := st.krDefs.insert idx #[] }
      | .forgotten => forgetKr idx
      | .builtinProto => modify fun st => { st with krBuiltinProto := st.krBuiltinProto.insert idx }
  modifyFn fun c => { c with lastParam := ps.back?.map (·.var.name) }
  let .compound _ items := f.body | fail f.loc.pos "internal.body" "function body is not a compound statement"
  -- On entry, the size expressions of the variably modified parameters
  -- are evaluated (6.9.1p10), and must be positive (6.7.6.2p5: the
  -- parameters of a definition have block scope, 6.2.1p4). That of an
  -- outermost array derivation, which the parameter's adjustment drops,
  -- sets a bound too, which the parameter keeps (`Param.outerBound`).
  let mut entry : Array TypedSource.Stmt := #[]
  if !knr then
    -- (A type that is not variably modified has no bounds, #206.)
    pbounds ← (d.params.getD #[]).mapM fun p => do
      return (p.bounds, if (← isVMM p.adjusted.ty) then vmBounds p.adjusted.ty else [])
  -- A bound is the outermost one of one parameter only (`typeof (int[n])
  -- a, b;` in a K&R declaration sets one bound for both): the first. The
  -- bounds of the outermost array derivations the adjustment drops are
  -- those `claimed` (a set, not a list scanned at each bound, #539).
  let mut claimed : Std.HashSet String := {}
  -- (Only when a parameter has a variable outer bound: a pass over every
  -- parameter otherwise for nothing, #593.)
  if varOuter then
    for k in [0:ps.size] do
      if let some { len := .variable b, .. } := ps[k]?.bind (·.outerBound) then
        if claimed.contains b then ps := ps.modify k ({ · with outerBound := none })
        else claimed := claimed.insert b
  for (bs, used) in pbounds do
    for (b, e, bp) in bs do
      if used.contains b || b.isEmpty || claimed.contains b then entry := entry ++ (← declBounds #[(b, e, bp)] bp)
      else if hasSideEffects e then
        entry := entry.push (.expr (mkE (.conv .toVoid e false false []) (.ofType .void) .rvalue bp))
  -- The bounds of type names in the parameters' size expressions that the
  -- entry evaluates (`State.protoLocals`) are locals of the body, and so
  -- are the compound literals in the entry (#510).
  let nested := TVLA.boundsIn entry
  let lits : Std.HashSet String := entry.foldl (TypedSource.foldS (fun acc x => match x.node with
      | .compoundLit n _ none => acc.insert n
      | _ => acc) (fun acc _ => acc)) {}
  -- They are declared at the start of the body.
  let mut protoDecls : Array TypedSource.Stmt := #[]
  for v in (← get).protoLocals do
    if nested.contains v.name || lits.contains v.name then
      modifyFn fun c => { c with usedNames := c.usedNames.insert v.name }
      protoDecls := protoDecls.push (.declare (← addLocal v))
  modify fun st => { st with protoLocals := #[] }
  -- The parameters' size expressions are in the scope of the file's
  -- `FENV_ACCESS` pragmas, the body in that of its own (`withFenvScope`).
  let s0 ← get
  let (on0, rn0) := (s0.fenvOn, s0.fenvRoundNearest)
  if on0 then
    entry := TFenv.mark entry
    -- An old-style definition converts its promoted `double` arguments
    -- to `float` at entry (`FunctionBody.knr`), with the flag on the
    -- parameter (`Param.fenvAccess`).
    if knr then
      ps := ps.map fun p =>
        if !p.var.type.ty.same p.incoming.ty && Ast.Fenv.floatingTy p.var.type.ty.nonAtomic then
          { p with fenvAccess := true }
        else p
  let restore : ElabM Unit := modify fun s => { s with fenvOn := on0, fenvRoundNearest := rn0 }
  let items' ← tryCatch (blockItems items) fun e => do restore; throw e
  let items' := if (← get).fenvOn then TFenv.mark items' else items'
  restore
  let mut stmts := protoDecls ++ entry ++ items'
  let some c ← getFn | fail f.loc.pos "internal.body" "lost the function context"
  -- The outermost bounds the `--emit=c` output sets in the body, under
  -- its naming convention (`FnCtx.outerLinks`), when the entry sets them.
  if !c.outerLinks.isEmpty then
    let set := entrySetBounds (ps.toList.map (·.var.name)) stmts
    for (k, static, u) in c.outerLinks do
      if let some pa := ps[k]? then
        if pa.outerBound.isNone && set.contains u && !claimed.contains u &&
            (pa.var.type.ty matches .pointer _ | .atomic (.pointer _) _ _) then
          ps := ps.set! k { pa with outerBound := some { len := .variable u, static } }
          claimed := claimed.insert u
  for h : k in [0:c.gotos.size] do
    let (n, p) := c.gotos[k]
    if !c.labels.contains n then error p "stmt.undefined-label" s!"label '{n}' used but not defined"
    else
      let l := c.labelStmtExprs.getD n []
      let g := c.gotoStmtExprs[k]?.getD []
      if !(l.length ≤ g.length && g.drop (g.length - l.length) == l) then
        error p "stmt.jump-into-stmt-expr" s!"jump into a statement expression (to label '{n}')"
      else
        -- No jump into the scope of a variably modified declaration
        -- (6.8.6.1p1); one out of variable length arrays frees them.
        let L := c.labelLives.getD n []
        let G := c.gotoLives[k]?.getD []
        if !(L.length ≤ G.length && G.drop (G.length - L.length) == L) then
          error p "stmt.jump-into-vm-scope"
            s!"jump into the scope of an identifier with variably modified type (to label '{n}')"
  -- Labels as values: each label whose address is taken is this
  -- function's, outside every statement expression (whose labels a jump
  -- from outside could not reach); a computed `goto` may jump to any of
  -- them, so none is in a function with a variably modified declaration.
  for (n, p) in c.labelAddrs do
    if !c.labels.contains n then error p "stmt.undefined-label" s!"label '{n}' used but not defined"
    else if !(c.labelStmtExprs.getD n []).isEmpty then
      error p "unsupported.label-address" s!"the address of the label '{n}', which is in a statement expression"
  -- (The parameters are looked at only for a computed `goto`, #593.)
  if !c.computedGotos.isEmpty then
    if c.hasVM || (← ps.anyM fun pa => isVMM pa.var.type.ty) then
      for p in c.computedGotos do
        error p "unsupported.computed-goto" "a computed goto in a function with a variably modified declaration"
  -- (Reaching the end of `main` returns 0, C11 5.1.2.2.3: lowering ends
  -- its body so, `TypedSource.FunctionBody.toAst`, at `start`.)
  let some c ← getFn | fail f.loc.pos "internal.body" "lost the function context"
  -- The body's block, with the objects of code typing dropped whose own
  -- scope it dropped too, which only the function's list has.
  let (id, _, top) ← closeScope [] stmts
  let body : TypedSource.Stmt := .block id (top ++ droppedDeclares (c.dropped.getD 0 #[]) top none)
  -- A test aid only (`Options.checkLocals`), while there is no error
  -- (after which typing may drop what it made, and nothing is lowered).
  if (← get).opts.checkLocals && !(← get).diags.any (·.severity == .error) then
    -- (The owners after `closeScope`, which moves a dropped object of
    -- variably modified type to the function's list only.)
    let owners := ((← getFn).map (·.owners)).getD c.owners
    if let some why := TypedSource.checkDecls c.locals owners body then
      error f.loc.pos "internal.locals"
        s!"internal error: the typed body of '{name}' does not declare its objects as typing made them ({why}); this is a bug in lean-cfront"
  warnJumpsPastInit f.loc.pos body
  -- The objects whose address the source takes (`LocalVar.notRegisterable`).
  let taken := (← get).addrTaken
  let mark (v : Ast.LocalVar) : Ast.LocalVar :=
    if taken.contains v.name then { v with notRegisterable := true } else v
  -- (Not a pass over the parameters when no address is taken, #593.)
  let params := if taken.isEmpty then ps else ps.map fun pa => { pa with var := mark pa.var }
  return { params, knr, body, start := f.loc.pos, ret := ft.ret,
           addressTaken := (c.locals.filter (taken.contains ·.name)).map (·.name) }

/-- Warn about each `goto` or `case` label that jumps into the scope of an
automatic object past its initialisation (C11 6.8.6.1 allows this; the
object's value is then indeterminate). -/
partial def warnJumpsPastInit (_pos : SrcPos) (body : TypedSource.Stmt) : ElabM Unit := do
  let some c ← getFn | return
  -- (A jump is a `goto` or a `case` or `default` label, which each record
  -- one: without them, nothing to walk, ledger 72.)
  if c.gotos.isEmpty && c.caseLabels.isEmpty then return
  let j := collectJumps body
  -- `goto`s, in source order, against their labels: those `collectJumps`
  -- reads, which are not in a statement expression, are those of
  -- `c.gotos` outside one, in the same order.
  let gotoPos : Array SrcPos := Id.run do
    let mut out := #[]
    for h : k in [0:c.gotos.size] do
      if (c.gotoStmtExprs[k]?.getD []).isEmpty then out := out.push c.gotos[k].2
    return out
  -- The skipped objects, in the order of their warnings: each jump's
  -- label (none for a `case`), position and object.
  let mut found : Array (SrcPos × Option String × String) := #[]
  for h : k in [0:j.gotos.size] do
    let (lbl, from_) := j.gotos[k]
    let some to := j.labels[lbl]? | continue
    let pos := gotoPos[k]?.getD _pos
    for x in skippedInits j from_ to do
      found := found.push (pos, some lbl, x)
  -- `case` and `default` labels, against their `switch`.
  for h : k in [0:j.cases.size] do
    let (from_, to) := j.cases[k]
    let pos := c.caseLabels[k]?.getD _pos
    for x in skippedInits j from_ to do
      found := found.push (pos, none, x)
  if found.isEmpty then return
  -- The name of each object as written, made once and only for a warning
  -- (ledger 72).
  let names : Std.HashMap String String :=
    c.locals.foldl (fun m v => m.insert v.name (if v.source.isEmpty then v.name else v.source)) {}
  for (pos, lbl, x) in found do
    match lbl with
    | some lbl => warn pos "stmt.jump-past-init" s!"jump to label '{lbl}' skips the initialization of '{names.getD x x}'"
    | none => warn pos "stmt.jump-past-init" s!"switch jumps into the scope of '{names.getD x x}', skipping its initialization"

-- The jump-past-initialisation analysis: positions are paths of (block,
-- index) pairs from the function body.

partial def collectJumps (body : TypedSource.Stmt) : Jumps :=
  (go body [] {}).2
where
  -- `rpath` is the path reversed, so that entering a block takes constant
  -- time; the recorded paths are put back in order.
  go (st : TypedSource.Stmt) (rpath : List (Nat × Nat)) (j : Jumps) : Unit × Jumps :=
    match st with
    | .block _ items | .seq items =>
      let b := j.nextBlock
      let j := { j with nextBlock := b + 1 }
      -- (A declaration without an initialiser, `init x #[]`, has none to
      -- skip.)
      let inits := (List.range items.size).foldl (init := #[]) fun acc i => match items[i]! with
        | .init x steps => if steps.isEmpty then acc else acc.push (i, x)
        | .initObject x _ _ => acc.push (i, x)
        | _ => acc
      let j := { j with inits := j.inits.insert b inits }
      let j := Id.run do
        let mut j := j
        for h : i in [0:items.size] do
          j := (go items[i] ((b, i) :: rpath) j).2
        return j
      ((), j)
    | .label n s => go s rpath { j with labels := j.labels.insert n rpath.reverse }
    | .goto n => ((), { j with gotos := j.gotos.push (n, rpath.reverse) })
    | .switch _ s =>
      let j := { j with switchStack := j.switchStack.push rpath.reverse }
      let (_, j) := go s rpath j
      ((), { j with switchStack := j.switchStack.pop })
    | .case _ _ s | .default s =>
      let j := match j.switchStack.back? with
        | some sw => { j with cases := j.cases.push (sw, rpath.reverse) }
        | none => j
      go s rpath j
    | .ite _ t e => let (_, j) := go t rpath j; match e with | some e => go e rpath j | none => ((), j)
    | .while _ s | .doWhile s _ | .for _ _ s _ => go s rpath j
    | _ => ((), j)

/-- The initialised objects of a block whose item index is in `lo..hi`
(exclusive bounds; `lo = none` for no lower bound), found by binary search
so that the work is proportional to the objects skipped. -/
partial def initsBetween (inits : Array (Nat × String)) (lo : Option Nat) (hi : Nat) : Array String := Id.run do
  -- The first entry with index above `lo`.
  let mut a := 0
  let mut b := inits.size
  if let some l := lo then
    while a < b do
      let m := (a + b) / 2
      if inits[m]!.1 ≤ l then a := m + 1 else b := m
  let mut out := #[]
  for h : k in [a:inits.size] do
    if inits[k].1 ≥ hi then break
    out := out.push inits[k].2
  return out

/-- The automatic objects whose initialisation a jump from `src` to `dst`
skips while entering their scope. -/
partial def skippedInits (j : Jumps) (src dst : List (Nat × Nat)) : Array String := Id.run do
  let mut out := #[]
  let mut s := src
  let mut d := dst
  -- Common prefix: the same block and the same item.
  while true do
    match s, d with
    | a :: s', b :: d' => if a == b then s := s'; d := d' else break
    | _, _ => break
  let enter (rest : List (Nat × Nat)) (out : Array String) : Array String :=
    rest.foldl (fun out (b, i) => out ++ initsBetween (j.inits.getD b #[]) none i) out
  match s, d with
  | (bs, is) :: _, (bd, id) :: rest =>
    if bs == bd && is < id then
      out := out ++ initsBetween (j.inits.getD bd #[]) (some is) id
    out := enter rest out
  | [], (bd, id) :: rest =>
    -- The source is the enclosing statement itself (a `switch`).
    out := out ++ initsBetween (j.inits.getD bd #[]) none id
    out := enter rest out
  | _, _ => pure ()
  return out

/-- `#pragma` inside or outside functions. -/
partial def pragma (l : Syntax.Loc) (text : String) : ElabM Unit :=
  elabPragma l.pos text

/-- The pragmas recorded (`State.pragmas`) after the first `n`, which are
taken out. -/
partial def takePragmasSince (n : Nat) : ElabM (Array Ast.Pragma) := do
  let ps := (← get).pragmas
  if ps.size ≤ n then return #[]
  modify (·.setPragmas (ps.extract 0 n))
  return ps.extract n ps.size

end

end LeanCFrontend.Elab
