/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.StaticInit

/-!
# Addresses in the operand of `__builtin_constant_p`

`__builtin_constant_p(e)` is 1 when GCC folds `e` to a constant where it
reads the builtin, which is not where it folds static initialisers: there
it compares the addresses of two objects with static storage as unequal
(`ptrCompare`), but `__builtin_constant_p(&x == &y)` is 0 (#382). This
file says which truths and comparisons of addresses `__builtin_constant_p`
counts as constant, as GCC 14 does in a constant expression (a static
object's initialiser, an array bound, an enumerator) and in run-time code
at `-O0` (black-box tests, the same on x86-64 and AArch64; at `-O2` GCC
decides later, after optimisation, and says 1 more often). None whose
operands have side effects is constant. Then:

- two integer-valued pointers (a null pointer is 0) compare as their
  values, and their difference is known;
- an address and a null pointer are unequal (and an address is true) when
  the address cannot be null: that of an automatic object, a label, a
  string literal, or of an object or function that the unit has defined so
  far (an object with static or thread storage, tentatively defined or an
  alias, or initialised if it is weak, but not one declared at block scope
  with `static`, nor an `extern` one not yet defined; a function whose
  body is complete, so not the one being defined), at any offset, also
  one a subscript known only at run time gives (`&a[i]`, but not `a + i`);
- the truth of the address of an object declared at block scope with
  `static` or of `__func__`, and, at file scope, of an object or function
  that is not weak, is known too (true), though their comparison with a
  null pointer is not;
- two addresses in one object (one function, one label, or string
  literals with the same code units, which GCC merges) compare, with any
  operator, as their offsets do, when both are known, and their
  difference is known;
- two addresses of different things are unequal, when the offset of each
  is known and pointer arithmetic added none to either (`&a[4]`, `&s.m`
  and `(a + 1) - 1` add none, `&x + 1` does), if one is an automatic object
  or a label, or they are of different kinds among objects, functions and
  string literals (a weak symbol included, unless both are undefined weak
  symbols, which may both be null); two string literals with different
  code units are unequal at equal offsets (`"ab" + 1 == "cb" + 1`), and
  not known at different ones; never two objects or two functions with
  static or thread storage, such as two declarations that share an
  `__asm__` label (which GCC treats as distinct objects, `docs/AST.md`,
  *Objects*), nor in an ordered comparison;
- an integer of pointer width converted from an address (and a pointer
  converted back from it) is that address: it compares, and has a truth,
  as the address does, but in its own type (`(unsigned long)&x > 0` and
  `(unsigned long)&x >= 0` are known, `(long)&x > 0` is not), and the
  difference of two in one object is known.

Anything else of addresses is not constant, nor are GCC's folds of
operands that need no addresses (`x * 0`, `x || 1`, `e == e` for the same
expression `e`, `c ? 1 : 1`), which the frontend does not make. GCC's
folding of these addresses also depends on what the unit did before:
after a comparison of `&e` with another address, `&e == 0` folds for an
`extern` object `e` not yet defined, and a truth that the rules above
know (`!&e` at file scope, `!&s` for a block-scope `static` object `s`) is
known the first time only. The frontend follows a unit without that
history: such a truth is known, and such a comparison with a null pointer
is not. -/

namespace LeanCFrontend.Elab

open LeanCFrontend.TypedSource (ExprNode)
open LeanCFrontend.Ast (QualType CType CmpOp StringData)

namespace ConstantP

/-- What an address is of: an integer-valued pointer (its value modulo
2^(pointer width)), an object or function with static or thread storage
(by its key or symbol), an automatic object (by its unique name), a
string literal (by its symbol), or a label of a function. -/
inductive Base where
  | int (v : Int)
  | global (key : String)
  | auto (name : String)
  | string (sym : String)
  | label (fn label : String)
  deriving BEq

/-- An address: its base, its offset in bytes from the base (`none` when
not known: a subscript by a value known only at run time, `&a[i]`), and
the part of that offset that pointer arithmetic added (`delta`: 4 for
`&x + 1`, 0 for `&a[1]`, `&s.m` and `(a + 1) - 1`). -/
structure Addr where
  base : Base
  off : Option Int
  delta : Int := 0

/-- What a key or symbol names. -/
inductive Entity where
  | object (g : Ast.GlobalVar)
  | function (idx : Nat) (f : TypedSource.FunctionDecl)

def entity (s : State) (key : String) : Option Entity :=
  let fn (idx : Nat) := (s.functions[idx]?).map (.function idx)
  if key.startsWith "\x00g" then ((key.drop 2).toNat?.bind (s.globals[·]?)).map .object
  else if key.startsWith "\x00f" then (key.drop 2).toNat?.bind fn
  else match s.symbols[key]? with
    | some (.global idx) => (s.globals[idx]?).map .object
    | some (.function idx) => fn idx
    | _ => none

/-- The string literal (or `__func__`) of a symbol, also one that the
operand's typing kept aside (`sourceOnly`). -/
def stringData (s : State) (sym : String) : Option StringData :=
  -- (From the end: the operand's own literals are the latest.)
  s.sourceOnly.strings.findRev? (·.symbol == sym) <|> s.strings.findRev? (·.symbol == sym)

/-- The kinds of the things addresses are of, for comparing two of
different things. `__func__` is an object. -/
inductive Kind where
  | auto | label | literal | object | function
  deriving BEq

def kind (s : State) : Base → Option Kind
  | .auto _ => some .auto
  | .label .. => some .label
  | .string sym => (stringData s sym).map fun d => if d.func then .object else .literal
  | .global k => (entity s k).map fun
    | .object _ => .object
    | .function .. => .function
  | .int _ => none

/-- Whether two bases are one thing: equal, or string literals with the
same code units. -/
def same (s : State) : Base → Base → Bool
  | .string a, .string b => a == b || match stringData s a, stringData s b with
    | some d, some e => !d.func && !e.func && d.elem == e.elem && d.units == e.units
    | _, _ => false
  | p, q => p == q

/-- Whether an address of `b` is known not to be null, for its comparison
with a null pointer (and its truth). -/
def nonNull (s : State) (b : Base) : Bool :=
  match b with
  | .int v => v != 0
  | .auto _ | .label .. => true
  | .string sym => (stringData s sym).any (!·.func)
  | .global k => match entity s k with
    | some (.object g) =>
      g.linkage != .none &&
        (if g.attrs.weak then g.status == .definition
         else g.status != .declaration || g.attrs.aliasOf.isSome)
    | some (.function idx f) =>
      (s.funAux[idx]?).any (·.defined) && s.fn.all (·.name != f.name)
    | none => false

/-- Whether the truth of an address of `b` is known (true): when it is not
null (`nonNull`), and for an object declared at block scope with `static`
or `__func__`, and at file scope for an object or function that is not
weak. -/
def trueAddr (s : State) (b : Base) : Bool :=
  nonNull s b || match b with
  | .string sym => (stringData s sym).any (·.func)
  | .global k => match entity s k with
    | some (.object g) => !g.attrs.weak && (g.linkage == .none || s.fn.isNone)
    | some (.function _ f) => !f.attrs.weak && s.fn.isNone
    | none => false
  | _ => false

/-- Whether an address of `b` may be null, as an undefined weak symbol's. -/
def mayBeNull (s : State) : Base → Bool
  | .global k => weakUndefined s k
  | _ => false

/-- The comparison `a op b`, when `__builtin_constant_p` counts it as
constant (the module docstring): of pointers, or (`kind`) of integers of
that kind converted from them. -/
def cmp (s : State) (op : CmpOp) (ik : Option IntKind) (a b : Addr) : Option Bool :=
  let eqOp := op matches .eq | .ne
  let byOff (x y : Int) : Bool := match op with
    | .eq => x == y | .ne => x != y | .lt => x < y | .gt => x > y | .le => x ≤ y | .ge => x ≥ y
  let unequal : Option Bool := if eqOp then some (op == .ne) else none
  let unsigned := ik.any fun k => !s.target.isSigned k
  match a.base, b.base with
  | .int x, .int y =>
    match ik with
    | some k => some (byOff (wrapTo s.target k x) (wrapTo s.target k y))
    | none => some (byOff x y)
  | .int 0, q | q, .int 0 =>
    -- (Whether the address is the left operand.)
    let addrLeft := !(a.base matches .int _)
    let nn := nonNull s q
    match op, unsigned, addrLeft with
    | .eq, _, _ | .ne, _, _ => if nn then unequal else none
    -- An unsigned integer converted from an address, and 0.
    | .lt, true, true | .gt, true, false => some false
    | .ge, true, true | .le, true, false => some true
    | .gt, true, true | .lt, true, false => if nn then some true else none
    | .le, true, true | .ge, true, false => if nn then some false else none
    | _, _, _ => none
  | .int _, _ | _, .int _ => none
  | p, q =>
    if same s p q then do pure (byOff (← a.off) (← b.off))
    else if !eqOp then none
    else match kind s p, kind s q, p, q with
      | some .literal, some .literal, .string x, .string y =>
        -- Two string literals with different code units, of one element
        -- type, at equal offsets.
        match stringData s x, stringData s y, a.off, b.off with
        | some d, some e, some o₁, some o₂ =>
          if d.elem == e.elem && o₁ == o₂ then unequal else none
        | _, _, _, _ => none
      | some kp, some kq, _, _ =>
        if a.delta != 0 || b.delta != 0 || a.off.isNone || b.off.isNone then none
        else if kp == .auto || kq == .auto || kp == .label || kq == .label then unequal
        else if kp != kq && !(mayBeNull s p && mayBeNull s q) then unequal
        else none
      | _, _, _, _ => none

/-- The pointer `x` an integer `e` is converted from, when the integer is
of pointer width (`(unsigned long)&x`, not `(int)&x`). -/
def ptrOfInt? (s : State) (e : AExpr) : Option AExpr :=
  match e.node with
  | .conv kind x _ _ _ =>
    if kind != .toBool && x.ty.ty.isPointer &&
        (intKindOf? s e.ty.ty).any (fun k => k != .bool && (s.target.intLayout k).size == s.target.pointer.size)
    then some x else none
  | _ => none

/-- Whether `e` is a pointer, or an integer converted from one, whose
truth and comparisons this file decides. -/
def ptrish (s : State) (e : AExpr) : Bool :=
  e.ty.ty.isPointer || e.ty.ty matches .nullptr || (ptrOfInt? s e).isSome

/-- An integer-valued pointer's base, its value modulo 2^(pointer width). -/
def intBase (s : State) (v : Int) : Base :=
  .int (v % ((2 ^ (8 * s.target.pointer.size) : Nat) : Int))

/-- `d` bytes added to `a` by a subscript or member, or (`arith`) by
pointer arithmetic. -/
def Addr.plus (s : State) (a : Addr) (d : Option Int) (arith : Bool) : Option Addr :=
  match a.base with
  | .int v => d.map fun d => { base := intBase s (v + d), off := some 0 }
  | _ =>
    if arith then d.map fun d => { a with off := a.off.map (· + d), delta := a.delta + d }
    else some { a with off := do pure ((← a.off) + (← d)) }

/-- `v` as a constant of type `ty`, wrapped to it when it is an integer
type. -/
def litOf (s : State) (v : Int) (ty : QualType) (x : AExpr) : AExpr :=
  let v := match intKindOf? s ty.ty with
    | some k => wrapTo s.target k v
    | none => v
  .mk (.intConst v) ty .rvalue x.loc x.span

mutual
/-- The value of an integer constant expression, if it is one, its
truths and comparisons of addresses decided as `rewrite` does. -/
partial def intConst? (s : State) (e : AExpr) : Option Int :=
  match (evalIntConst s (rewrite s e).toAstConst).run false with
  | .ok (v, false) => some v
  | _ => none

/-- The truth of a scalar condition `c`, when it is known (`truth` for a
pointer). -/
partial def condValue (s : State) (c : AExpr) : Option Bool :=
  if ptrish s c then truth s c else (intConst? s c).map (· != 0)

/-- The address a pointer expression is, when it is one this file knows. -/
partial def addr (s : State) (e : AExpr) : Option Addr :=
  if e.ty.ty matches .nullptr then
    -- `nullptr` (an integer constant of type `nullptr_t`), not any
    -- expression of that type.
    match e.node with
    | .intConst _ => some { base := .int 0, off := some 0 }
    | _ => none
  else
  match e.node with
  | .addrOf x => match x.node with
    | .deref q false => addr s q
    | _ => lval s x
  | .conv .arrayDecay x _ _ _ | .conv .functionDecay x _ _ _ => lval s x
  | .conv .pointerToPointer x _ _ _ => addr s x
  | .conv .nullToPointer x _ _ _ =>
    if hasSideEffects x then none else some { base := .int 0, off := some 0 }
  | .conv .intToPointer x _ _ _ | .conv .cast x _ _ _ =>
    if !e.ty.ty.isPointer then none
    else if x.ty.ty.isPointer then addr s x
    else match ptrOfInt? s x with
      -- An address through an integer of pointer width and back.
      | some p => addr s p
      | none =>
        if x.ty.ty.isInteger then (intConst? s x).map fun v => { base := intBase s v, off := some 0 }
        else none
  -- A named constant: a `constexpr` pointer object or member (C23 6.6p7),
  -- which is null.
  | .conv .lvalue x _ _ _ =>
    match namedConstantT s x with
    | some (.scalar v) => addr s (.ofAst v)
    | some .zero => some { base := .int 0, off := some 0 }
    | _ => none
  -- The selected operand of a conditional whose condition is known.
  | .cond c a b => do addr s (if ← condValue s c then a else b)
  | .ptrAdd p i sz sub => do
    if hasSideEffects i then none
    (← addr s p).plus s ((intConst? s i).map fun v => (if sub then -v else v) * sz) true
  | .labelAddr f l => some { base := .label f l, off := some 0 }
  | _ => none

/-- The address of an lvalue, as `addr`. -/
partial def lval (s : State) (x : AExpr) : Option Addr :=
  match x.node with
  | .var (.local n) => some { base := .auto n, off := some 0 }
  | .var (.global k _) => some { base := .global k, off := some 0 }
  | .stringLit sym => some { base := .string sym, off := some 0 }
  | .member y c i => do (← lval s y).plus s (some (memberOffset s c i)) false
  | .deref p sub =>
    match p.node, sub with
    | .ptrAdd q i sz neg, true => do
      if hasSideEffects i then none
      (← addr s q).plus s ((intConst? s i).map fun v => (if neg then -v else v) * sz) false
    | _, _ => addr s p
  | _ => none

/-- An operand of a comparison as an address: a pointer, an integer
converted from one, or an integer constant. -/
partial def operand (s : State) (e : AExpr) : Option Addr :=
  if hasSideEffects e then none
  else if e.ty.ty.isPointer || e.ty.ty matches .nullptr then addr s e
  else match ptrOfInt? s e with
    | some p => addr s p
    | none => (intConst? s e).map fun v => { base := intBase s v, off := some 0 }

/-- The truth of a pointer (or an integer converted from one), when
`__builtin_constant_p` counts it as constant. -/
partial def truth (s : State) (e : AExpr) : Option Bool := do
  let a ← operand s e
  match a.base with
  | .int v => pure (v != 0)
  | b => if trueAddr s b then pure true else none

/-- The difference of two addresses in one object (or of two
integer-valued pointers), in bytes. -/
partial def diff (s : State) (l r : AExpr) : Option Int := do
  let a ← operand s l
  let b ← operand s r
  match a.base, b.base with
  | .int x, .int y => pure (x - y)
  | p, q =>
    guard (same s p q && !(p matches .int _) && !(q matches .int _))
    pure ((← a.off) - (← b.off))

/-- The operand of `__builtin_constant_p` with each truth and comparison
of addresses (and difference of two) replaced by its value, where the
module docstring says it is constant, and otherwise by a comma expression,
which is not; the rest as it is. The integer and arithmetic folds
(`evalIntConst`, `evalArith`) then decide the whole, never folding an
address as a static initialiser does. Only for that decision: the operand
kept is the one written. -/
partial def rewrite (s : State) (e : AExpr) : AExpr :=
  let intTy : QualType := .ofType (.int .int)
  let nonConst (ty : QualType) (x : AExpr) : AExpr :=
    .mk (.comma (litOf s 0 intTy x) (litOf s 0 intTy x)) ty .rvalue x.loc x.span
  let bool (v : Option Bool) (ty : QualType) (x : AExpr) : AExpr :=
    match v with
    | some b => litOf s (if b then 1 else 0) ty x
    | none => nonConst ty x
  -- An operand whose truth is taken.
  let cond (x : AExpr) : AExpr :=
    if ptrish s x then bool (truth s x) intTy x else rewrite s x
  let re (n : ExprNode) : AExpr := .mk n e.ty e.cat e.loc e.span
  match e.node with
  | .cmp op k l r f =>
    if ptrish s l || ptrish s r then
      let kind := if l.ty.ty.isPointer || l.ty.ty matches .nullptr then none else intKindOf? s l.ty.ty
      bool (do cmp s op kind (← operand s l) (← operand s r)) e.ty e
    else re (.cmp op k (rewrite s l) (rewrite s r) f)
  | .logNot x =>
    if ptrish s x then bool ((truth s x).map (!·)) e.ty e else re (.logNot (rewrite s x))
  | .conv .toBool x fc fa rp =>
    if ptrish s x then bool (truth s x) e.ty e else re (.conv .toBool (rewrite s x) fc fa rp)
  | .logAnd l r => re (.logAnd (cond l) (cond r))
  | .logOr l r => re (.logOr (cond l) (cond r))
  | .cond c a b => re (.cond (cond c) (rewrite s a) (rewrite s b))
  | .ptrDiff l r sz =>
    let d : Option Int := do
      let d ← diff s l r
      guard (sz != 0 && d % sz == 0)
      pure (d / sz)
    match d with
    | some v => litOf s v e.ty e
    | none => nonConst e.ty e
  | .arith op k l r f =>
    match op, ptrOfInt? s l, ptrOfInt? s r with
    | .sub, some _, some _ =>
      match diff s l r with
      | some v => litOf s v e.ty e
      | none => nonConst e.ty e
    | _, _, _ => re (.arith op k (rewrite s l) (rewrite s r) f)
  | .unary op k x => re (.unary op k (rewrite s x))
  | .conv kind x fc fa rp => re (.conv kind (rewrite s x) fc fa rp)
  | .complexPart i x => re (.complexPart i (rewrite s x))
  -- The third operand of an overflow predicate is kept as it is: only
  -- whether it has side effects matters (`evalIntConst`).
  | .builtin b@(.overflowP ..) args n f =>
    re (.builtin b (args.mapIdx fun i x => if i < 2 then rewrite s x else x) n f)
  | .builtin b args n f => re (.builtin b (args.map (rewrite s)) n f)
  | _ => e
end

end ConstantP

end LeanCFrontend.Elab
