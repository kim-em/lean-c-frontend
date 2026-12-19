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
decides later, after optimisation, and says 1 more often):

- two integer-valued pointers (a null pointer is 0) compare as their values;
- an address and a null pointer are unequal (and an address is true) when
  the address cannot be null: that of an automatic object, a label, a
  string literal, or an object or function, not weak, that the unit has
  defined so far (an object with static or thread storage, tentatively
  defined or an alias, but not one declared at block scope with `static`,
  nor an `extern` one not yet defined; a function whose body is complete,
  so not the one being defined), at any offset;
- two addresses in one object (one function, one label, or string
  literals with the same code units, which GCC merges) compare, with any
  operator, as their offsets do, when both are known;
- two addresses of different things are unequal, when the offset of each
  is known and neither adds a nonzero offset by pointer arithmetic
  (`&a[4]` and `&s.m` do not, `&x + 1` does, `&x + 0` does not), if one is
  an automatic object or a label, or they are of different kinds among
  objects, functions and string literals (weak symbols included), or two
  string literals with different code units, each at its start; never
  two objects or two functions with static or thread storage, such as two
  declarations that share an `__asm__` label (which GCC treats as
  distinct objects, `docs/AST.md`, *Objects*), nor in an ordered
  comparison;
- an integer of pointer width converted from an address compares, and has
  a truth, as the address does, and the difference of two in one object
  is known, as the difference of two pointers into one object is.

Anything else of addresses is not constant, nor are GCC's folds of
operands that need no addresses (`x * 0`, `x || 1`, `e == e` for the same
expression `e`), which the frontend does not make. GCC's folding of the
address of an object or function the unit has not defined also depends on
what the unit did before: after a comparison of `&e` with another address,
`&e == 0` folds, and at file scope the first truth of it (`!&e`) folds,
and later ones do not. The frontend follows a unit without that history,
where the first comparison with a null pointer does not fold, and counts
no truth or null comparison of such an address as constant. -/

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
not known), and whether pointer arithmetic other than by 0 computed it
(`&x + 1`; not a subscript or a member, `&a[1]`, `&s.m`). -/
structure Addr where
  base : Base
  off : Option Int
  arith : Bool := false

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
  s.strings.find? (·.symbol == sym) <|> s.sourceOnly.strings.find? (·.symbol == sym)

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

/-- Whether an address of `b` is known not to be null, for its truth and
its comparison with a null pointer. -/
def nonNull (s : State) (b : Base) : Bool :=
  match b with
  | .int v => v != 0
  | .auto _ | .label .. => true
  | .string sym => (stringData s sym).any (!·.func)
  | .global k => match entity s k with
    | some (.object g) =>
      !g.attrs.weak && g.linkage != .none &&
        (g.status != .declaration || g.attrs.aliasOf.isSome)
    | some (.function idx f) =>
      !f.attrs.weak &&
        (s.funAux[idx]?).any (·.defined) && s.fn.all (·.name != f.name)
    | none => false

/-- The value of an integer constant expression, if it is one. -/
def intConst? (s : State) (e : AExpr) : Option Int :=
  match (evalIntConst s e.toAstConst).run false with
  | .ok (v, false) => some v
  | _ => none

/-- An integer-valued pointer's base, its value modulo 2^(pointer width). -/
def intBase (s : State) (v : Int) : Base :=
  .int (v % ((2 ^ (8 * s.target.pointer.size) : Nat) : Int))

/-- `d` bytes added to `a` by a subscript or member (`arith` false) or by
pointer arithmetic. -/
def Addr.plus (s : State) (a : Addr) (d : Option Int) (arith : Bool) : Option Addr :=
  match a.base with
  | .int v => d.map fun d => { base := intBase s (v + d), off := some 0, arith := a.arith }
  | _ => some { a with off := do pure ((← a.off) + (← d)), arith := a.arith || (arith && d != some 0) }

mutual
/-- The address a pointer expression is, when it is one this file knows. -/
partial def addr (s : State) (e : AExpr) : Option Addr :=
  if e.ty.ty matches .nullptr then some { base := .int 0, off := some 0 } else
  match e.node with
  | .addrOf x => match x.node with
    | .deref q false => addr s q
    | _ => lval s x
  | .conv .arrayDecay x _ _ | .conv .functionDecay x _ _ => lval s x
  | .conv .pointerToPointer x _ _ => addr s x
  | .conv .nullToPointer _ _ _ => some { base := .int 0, off := some 0 }
  | .conv .intToPointer x _ _ => (intConst? s x).map fun v => { base := intBase s v, off := some 0 }
  | .conv .cast x _ _ =>
    if !e.ty.ty.isPointer then none
    else if x.ty.ty.isPointer then addr s x
    else if x.ty.ty.isInteger then (intConst? s x).map fun v => { base := intBase s v, off := some 0 }
    else none
  | .ptrAdd p i sz sub => do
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
      (← addr s q).plus s ((intConst? s i).map fun v => (if neg then -v else v) * sz) false
    | _, _ => addr s p
  | _ => none
end

/-- The pointer `x` an integer `e` is converted from, when the integer is
of pointer width (`(unsigned long)&x`, not `(int)&x`). -/
def ptrOfInt? (s : State) (e : AExpr) : Option AExpr :=
  match e.node with
  | .conv kind x _ _ =>
    if kind != .toBool && x.ty.ty.isPointer &&
        (intKindOf? s e.ty.ty).any (fun k => k != .bool && (s.target.intLayout k).size == s.target.pointer.size)
    then some x else none
  | _ => none

/-- Whether `e` is a pointer, or an integer converted from one, whose
truth and comparisons this file decides. -/
def ptrish (s : State) (e : AExpr) : Bool :=
  e.ty.ty.isPointer || e.ty.ty matches .nullptr || (ptrOfInt? s e).isSome

/-- An operand of a comparison as an address: a pointer, an integer
converted from one, or an integer constant. -/
def operand (s : State) (e : AExpr) : Option Addr :=
  if e.ty.ty.isPointer || e.ty.ty matches .nullptr then addr s e
  else match ptrOfInt? s e with
    | some p => addr s p
    | none => (intConst? s e).map fun v => { base := intBase s v, off := some 0 }

/-- The comparison `a op b`, when `__builtin_constant_p` counts it as
constant (the module docstring). -/
def cmp (s : State) (op : CmpOp) (a b : Addr) : Option Bool :=
  let eqOp := op matches .eq | .ne
  let byOff (x y : Int) : Bool := match op with
    | .eq => x == y | .ne => x != y | .lt => x < y | .gt => x > y | .le => x ≤ y | .ge => x ≥ y
  let unequal : Option Bool := if eqOp then some (op == .ne) else none
  match a.base, b.base with
  | .int x, .int y => some (byOff x y)
  | .int 0, q | q, .int 0 => if nonNull s q then unequal else none
  | .int _, _ | _, .int _ => none
  | p, q =>
    if same s p q then do pure (byOff (← a.off) (← b.off))
    else if !eqOp || a.arith || b.arith || a.off.isNone || b.off.isNone then none
    else match kind s p, kind s q with
      | some kp, some kq =>
        if kp == .auto || kq == .auto || kp == .label || kq == .label || kp != kq then unequal
        else match p, q with
          -- Two string literals with different code units, each at its
          -- start, of one element type.
          | .string x, .string y =>
            match stringData s x, stringData s y with
            | some d, some e =>
              if kp == .literal && a.off == some 0 && b.off == some 0 && d.elem == e.elem then unequal
              else none
            | _, _ => none
          | _, _ => none
      | _, _ => none

/-- The truth of a pointer (or an integer converted from one), when
`__builtin_constant_p` counts it as constant. -/
def truth (s : State) (e : AExpr) : Option Bool := do
  let a ← operand s e
  match a.base with
  | .int v => pure (v != 0)
  | b => if nonNull s b then pure true else none

/-- The operand of `__builtin_constant_p` with each truth and comparison
of addresses (and difference of two) replaced by its value, where the
module docstring says it is constant, and otherwise by a comma expression,
which is not; the rest as it is. The integer and arithmetic folds
(`evalIntConst`, `evalArith`) then decide the whole, never folding an
address as a static initialiser does. Only for that decision: the operand
kept is the one written. -/
partial def rewrite (s : State) (e : AExpr) : AExpr :=
  let intTy : QualType := .ofType (.int .int)
  let lit (v : Int) (ty : QualType) (x : AExpr) : AExpr := .mk (.intConst v) ty .rvalue x.loc x.span
  let nonConst (ty : QualType) (x : AExpr) : AExpr :=
    .mk (.comma (lit 0 intTy x) (lit 0 intTy x)) ty .rvalue x.loc x.span
  let bool (v : Option Bool) (ty : QualType) (x : AExpr) : AExpr :=
    match v with
    | some b => lit (if b then 1 else 0) ty x
    | none => nonConst ty x
  -- An operand whose truth is taken.
  let cond (x : AExpr) : AExpr :=
    if ptrish s x then bool (truth s x) intTy x else rewrite s x
  let re (n : ExprNode) : AExpr := .mk n e.ty e.cat e.loc e.span
  match e.node with
  | .cmp op k l r f =>
    if ptrish s l || ptrish s r then
      bool (do cmp s op (← operand s l) (← operand s r)) e.ty e
    else re (.cmp op k (rewrite s l) (rewrite s r) f)
  | .logNot x =>
    if ptrish s x then bool ((truth s x).map (!·)) e.ty e else re (.logNot (rewrite s x))
  | .conv .toBool x fc fa =>
    if ptrish s x then bool (truth s x) e.ty e else re (.conv .toBool (rewrite s x) fc fa)
  | .logAnd l r => re (.logAnd (cond l) (cond r))
  | .logOr l r => re (.logOr (cond l) (cond r))
  | .cond c a b => re (.cond (cond c) (rewrite s a) (rewrite s b))
  | .ptrDiff l r sz =>
    let d : Option Int := do
      let a ← addr s l
      let b ← addr s r
      guard (same s a.base b.base && sz != 0)
      let d := (← a.off) - (← b.off)
      guard (d % sz == 0)
      pure (d / sz)
    match d with
    | some v => lit v e.ty e
    | none => nonConst e.ty e
  | .arith op k l r f =>
    match op, ptrOfInt? s l, ptrOfInt? s r with
    | .sub, some p, some q =>
      let d : Option Int := do
        let a ← addr s p
        let b ← addr s q
        guard (same s a.base b.base)
        pure ((← a.off) - (← b.off))
      match d with
      | some v => lit v e.ty e
      | none => nonConst e.ty e
    | _, _, _ => re (.arith op k (rewrite s l) (rewrite s r) f)
  | .unary op k x => re (.unary op k (rewrite s x))
  | .conv kind x fc fa => re (.conv kind (rewrite s x) fc fa)
  | .complexPart i x => re (.complexPart i (rewrite s x))
  | .builtin b args n f => re (.builtin b (args.map (rewrite s)) n f)
  | _ => e

end ConstantP

end LeanCFrontend.Elab
