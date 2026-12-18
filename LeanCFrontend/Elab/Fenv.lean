/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Fenv

/-!
# The scope of `#pragma STDC FENV_ACCESS ON`

The floating-point operations in the scope of `#pragma STDC FENV_ACCESS
ON` (C11 7.6.1) carry the `fenvAccess` flag (`docs/AST.md`, *The
floating-point environment*). A pragma sets the state to the end of the
translation unit or of the compound statement it starts, so every compound
statement has one state throughout. The elaborator sets the flags once a
compound statement is elaborated whose state is on and whose enclosing
state is off (`mark`), on the operations of all of its statements, the
statements and statement expressions nested in them included, but for the
compound statements nested in it whose state is off: each of those begins
with the sentinel `offSentinel`, which `mark` skips and removes. A function
body takes the state of the file's pragmas before it.

Static initialisers are not marked: they are evaluated at translation time,
rounding to nearest (C11 F.8.2), and are not in a body's statements.
-/

namespace LeanCFrontend.Elab.Fenv

open LeanCFrontend.Ast
open LeanCFrontend.Ast.Fenv

/-- The label of `offSentinel`. It is no C identifier, so no label of the
program has it. -/
def offLabel : String := "\u0000fenv.off"

/-- The first statement of a compound statement whose state is off, nested
in one whose state is on, until `mark` removes it. -/
def offSentinel : Stmt := .label offLabel .null

def isOffSentinel : Stmt → Bool
  | .label n .null => n == offLabel
  | _ => false

/-- The node with the flag set, if it is a floating-point operation
(`docs/AST.md`, *The floating-point environment*). -/
def flagNode (ty : QualType) : ExprNode → ExprNode
  | .conv k x c fe => .conv k x c (fe || floatingConv k x ty.ty)
  | .arith op k a b fe => .arith op k a b (fe || floatingArith k)
  | .cmp op k a b fe => .cmp op k a b (fe || floatingCmp k)
  | .compoundAssign op k a b ct tc fc fe => .compoundAssign op k a b ct tc fc (fe || floatingArith k)
  | .incDec pre inc a k ct fe => .incDec pre inc a k ct (fe || floatingArith k)
  | .builtin b args n fe => .builtin b args n (fe || b.floatingOp)
  | .atomicRMW (.arith op k ct tc fc fe) o v old mo =>
    .atomicRMW (.arith op k ct tc fc (fe || floatingArith k)) o v old mo
  | n => n

/-- Whether `flagNode ty n` would set the flag: `n` is a floating-point
operation (`flagged (flagNode ty n)` is `flagged n || floatingOp ty n`),
answered without building the node. -/
def floatingOp (ty : QualType) : ExprNode → Bool
  | .conv k x _ _ => floatingConv k x ty.ty
  | .arith _ k _ _ _ | .compoundAssign _ k _ _ _ _ _ _ | .incDec _ _ _ k _ _
  | .atomicRMW (.arith _ k _ _ _ _) .. => floatingArith k
  | .cmp _ k _ _ _ => floatingCmp k
  | .builtin b _ _ _ => b.floatingOp
  | _ => false

mutual
/-- Set the flag on the floating-point operations of an expression, but
for those of the statement expressions in it whose state is off. -/
partial def markE : Expr → Expr
  | .mk n ty cat loc => .mk (flagNode ty (markN n)) ty cat loc

partial def markN : ExprNode → ExprNode
  | n@(.var _) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst _ _) | n@(.stringLit _)
  | n@(.atomicFence _) | n@(.atomicSignalFence _) | n@(.sizeofType ..) | n@(.alignofType ..) => n
  | .conv k e c fe => .conv k (markE e) c fe
  | .vlaSizeof t e => .vlaSizeof t (markE e)
  | .unary op k e => .unary op k (markE e)
  | .logNot e => .logNot (markE e)
  | .arith op k a b fe => .arith op k (markE a) (markE b) fe
  | .cmp op k a b fe => .cmp op k (markE a) (markE b) fe
  | .ptrAdd p i sz sub => .ptrAdd (markE p) (markE i) sz sub
  | .ptrDiff a b sz => .ptrDiff (markE a) (markE b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (markE p) (markE i) (markE sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (markE a) (markE b) (markE sz)
  | .logAnd a b => .logAnd (markE a) (markE b)
  | .logOr a b => .logOr (markE a) (markE b)
  | .cond c a b => .cond (markE c) (markE a) (markE b)
  | .comma a b => .comma (markE a) (markE b)
  | .deref e s => .deref (markE e) s
  | .addrOf e => .addrOf (markE e)
  | .member e c i => .member (markE e) c i
  | .bitField e c i => .bitField (markE e) c i
  | .complexPart im e => .complexPart im (markE e)
  | .assign a b => .assign (markE a) (markE b)
  | .compoundAssign op k a b ct tc fc fe => .compoundAssign op k (markE a) (markE b) ct tc fc fe
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (markE a) (markE i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (markE a) (markE p) sz fc
  | .incDec pre inc e k ct fe => .incDec pre inc (markE e) k ct fe
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (markE e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (markE a) (markE i) (markE sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (markE e) (markE sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (markE x) (markE r)
  | .call fn args ft g => .call (markE fn) (args.map markE) ft g
  | .builtin b args n fe => .builtin b (args.map markE) n fe
  | .vaArg e => .vaArg (markE e)
  | .compoundLit n steps => .compoundLit n (steps.map markStep)
  | .stmtExpr ls body v =>
    if body[0]?.any isOffSentinel then .stmtExpr ls (body.extract 1 body.size) v
    else .stmtExpr ls (body.map markS) (v.map markE)
  | .atomicLoad o mo bf => .atomicLoad (markE o) mo bf
  | .atomicStore o v mo bf => .atomicStore (markE o) (markE v) mo bf
  | .atomicExchange o v mo bf => .atomicExchange (markE o) (markE v) mo bf
  | .atomicRMW op o v old mo => .atomicRMW op (markE o) (markE v) old mo
  | .atomicCompareExchange o e d w s f bf wb => .atomicCompareExchange (markE o) (markE e) (markE d) w s f bf wb

partial def markStep : InitStep → InitStep
  | .store p v => .store p (markE v)
  | s => s

/-- Set the flag on the floating-point operations of a statement, but for
those of the compound statements in it whose state is off. -/
partial def markS : Stmt → Stmt
  | .expr e => .expr (markE e)
  | .init n steps => .init n (steps.map markStep)
  | .block ls b =>
    if b[0]?.any isOffSentinel then .block ls (b.extract 1 b.size) else .block ls (b.map markS)
  | .ite c t e => .ite (markE c) (markS t) (markS e)
  | .while c b => .while (markE c) (markS b)
  | .doWhile b c => .doWhile (markS b) (markE c)
  | .for c st b i => .for (c.map markE) (st.map markE) (markS b) i
  | .switch e b => .switch (markE e) (markS b)
  | .case lo hi s => .case lo hi (markS s)
  | .default s => .default (markS s)
  | .label n s => .label n (markS s)
  | .ret e => .ret (e.map markE)
  | .vlaBound b e => .vlaBound b (markE e)
  | .vlaAlloc x e al => .vlaAlloc x (markE e) al
  | .vlaExit ns j => .vlaExit ns (markS j)
  | .asm info outs ins => .asm info (outs.map markE) (ins.map markE)
  | s => s
end

/-- Set the flags in the statements of a compound statement (or function
body, or statement expression) whose state is on. -/
def mark (ss : Array Stmt) : Array Stmt := ss.map markS

/-- Whether a node carries the `fenvAccess` flag. -/
def flagged : ExprNode → Bool
  | .conv _ _ _ fe | .arith _ _ _ _ fe | .cmp _ _ _ _ fe | .compoundAssign _ _ _ _ _ _ _ fe
  | .incDec _ _ _ _ _ fe | .builtin _ _ _ fe | .atomicRMW (.arith _ _ _ _ _ fe) .. => fe
  | _ => false

/-! ## Operands that `--emit=c` protects from GCC

GCC (which ignores the pragma) folds an operation on constants rounding to
nearest, and drops a floating-point operation whose value is unused, with
its exceptions. So `--emit=c` prints a constant operand of an operation with
the flag as the read of a `static const volatile` object (`pureConst`),
and an operation with the flag whose value is discarded or used where GCC
may fold it away as a statement expression storing it to a `volatile`
object and reading it back (`sinkOf?`), or, in a parameter declarator, as
an assignment to a file-scope `volatile` object (`declSinkOf?`). -/

/-- Whether an expression is a constant of arithmetic type computed
without floating-point operations with the flag, reads, calls or side
effects: the static initialiser of an object, evaluated as it is. -/
partial def pureConst (e : Expr) : Bool :=
  (match e.ty.ty with
   | .int _ | .enum _ | .float _ | .complex _ => true
   | _ => false) && go e
where
  go (e : Expr) : Bool :=
    match e.node with
    | .intConst _ | .floatConst _ | .complexConst .. | .sizeofType .. | .alignofType .. => true
    | .unary _ _ x | .logNot x => go x
    | .arith _ _ a b fe | .cmp _ _ a b fe => !fe && go a && go b
    | .conv k x _ fe =>
      !fe && !(k matches .lvalue | .arrayDecay | .functionDecay | .toVoid) && go x
    | .logAnd a b | .logOr a b => go a && go b
    | .cond c a b => go c && go a && go b
    | _ => false

/-- The prefix of the names of the `volatile` objects of `sinkOf?`. -/
def sinkPrefix : String := "__lcf_fenv_r"

/-- The operation of a statement expression `({ volatile T n; n = x; n;
})` that `--emit=c` prints for the operation `x` (`n` a `sinkPrefix`
name; its declaration is `init n #[]`). -/
def sinkOf? : ExprNode → Option Expr
  | .stmtExpr #[n] #[.init d #[], .expr (.mk (.assign (.mk (.var (.local m)) _ _ _) x) _ _ _)]
      (some (.mk (.conv .lvalue (.mk (.var (.local k)) _ _ _) _ _) _ _ _)) =>
    if n == d && n == m && m == k && n.startsWith sinkPrefix then
      match x.node with
      | .conv .assign y _ _ => some y
      | _ => some x
    else none
  | _ => none

/-- The prefix of the names of the file-scope `volatile` objects of
`declSinkOf?`. -/
def declSinkPrefix : String := "__lcf_fenv_s"

/-- The prefix of the names of the file-scope thread-local `volatile`
objects that `--emit=c` stores a parameter's bound to in its declarator,
for the body to read back (a split parameter's bound over elements of size
0, whose dimension is 0 / 0, #207); `declSinkOf?` reads such a store as its
size expression. -/
def boundStorePrefix : String := "__lcf_bound_s"

/-- Whether a file-scope object is one `--emit=c` generates for
`declSinkOf?` (a `declSinkPrefix` or `boundStorePrefix` object): its C
name, which is its symbol (an object with another name `__asm__`-labelled
so is the program's own), has the prefix, and it is a thread-local
`volatile` object with internal linkage and no initialiser. -/
def isDeclSlot (g : GlobalVar) : Bool :=
  g.name == g.symbol && (g.name.startsWith declSinkPrefix || g.name.startsWith boundStorePrefix) &&
    g.linkage == .internal && g.threadLocal && g.type.quals.volatile && g.init.isNone

/-- `isDeclSlot` of the object with the symbol `s` in `gs`. -/
def declSlot (gs : Array GlobalVar) (s : String) : Bool :=
  (s.startsWith declSinkPrefix || s.startsWith boundStorePrefix) && gs.any (fun g => g.symbol == s && isDeclSlot g)

/-- The object of an assignment to a `boundStorePrefix` object that
`slot` accepts (`declSlot`). -/
def boundStoreOf? (slot : String → Bool) : ExprNode → Option String
  | .assign (.mk (.var (.global s _)) _ _ _) _ =>
    if s.startsWith boundStorePrefix && slot s then some s else none
  | _ => none

/-- The operation of an assignment `(n = x)` to a file-scope `volatile`
object `n` (a `declSinkPrefix` name, or a `boundStorePrefix` one, that
`slot` accepts, `declSlot`) that `--emit=c` prints for the operation `x`
in a parameter declarator, where a statement expression (`sinkOf?`) cannot
be. -/
def declSinkOf? (slot : String → Bool) : ExprNode → Option Expr
  | .assign (.mk (.var (.global s _)) _ _ _) x =>
    if (s.startsWith declSinkPrefix || s.startsWith boundStorePrefix) && slot s then
      match x.node with
      | .conv .assign y _ _ => some y
      | _ => some x
    else none
  | _ => none

/-- Whether the assignment of a statement expression of the shape of
`sinkOf?` converts its operand with the flag: the conversion `sinkOf?`
drops, which `anyFlagged` must still count (in a source written with that
shape, it can be the function's only operation with the flag). -/
def sinkConvFlagged : ExprNode → Bool
  | .stmtExpr _ #[_, .expr (.mk (.assign _ x) _ _ _)] _ =>
    match x.node with
    | .conv .assign _ _ fe => fe
    | _ => false
  | _ => false

/-! ## The state of a scope, from its operations

`--emit=c` writes the pragmas again from the flags: the state of a compound
statement (or statement expression) is on if one of its own operations (not
those of the compound statements, statement expressions and bodies of
selection and iteration statements nested in it) has the flag, off if one of them is a floating-point operation without it,
and that of the enclosing scope if it has none. -/

/-- Evidence about the state: (some operation is flagged, some
floating-point operation is not). With `deep`, the nested scopes count. -/
abbrev Evidence := Bool × Bool

mutual
partial def evE (deep : Bool) (e : Expr) (acc : Evidence) : Evidence :=
  let fl := flagged e.node
  -- (A new pair only when the evidence changes, not for every node.)
  let acc := if fl then (if acc.1 then acc else (true, acc.2))
    else if !acc.2 && floatingOp e.ty e.node then (acc.1, true) else acc
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType ..
  | .atomicFence _ | .atomicSignalFence _ => acc
  | .vlaSizeof _ x | .conv _ x _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _
  | .atomicLoad x _ _ => evE deep x acc
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b => evE deep b (evE deep a acc)
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _
  | .atomicCompareExchange c a b .. => evE deep b (evE deep a (evE deep c acc))
  | .call f args _ _ => args.foldl (fun acc x => evE deep x acc) (evE deep f acc)
  | .builtin _ args _ _ => args.foldl (fun acc x => evE deep x acc) acc
  | .compoundLit _ steps => steps.foldl (fun acc s => evStep deep s acc) acc
  | .stmtExpr _ body v =>
    -- (The statement expression of `sinkOf?` is no scope of its own.)
    -- (Deep, as `anyFlagged` walks, it counts the assignment's conversion
    -- that `sinkOf?` drops: `sinkConvFlagged`.)
    if let some x := sinkOf? e.node then
      evE deep x (if deep && !acc.1 && sinkConvFlagged e.node then (true, acc.2) else acc)
    else
    if !deep then acc else
    let acc := body.foldl (fun acc s => evS deep s acc) acc
    match v with
    | some x => evE deep x acc
    | none => acc

partial def evStep (deep : Bool) (s : InitStep) (acc : Evidence) : Evidence :=
  match s with
  | .store _ e => evE deep e acc
  | _ => acc

partial def evS (deep : Bool) (s : Stmt) (acc : Evidence) : Evidence :=
  -- The body of a selection or iteration statement, which `--emit=c`
  -- prints as a compound statement, is a nested scope.
  let sub (b : Stmt) (acc : Evidence) : Evidence := if deep then evS deep b acc else acc
  match s with
  | .expr e => evE deep e acc
  | .init _ steps => steps.foldl (fun acc s => evStep deep s acc) acc
  | .block _ body => if deep then body.foldl (fun acc s => evS deep s acc) acc else acc
  | .ite c a b => sub b (sub a (evE deep c acc))
  | .while c b | .doWhile b c => sub b (evE deep c acc)
  | .for c st b _ =>
    let acc := match c with | some c => evE deep c acc | none => acc
    let acc := match st with | some x => evE deep x acc | none => acc
    sub b acc
  | .switch e b => sub b (evE deep e acc)
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => evS deep s acc
  | .ret (some e) | .vlaBound _ e | .vlaAlloc _ e _ => evE deep e acc
  | .asm _ outs ins => ins.foldl (fun acc e => evE deep e acc) (outs.foldl (fun acc e => evE deep e acc) acc)
  | _ => acc
end

/-- The state of a scope whose own statements are `ss` (and value `v`),
in an enclosing scope whose state is `outer`. -/
def scopeState (outer : Bool) (ss : Array Stmt) (v : Option Expr := none) : Bool :=
  let acc := ss.foldl (fun acc s => evS false s acc) (false, false)
  let acc := match v with
    | some x => evE false x acc
    | none => acc
  if acc.1 then true else if acc.2 then false else outer

/-- Whether some operation of the statements has the flag. -/
def anyFlagged (ss : Array Stmt) : Bool :=
  (ss.foldl (fun acc s => evS true s acc) (false, false)).1

end LeanCFrontend.Elab.Fenv
