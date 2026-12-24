/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Libc
import LeanCFrontend.Float.Complex
import LeanCFrontend.Ast.TypeMemo

/-!
# The interpreter: expressions, statements and calls

`evalRV` evaluates an expression to a value and `evalLV` an lvalue to the
object it designates; `exec` runs a statement. The meaning of each node is
that of `docs/AST.md`; the choices this interpreter makes where C leaves
one open are in `docs/INTERP.md`.
-/

namespace LeanCFrontend.Interp

open Ast

/-- An lvalue: the object's address, its type, the alignment an access
needs, and for a bit-field its layout (the address is then that of the
containing structure). -/
structure LVal where
  ptr : Ptr
  ty : QualType
  align : Nat
  bf : Option BitFieldLayout := none
  /-- For an array that is a subobject whose bounds are enforced (see
  `Ptr.addr`), its byte range in its allocation: pointers from its decay
  carry it. -/
  ext : Option (Int × Int) := none
  /-- For a part of a complex object (`__real__`, `__imag__`): its offset in
  that object, and the object's type. -/
  partOf : Option (Nat × CType) := none
  /-- Whether an access through it may be to the representation of another
  object (`lvRepr` of the lvalue written, `Touch.repr`): set for an lvalue
  not known from its syntax to designate a declared object. -/
  repr : Bool := true
  /-- Whether the lvalue written designates a part of a complex object
  (`isPartLv`, `TouchKind.part`). -/
  part : Bool := false
  /-- Whether it is a member of a `may_alias` structure or union
  (`Composite.mayAlias`), at any depth: GCC exempts an access through it
  from the effective-type rule, as one through an lvalue of a `may_alias`
  type (`Quals.mayAlias`; docs/INTERP.md). -/
  mayAlias : Bool := false
  deriving Inhabited

/-- The result of one operand evaluation. -/
structure Ev where
  lv : Option LVal := none
  v : Value := .void
  deriving Inhabited

inductive Flow where
  | normal
  | brk
  | cont
  | ret (v : Value)
  | goto (label : String)
  deriving Inhabited

/-- A jump target being sought inside a statement. -/
inductive Seek where
  | label (name : String)
  | caseV (v : Int)
  | dflt
  deriving BEq, Inhabited

def ptrOffset (p : Ptr) (d : Int) : Ptr :=
  match p with
  | .addr a o b => .addr a (o + d) b
  | .int n => .int (((n : Int) + d).toNat)
  | .null => if d == 0 then .null else .int d.toNat

/-- Whether a type has a variable length array type in it (through array
element types only: the other derivations have constant sizes). -/
partial def hasVariableLen : CType → Bool
  | .array e n => n matches .variable _ || hasVariableLen e.ty
  | _ => false

/-- The element count a hidden bound of the current function holds
(C11 6.7.6.2p5: set once, when its declaration is reached). -/
def boundValue (b : String) (loc : SrcPos := default) : M Nat := do
  let s ← get
  let some id := s.frame.locals[b]? | internal loc s!"the bound '{b}' is not live"
  let a ← getAlloc id
  if !a.live then internal loc s!"the bound '{b}' is not live"
  let n := (s.ctx.target.intLayout s.ctx.target.sizeT).size
  let bs ← readBytes id 0 n
  match ← decode (.int s.ctx.target.sizeT) bs loc with
  | .int v => return v.toNat
  | _ => internal loc s!"the bound '{b}' is not set"

/-- The size of a type; a variable length array's is its bounds' values
times its element size. -/
partial def typeSize (ty : CType) : M Nat := do
  let s ← get
  if !hasVariableLen ty then return sizeOf s.ctx.prog s.ctx.target ty
  match ty with
  | .array e (.variable b) => return (← boundValue b) * (← typeSize e.ty)
  | .array e (.fixed n) => return n * (← typeSize e.ty)
  | _ => return 0

def typeAlign (ty : CType) : M Nat := do
  let s ← get
  return alignOf s.ctx.prog s.ctx.target ty

/-- The alignment an access through a named object, the allocation `id`,
of type `ty` requires: its type's, or the object's own when an `aligned`
attribute lowered it below that (#350), as GCC accesses the object. -/
def varAlign (id : AllocId) (ty : CType) : M Nat := do
  let a ← typeAlign ty
  match (← get).mem[id]? with
  | some al => return min a (max al.align 1)
  | none => return a

def getComposite (id : CompositeId) (loc : SrcPos) : M Composite := do
  match (← prog).composites[id]? with
  | some c => return c
  | none => internal loc s!"no composite {id}"

def getMember (c : CompositeId) (i : Nat) (loc : SrcPos) : M (Composite × Member) := do
  let comp ← getComposite c loc
  match comp.members[i]? with
  | some m => return (comp, m)
  | none => internal loc s!"no member {i} in composite {c}"

/-! ## Static properties of expressions -/

/-- The callee symbol of a direct call. -/
def directCallee? (fn : Expr) : Option String :=
  match fn.node with
  | .conv .functionDecay x _ _ _ => match x.node with
    | .var (.global s _) => some s
    | _ => none
  | _ => none

/-- The pointer object `x` of a call `free(x)` of the libc model (the
program does not define `free`), its argument the lvalue conversion of
`x` (an atomic load, for an atomic `x`), possibly converted to another
pointer type (`void *`), and whether it is. Its read may give a pointer to
freed memory, which `free` then reports as `double-free`, the more helpful
diagnosis, rather than the read as `use-after-free` (docs/INTERP.md,
*Pointers to dead objects*). -/
def freeArg? (ctx : Ctx) (fn : Expr) (args : Array Expr) : Option (Expr × Bool) := do
  guard (directCallee? fn == some "free")
  if let some idx := ctx.funBySymbol["free"]? then
    guard ((ctx.prog.functions[idx]?.bind (·.body)).isNone)
  let #[a] := args | none
  let (a, converted) := match a.node with
    | .conv .pointerToPointer y _ _ _ => (y, true)
    | _ => (a, false)
  let x ← match a.node with
    | .conv .lvalue x _ _ _ => some x
    | .atomicLoad x _ false => some x
    | _ => none
  guard (x.ty.ty.nonAtomic matches .pointer _)
  return (x, converted)

/-- What is evaluated of the third operand of `overflowP` when it has side
effects (GCC evaluates them, not its value): the left operand of a comma
whose right one has none, the pointer of a non-volatile `*p`, or else the
whole operand. -/
def overflowWitnessEffects (c : Expr) : Expr :=
  match c with
  | .mk (.comma l r) _ _ _ => if r.effectFree then l else c
  | .mk (.conv .lvalue (.mk (.deref p _) X _ _) _ _ _) _ _ _ => if X.quals.volatile then c else p
  | _ => c

mutual
/-- Whether evaluating `e` may call a function (or run statements) whose
effects could be observed: calls of functions in `pure` don't count. -/
def mayCall (pure : Std.HashSet String) (ex : Expr) : Bool :=
  match _h : ex.node with
  | .call fn args _ _ =>
    (match directCallee? fn with
      | some s => !pure.contains s
      | none => true) || args.attach.any fun ⟨x, _⟩ => mayCall pure x
  | .stmtExpr .. => true
  -- The operand of `objectSize` is not evaluated, nor an operand of
  -- `overflowP` without side effects (`Fuel.builtin`).
  -- `__builtin_trap` ends the run, so its place among the calls of
  -- pure functions, which may end it with undefined behaviour, matters.
  | .builtin b args _ _ => b == .memcpy || b == .embedder || b == .trap ||
    (!(b matches .objectSize ..) && args.attach.any fun ⟨x, _⟩ =>
      !((b matches .overflowP ..) && x.effectFree) && mayCall pure x)
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ =>
    mayCall pure x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .vlaBoundExpr _ a b
  | .vmPtrIncDec _ _ a b => mayCall pure a || mayCall pure b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _ =>
    mayCall pure c || mayCall pure a || mayCall pure b
  | .compoundLit _ steps => steps.attach.any fun ⟨st, _⟩ => stepMayCall pure st
  | .atomicLoad x _ _ => mayCall pure x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => mayCall pure a || mayCall pure b
  | .atomicCompareExchange a b c .. => mayCall pure a || mayCall pure b || mayCall pure c
  | .atomicFence _ | .atomicSignalFence _ => false
termination_by SizeOf.sizeOf ex
decreasing_by
  all_goals
    have := Ast.Expr.sizeOf_node_lt ex
    rw [_h] at this
    simp at this
    first | omega | (have := Array.sizeOf_lt_of_mem (by assumption); omega)

def stepMayCall (pure : Std.HashSet String) (st : InitStep) : Bool :=
  match st with
  | .store _ e => mayCall pure e
  | _ => false
termination_by SizeOf.sizeOf st
end

mutual
/-- Whether evaluating `e` may access a member of a union or a bit-field
(`.member` of a union, `.bitField`), outside the bodies of statement
expressions and called functions. Unsequenced accesses to overlapping
members of a union of different layouts, and to a bit-field and the bytes
holding it, are not to the same scalar object (`sameObject`), so their order
can be observed even without a call (`chooseOrder`). -/
def touchesUnion (comps : Array Composite) (ex : Expr) : Bool :=
  match _h : ex.node with
  | .member x c _ => (comps[c]?.any (·.isUnion)) || touchesUnion comps x
  | .bitField .. => true
  | .call fn args _ _ => touchesUnion comps fn || args.attach.any fun ⟨x, _⟩ => touchesUnion comps x
  -- The operands that are not evaluated (`Fuel.builtin`): that of
  -- `objectSize`, and the third of `overflowP` when it has no effect.
  | .builtin (.overflowP ..) ⟨[a, b, c]⟩ _ _ =>
    touchesUnion comps a || touchesUnion comps b || (!c.effectFree && touchesUnion comps c)
  | .builtin b args _ _ => !(b matches .objectSize ..) && args.attach.any fun ⟨x, _⟩ =>
      touchesUnion comps x
  | .stmtExpr .. => false
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType ..
  | .labelAddr .. => false
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x
  | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ =>
    touchesUnion comps x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .vlaBoundExpr _ a b
  | .vmPtrIncDec _ _ a b => touchesUnion comps a || touchesUnion comps b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _ =>
    touchesUnion comps c || touchesUnion comps a || touchesUnion comps b
  | .compoundLit _ steps => steps.attach.any fun ⟨st, _⟩ => stepTouchesUnion comps st
  | .atomicLoad x _ _ => touchesUnion comps x
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => touchesUnion comps a || touchesUnion comps b
  | .atomicCompareExchange a b c .. => touchesUnion comps a || touchesUnion comps b || touchesUnion comps c
  | .atomicFence _ | .atomicSignalFence _ => false
termination_by SizeOf.sizeOf ex
decreasing_by
  all_goals
    have := Ast.Expr.sizeOf_node_lt ex
    rw [_h] at this
    simp at this
    first | omega | (have := Array.sizeOf_lt_of_mem (by assumption); omega)

def stepTouchesUnion (comps : Array Composite) (st : InitStep) : Bool :=
  match st with
  | .store _ e => touchesUnion comps e
  | _ => false
termination_by SizeOf.sizeOf st
end

mutual
/-- Whether `e` only computes the address of an automatic object of the
function (or of a subobject of one). -/
partial def localAddr (pure : Std.HashSet String) (e : Expr) : Bool :=
  match e.node with
  | .conv .arrayDecay x _ _ _ | .addrOf x => localPath pure x
  | .ptrAdd p i _ _ => localAddr pure p && exprPure pure i
  | _ => false

partial def localPath (pure : Std.HashSet String) (e : Expr) : Bool :=
  match e.node with
  | .var (.local _) | .compoundLit .. => true
  | .member x _ _ | .bitField x _ _ | .complexPart _ x => localPath pure x
  | .deref p _ => localAddr pure p
  | _ => false

/-- Whether evaluating `e` touches only the function's own automatic
objects and calls only functions in `pure`. -/
partial def exprPure (pure : Std.HashSet String) (e : Expr) : Bool :=
  match e.node with
  | .var (.global _ _) => (e.ty.ty matches .function _)
  | .var (.local _) | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. => true
  | .deref p _ => localAddr pure p
  | .call fn args _ _ =>
    (match directCallee? fn with
      | some s => pure.contains s
      | none => false) && args.all (exprPure pure)
  | .builtin (.objectSize ..) _ _ _ => true
  | .builtin b args _ _ =>
    (match b with
      | .bswap _ | .clz _ | .ctz _ | .popcount _ | .fabs | .sqrt | .elementwise _ | .complex
      | .toIntegral _ | .copysign | .overflowP ..
      | .vaArgPackLen => true
      | _ => false) && args.all (exprPure pure)
  | .vaArg _ => false
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => exprPure pure x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .vlaBoundExpr _ a b
  | .vmPtrIncDec _ _ a b => exprPure pure a && exprPure pure b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _ =>
    exprPure pure c && exprPure pure a && exprPure pure b
  | .compoundLit _ steps => steps.all (stepPure pure)
  | .stmtExpr _ body v => body.all (stmtPure pure) && (v.map (exprPure pure)).getD true
  -- Atomic operations are treated as observable accesses.
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => false

partial def stepPure (pure : Std.HashSet String) : InitStep → Bool
  | .store _ e => exprPure pure e
  | _ => true

partial def stmtPure (pure : Std.HashSet String) (st : Stmt) : Bool :=
  match st with
  | .expr e => exprPure pure e
  | .init _ steps => steps.all (stepPure pure)
  | .block _ body => body.all (stmtPure pure)
  | .ite c a b => exprPure pure c && stmtPure pure a && stmtPure pure b
  | .while c b | .doWhile b c => exprPure pure c && stmtPure pure b
  | .for c step b _ => (c.map (exprPure pure)).getD true && (step.map (exprPure pure)).getD true && stmtPure pure b
  | .switch e b => exprPure pure e && stmtPure pure b
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => stmtPure pure s
  | .ret (some e) | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => exprPure pure e
  | .asm .. => false
  | _ => true
end

/-- The pure functions of a program: the greatest set of defined functions
whose bodies are pure assuming the functions in the set are, leaving out
those in `exclude` (which compute on the floating-point environment,
`floatingFunctions`). -/
def pureFunctions (p : Program) (exclude : Std.HashSet String := {}) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  for fd in p.functions do
    if fd.body.isSome && !fd.type.variadic && !exclude.contains fd.symbol then set := set.insert fd.symbol
  let mut changed := true
  while changed do
    changed := false
    for fd in p.functions do
      if let some b := fd.body then
        if set.contains fd.symbol && !stmtPure set b.body then
          set := set.erase fd.symbol
          changed := true
  return set

/-! Every subexpression of an expression or statement. -/

mutual
/-- `e` and its subexpressions, appended to `acc`. -/
partial def exprsOfExpr (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := acc.push e
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ =>
    exprsOfExpr x acc
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .vlaBoundExpr _ a b
  | .vmPtrIncDec _ _ a b => exprsOfExpr b (exprsOfExpr a acc)
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .vmPtrCompoundAssign c a b _ =>
    exprsOfExpr b (exprsOfExpr a (exprsOfExpr c acc))
  | .call f args _ _ => args.foldl (fun acc x => exprsOfExpr x acc) (exprsOfExpr f acc)
  | .builtin _ args _ _ => args.foldl (fun acc x => exprsOfExpr x acc) acc
  | .compoundLit _ steps => steps.foldl (fun acc s => exprsOfStep s acc) acc
  | .stmtExpr _ body v =>
    let acc := body.foldl (fun acc s => exprsOfStmt s acc) acc
    match v with
    | some x => exprsOfExpr x acc
    | none => acc
  | .atomicLoad x _ _ => exprsOfExpr x acc
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => exprsOfExpr b (exprsOfExpr a acc)
  | .atomicCompareExchange a b c .. => exprsOfExpr c (exprsOfExpr b (exprsOfExpr a acc))
  | .atomicFence _ | .atomicSignalFence _ => acc

partial def exprsOfStep (s : InitStep) (acc : Array Expr) : Array Expr :=
  match s with
  | .store _ e => exprsOfExpr e acc
  | _ => acc

partial def exprsOfStmt (s : Stmt) (acc : Array Expr) : Array Expr :=
  match s with
  | .expr e => exprsOfExpr e acc
  | .init _ steps => steps.foldl (fun acc s => exprsOfStep s acc) acc
  | .block _ body => body.foldl (fun acc s => exprsOfStmt s acc) acc
  | .ite c a b => exprsOfStmt b (exprsOfStmt a (exprsOfExpr c acc))
  | .while c b | .doWhile b c => exprsOfStmt b (exprsOfExpr c acc)
  | .for c st b _ =>
    let acc := match c with | some c => exprsOfExpr c acc | none => acc
    let acc := match st with | some x => exprsOfExpr x acc | none => acc
    exprsOfStmt b acc
  | .switch e b => exprsOfStmt b (exprsOfExpr e acc)
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => exprsOfStmt s acc
  | .ret (some e) | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => exprsOfExpr e acc
  | .asm _ outs ins => ins.foldl (fun acc e => exprsOfExpr e acc) (outs.foldl (fun acc e => exprsOfExpr e acc) acc)
  | _ => acc
end

/-- The base object of an lvalue path (`x`, `x.m`, `x.m[...]` via decay is
not a path), if it is an automatic object. -/
def localBase? (e : Expr) : Option String :=
  match _h : e.node with
  | .var (.local n) | .compoundLit n _ => some n
  | .member x _ _ | .bitField x _ _ | .complexPart _ x => localBase? x
  | _ => none
termination_by e
decreasing_by all_goals (have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this; simp at this; omega)

/-- The automatic objects of a function whose address is taken (by `&` or
by array decay) somewhere in its body. The others can be read or written
only by name, so no called function can access them. -/
def addressTaken (body : Stmt) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  for e in exprsOfStmt body #[] do
    match e.node with
    | .addrOf x | .conv .arrayDecay x _ _ _ =>
      if let some n := localBase? x then set := set.insert n
    | _ => pure ()
  return set

/-- Whether `e`, evaluated as an operand, has no effects and reads no
memory that another evaluation could change: a constant, an address
computed from constants and named objects, or a read of an automatic
object in `private_` (those whose address is never taken). Its position
in an evaluation order does not matter. -/
def trivialExpr (private_ : Std.HashSet String) (e : Expr) : Bool :=
  match _h : e.node with
  | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .var _ => true
  -- (Every label's address is made at setup, `Run.setup`.)
  | .labelAddr .. => true
  | .conv .lvalue x _ _ _ =>
    -- A read of an automatic object whose address is never taken: no call
    -- can change it, and a conflicting access by another operand is
    -- reported whatever the order. (Of pointer type too: a call can free
    -- what it points to, but its value is the same, and a use of the
    -- value after the call is checked where it is placed,
    -- `evalInterleaved`, which evaluates the trivial leaves such a use
    -- waits for early.)
    (match localBase? x with
      | some n => private_.contains n
      | none => false) && trivialExpr private_ x
  -- Not a floating conversion with the `fenvAccess` flag, which reads the
  -- rounding mode and sets flags.
  | .conv k x _ fe _ => !fe && (k == .arrayDecay || k == .functionDecay || k == .nullToPointer ||
      k == .intPromotion || k == .cast || k == .usualArith || k == .assign ||
      k == .defaultArgPromotion || k == .pointerToPointer) && trivialExpr private_ x
  | .addrOf x | .member x _ _ | .bitField x _ _ | .complexPart _ x | .deref x _ => trivialExpr private_ x
  | .ptrAdd a b _ _ => trivialExpr private_ a && trivialExpr private_ b
  | _ => false
termination_by e
decreasing_by all_goals (have := Ast.Expr.sizeOf_node_lt e; rw [_h] at this; simp at this; omega)

/-- The libc functions of the model that read memory but write none and
produce no output. -/
def readOnlyLibc : List String :=
  ["strlen", "strcmp", "memcmp", "wcslen", "isalnum", "isalpha", "isblank", "iscntrl", "isdigit",
   "isgraph", "islower", "isprint", "ispunct", "isspace", "isupper", "isxdigit", "toupper",
   "tolower", "__ctype_b_loc", "__ctype_toupper_loc", "__ctype_tolower_loc"]

mutual
/-- Whether evaluating `e` may write memory, produce output or allocate:
an assignment, `++`/`--`, a call of a function not in `ro`, or a builtin
with an effect. -/
partial def hasEffect (ro : Std.HashSet String) (e : Expr) : Bool :=
  match e.node with
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .vlaBoundExpr .. | .vaArg _ | .stmtExpr .. => true
  | .call fn args _ _ =>
    (match directCallee? fn with
      | some s => !ro.contains s
      | none => true) || args.any (hasEffect ro)
  | .builtin (.objectSize ..) _ _ _ => false
  | .builtin b args _ _ =>
    (match b with
      | .bswap _ | .clz _ | .ctz _ | .popcount _ | .fabs | .sqrt | .elementwise _ | .complex
      | .toIntegral _ | .copysign | .overflowP ..
      | .vaArgPackLen => false
      | _ => true) || args.any (hasEffect ro)
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. => false
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x => hasEffect ro x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => hasEffect ro a || hasEffect ro b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b => hasEffect ro c || hasEffect ro a || hasEffect ro b
  | .compoundLit _ steps => steps.any fun
    | .store _ v => hasEffect ro v
    | _ => false
  | .atomicLoad x _ _ => hasEffect ro x
  | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => true

/-- Whether a function body writes only the function's own automatic
objects, produces no output and calls only functions in `ro`. -/
partial def stmtReadOnly (pure ro : Std.HashSet String) (st : Stmt) : Bool :=
  let ex := exprReadOnly pure ro
  match st with
  | .expr e => ex e
  | .init _ steps => steps.all fun
    | .store _ v => ex v
    | _ => true
  | .block _ body => body.all (stmtReadOnly pure ro)
  | .ite c a b => ex c && stmtReadOnly pure ro a && stmtReadOnly pure ro b
  | .while c b | .doWhile b c => ex c && stmtReadOnly pure ro b
  | .for c step b _ => (c.map ex).getD true && (step.map ex).getD true && stmtReadOnly pure ro b
  | .switch e b => ex e && stmtReadOnly pure ro b
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => stmtReadOnly pure ro s
  | .ret (some e) | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => ex e
  | .asm .. => false
  | _ => true

partial def exprReadOnly (pure ro : Std.HashSet String) (e : Expr) : Bool :=
  let ex := exprReadOnly pure ro
  match e.node with
  | .assign l r | .compoundAssign _ _ l r _ _ _ _ | .ptrCompoundAssign l r _ _ | .intPtrAddAssign l r _ _ =>
    localPath pure l && ex r
  | .incDec _ _ l _ _ _ | .ptrIncDec _ _ l _ => localPath pure l
  | .vmPtrCompoundAssign l r sz _ => localPath pure l && ex r && ex sz
  | .vmPtrIncDec _ _ l sz => localPath pure l && ex sz
  -- The store to the hidden bound, an automatic object of the function.
  | .vlaBoundExpr _ x r => ex x && ex r
  | .vaArg _ => false
  | .call fn args _ _ =>
    (match directCallee? fn with
      | some s => ro.contains s
      | none => false) && args.all ex
  | .builtin (.objectSize ..) _ _ _ => true
  | .builtin b args _ _ =>
    (match b with
      | .bswap _ | .clz _ | .ctz _ | .popcount _ | .fabs | .sqrt | .elementwise _ | .complex
      | .toIntegral _ | .copysign | .overflowP ..
      | .vaArgPackLen => true
      | _ => false) && args.all ex
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType .. | .alignofType .. | .labelAddr .. => true
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _
  | .bitField x _ _ | .complexPart _ x => ex x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b
  | .logOr a b | .comma a b => ex a && ex b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b => ex c && ex a && ex b
  | .compoundLit _ steps => steps.all fun
    | .store _ v => ex v
    | _ => true
  | .stmtExpr _ body v => body.all (stmtReadOnly pure ro) && (v.map ex).getD true
  | .atomicLoad x _ _ => ex x
  | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => false
end

/-- The functions whose calls write no memory that outlives them, produce
no output and allocate nothing (they may read anything): the greatest such
set of defined functions, with the read-only libc functions. -/
def readOnlyFunctions (p : Program) (pure : Std.HashSet String) (exclude : Std.HashSet String := {}) :
    Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := readOnlyLibc.foldl (·.insert ·) pure
  for fd in p.functions do
    if fd.body.isSome && !fd.type.variadic && !exclude.contains fd.symbol then set := set.insert fd.symbol
  let mut changed := true
  while changed do
    changed := false
    for fd in p.functions do
      if let some b := fd.body then
        if set.contains fd.symbol && !stmtReadOnly pure set b.body then
          set := set.erase fd.symbol
          changed := true
  return set

/-- Whether the value conversion of the operand `x` to `dst` is a
floating-point operation at run time: from or to a floating type, but not
a floating constant converted to an integer type, which is converted at
translation time (`Ast.Fenv.floatingConv`). -/
def runtimeFloatConv (x : Expr) (dst : CType) : Bool :=
  (Ast.Fenv.floatingTy x.ty.ty || Ast.Fenv.floatingTy dst) &&
    !((x.node matches .floatConst _) && !Ast.Fenv.floatingTy dst)

/-- Whether an expression node is a floating-point operation: one that
can raise an exception, or reads the rounding mode. -/
def floatOpNode (e : Expr) : Bool :=
  match e.node with
  | .arith _ k _ _ _ | .compoundAssign _ k _ _ _ _ _ _ | .incDec _ _ _ k _ _ => Ast.Fenv.floatingArith k
  | .cmp _ k _ _ _ => Ast.Fenv.floatingCmp k
  | .conv k x _ _ _ => !(k matches .lvalue | .arrayDecay | .functionDecay | .toVoid) && runtimeFloatConv x e.ty.ty
  | .builtin b _ _ _ => b.floatingOp
  | .atomicRMW (.arith _ k ..) .. => Ast.Fenv.floatingArith k
  | _ => false

/-- The defined functions with floating-point operations. In a program that
can observe the floating-point environment (`Ctx.fenvUsed`) their calls
change it, so they are neither pure nor read-only. -/
def floatingFunctions (p : Program) : Std.HashSet String := Id.run do
  let mut set : Std.HashSet String := {}
  for fd in p.functions do
    if let some b := fd.body then
      if (exprsOfStmt b.body #[]).any floatOpNode then set := set.insert fd.symbol
  return set

/-- The `<fenv.h>` functions (C11 7.6). -/
def fenvFunctions : List String :=
  ["feclearexcept", "fegetexceptflag", "feraiseexcept", "fesetexceptflag", "fetestexcept",
   "fegetround", "fesetround", "fegetenv", "feholdexcept", "fesetenv", "feupdateenv"]

/-- Whether a program can observe the floating-point environment
(`Ctx.fenvUsed`): it declares a `<fenv.h>` function, or has a node with the
`fenvAccess` flag. -/
def usesFenv (p : Program) : Bool :=
  p.functions.any (fenvFunctions.contains ·.symbol) ||
  p.functions.any fun fd => match fd.body with
    | some b => (exprsOfStmt b.body #[]).any fun e => match e.node with
      | .conv _ _ _ true _ | .arith _ _ _ _ true | .cmp _ _ _ _ true | .compoundAssign _ _ _ _ _ _ _ true
      | .incDec _ _ _ _ _ true | .builtin _ _ _ true => true
      | _ => false
    | none => false

/-- Whether `e` evaluates a compound literal, whose initialisation writes
its object: a sibling can see those writes through a pointer to an earlier
evaluation of the same literal, so for the order of operands touching a
union member or a bit-field (`chooseOrder`) it is an effect. -/
partial def initsLiteral (e : Expr) : Bool :=
  (exprsOfExpr e #[]).any (·.node matches .compoundLit ..)

/-- The automatic objects of `private_` (whose address is never taken)
that `e` reads or writes, by name or through members, if those are the only
objects it accesses; `none` if it may access any other object (through a
pointer, a call, a compound literal, ...). Two operands whose objects are
known and disjoint cannot observe each other's accesses. -/
partial def privateFootprint (private_ : Std.HashSet String) (e : Expr) : Option (Array String) :=
  go e #[]
where
  root (x : Expr) : Option String := match x.node with
    | .var (.local n) => if private_.contains n then some n else none
    | .member y _ _ | .bitField y _ _ | .complexPart _ y => root y
    | _ => none
  go (e : Expr) (acc : Array String) : Option (Array String) := match e.node with
    | .intConst _ | .floatConst _ | .complexConst .. | .sizeofType .. | .alignofType .. => some acc
    | .conv .lvalue x _ _ _ | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ => (root x).map acc.push
    | .assign x r | .compoundAssign _ _ x r _ _ _ _ | .ptrCompoundAssign x r _ _
    | .intPtrAddAssign x r _ _ => do go r (acc.push (← root x))
    | .conv _ x _ _ _ | .unary _ _ x | .logNot x => go x acc
    | .arith _ _ a b _ | .cmp _ _ a b _ | .logAnd a b | .logOr a b | .comma a b
    | .ptrAdd a b _ _ | .ptrDiff a b _ => do go b (← go a acc)
    | .cond c a b => do go b (← go a (← go c acc))
    | _ => none

/-- An evaluation order for the operands `es` (of which `nontrivial` are
not trivial). The order is a choice only when it can matter: some
non-trivial operand calls a function that is not pure, and it or another
non-trivial operand has an effect; or some non-trivial operand touches a
member of a union or a bit-field (`touchesUnion`) and one has an effect.
Otherwise every order gives the same result, or every order is undefined
(conflicting accesses are reported whatever the order), up to the
different-size accesses through pointers that docs/INTERP.md lists. Trivial operands keep their place; the non-trivial
ones are permuted. An operand that touches a member of a union or a
bit-field is not trivial here: a read of a private object can see a store
to an overlapping member of it; and for that reason alone, only operands
that may observe each other are permuted. -/
def chooseOrder (es : Array Expr) (nontrivial : Array Bool) :
    M (Array Nat) := do
  let s ← get
  let ctx := s.ctx
  let n := es.size
  let ident := (List.range n).toArray
  let cs := ctx.prog.composites
  let uni := es.any (touchesUnion cs)
  let idx := if uni then ident.filter (fun i => nontrivial[i]! || touchesUnion cs es[i]!)
    else ident.filter (nontrivial[·]!)
  if idx.size < 2 then return ident
  let eff := idx.map fun i => hasEffect ctx.readOnlyFns es[i]!
  let calls := idx.map fun i => mayCall ctx.pureFns es[i]!
  let byCall := (List.range idx.size).any fun a => calls[a]! &&
    (eff[a]! || (List.range idx.size).any fun b => b != a && eff[b]!)
  -- Or, without a call, some operand touches a member of a union or a
  -- bit-field and one has an effect: distinct overlapping objects
  -- (`touchesUnion`, `sameObject`). Only the operands that may observe an
  -- effect of another are permuted: not those whose private objects are
  -- known and disjoint from it (`privateFootprint`).
  let (needed, idx) :=
    if byCall then (true, idx)
    else if uni then
      let priv := ctx.privateLocals[s.frame.fn]?.getD {}
      let wr := (List.range idx.size).toArray.map fun a => eff[a]! || initsLiteral es[idx[a]!]!
      let fp := idx.map fun i => privateFootprint priv es[i]!
      let meets (a b : Nat) : Bool := match fp[a]!, fp[b]! with
        | some x, some y => x.any y.contains
        | _, _ => true
      let sel := (List.range idx.size).filter fun a => (List.range idx.size).any fun b =>
        b != a && (wr[a]! || wr[b]!) && meets a b
      (sel.length ≥ 2, (sel.map (idx[·]!)).toArray)
    else (false, idx)
  if !needed then return ident
  let mut remaining := idx
  let mut perm := #[]
  while remaining.size > 1 do
    let c ← choose remaining.size
    perm := perm.push remaining[c]!
    remaining := remaining.eraseIdx! c
  perm := perm ++ remaining
  -- The permuted operands, in the chosen order, in their positions.
  let mut order := ident
  for k in [0:idx.size] do
    order := order.set! idx[k]! perm[k]!
  return order

/-- Evaluate unsequenced operands, in a chosen order, and check that no two
of them conflict (C11 6.5p2). Returns the results in operand order and the
range of the access log covering all of them. -/
def unseq (loc : SrcPos) (es : Array Expr) (thunks : Array (M Ev)) (readsFirst : Bool := false) :
    M (Array Ev × Nat × Nat) := do
  -- The left operand of a compound assignment is read, so never trivial.
  let s ← get
  let priv := s.ctx.privateLocals[s.frame.fn]?.getD {}
  let flex := (es.map (!trivialExpr priv ·)).modify 0 (· || readsFirst)
  let order ← chooseOrder es flex
  let start := (← get).log.size
  let mut res : Array Ev := Array.replicate thunks.size {}
  let mut ranges : Array (Nat × Nat) := Array.replicate thunks.size (0, 0)
  for i in order do
    let a := (← get).log.size
    let r ← thunks[i]!
    let b := (← get).log.size
    res := res.set! i r
    ranges := ranges.set! i (a, b)
  for i in [0:ranges.size] do
    for j in [i + 1:ranges.size] do
      checkUnseq loc ranges[i]! ranges[j]!
  return (res, start, (← get).log.size)

/-! ## Reading and writing objects -/

/-- The effective-type rule (C11 6.5p7), in its basic form: an object whose
bytes have the effective type tag `T` may be accessed by an lvalue of a type
with the same tag (signedness and qualifiers aside) or of character type. -/
def effCheck (id : AllocId) (off n : Nat) (ty : CType) (loc : SrcPos) (mayAlias : Bool := false) :
    M Unit := do
  -- GCC's `may_alias` exempts the access, as a character type's is.
  if mayAlias then return
  let s ← get
  let tag := scalarTag s.ctx.prog s.ctx.ptrTags ty
  if tag == Tag.char || tag == Tag.any then return
  let a ← getAlloc id
  let name (t : UInt8) : String := (s.ctx.ptrTagNames[t]?).getD (Tag.name t)
  -- Two pointer tags of types that a linked program's related composites
  -- make compatible (`linkedKeyCompat`).
  let related (tg : UInt8) : Bool :=
    tg ≥ Tag.firstPtr && tag ≥ Tag.firstPtr &&
      match s.ctx.ptrTagTypes[tg]?, s.ctx.ptrTagTypes[tag]? with
      | some x, some y => linkedKeyCompat s.ctx.prog x y
      | _, _ => false
  for i in [off:off + n] do
    let tg := a.tags[i]!
    if tg != Tag.none && tg != Tag.any && !Tag.allows tg tag && !related tg then
      ub "effective-type" loc s!"access to an object of effective type {name tg} in '{a.name}' through an lvalue of {name tag}"

/-- Whether an access through `lv` is exempt from the effective-type rule
as GCC exempts it: its type is `may_alias` (`Quals.mayAlias`), or it is a
member of a `may_alias` structure or union (`LVal.mayAlias`). -/
def lvMayAlias (lv : LVal) : Bool := lv.ty.quals.mayAlias || lv.mayAlias

/-- The complex type of the elements of `t`, a complex type or an array
(of arrays) of one (`cplxElemSize` of the compiler's semantics). -/
def cplxElem : CType → Option CType
  | .complex k => some (.complex k)
  | .array (.mk t _ _) _ => cplxElem t
  | _ => none

def isScalar : CType → Bool
  | .int _ | .enum _ | .float _ | .complex _ | .pointer _ | .nullptr => true
  | _ => false

def bitRange (bf : BitFieldLayout) : Nat × Nat :=
  (bf.unitOffset + bf.bitPos / 8, bf.unitOffset + (bf.bitPos + bf.width - 1) / 8 + 1)

def readBitField (lv : LVal) (bf : BitFieldLayout) (loc : SrcPos) : M Value := do
  if bf.width == 0 then return .int 0
  let (lo, hi) := bitRange bf
  let (id, o) ← checkAccess (ptrOffset lv.ptr lo) (hi - lo) 1 false loc
  narrowLastAccess (8 * o + bf.bitPos % 8) (8 * o + bf.bitPos % 8 + bf.width)
  let bs ← readBytes id o (hi - lo)
  let sh := bf.bitPos % 8
  let mask := (2 ^ bf.width - 1) * 2 ^ sh
  let mut v := 0
  let mut defined := 0
  for h : i in [0:bs.size] do
    let (b, m) ← byteBits bs[i] loc
    v := v + b * 2 ^ (8 * i)
    defined := defined + m * 2 ^ (8 * i)
  if defined &&& mask != mask then
    ub "indeterminate-read" loc "read of a bit-field whose value is indeterminate"
  let raw := (v / 2 ^ sh) % 2 ^ bf.width
  return .int (if bf.signed then ofBitsSigned bf.width raw else raw)

/-- Write a bit-field; returns the value it then holds. The other bits of
its bytes keep their values, determinate or not. -/
def writeBitField (lv : LVal) (bf : BitFieldLayout) (v : Value) (init : Bool) (loc : SrcPos) :
    M Value := do
  let x ← forceInt v none loc
  if bf.width == 0 then return .int 0
  let (lo, hi) := bitRange bf
  let (id, o) ← checkAccess (ptrOffset lv.ptr lo) (hi - lo) 1 true loc
  narrowLastAccess (8 * o + bf.bitPos % 8) (8 * o + bf.bitPos % 8 + bf.width)
  let a ← getAlloc id
  if a.readOnly && !init then ub "modify-const" loc s!"write to the read-only object '{a.name}'"
  let bs ← readBytes id o (hi - lo)
  let sh := bf.bitPos % 8
  let bits := toBits bf.width x
  let mask := (2 ^ bf.width - 1) * 2 ^ sh
  let nv := bits * 2 ^ sh
  let mut out : Array MByte := #[]
  for h : i in [0:bs.size] do
    let fm := mask / 2 ^ (8 * i) % 256
    -- An unspecified byte stays so unless its top bit, where a floating
    -- value's sign byte has the sign, is written: no value is read.
    if let .unspec b := bs[i] then
      if fm &&& 128 == 0 then
        let b := b.toNat
        out := out.push (.unspec (UInt8.ofNat (b - (b &&& fm) + (nv / 2 ^ (8 * i) % 256))))
        continue
    let (b, m) ← byteBits bs[i] loc
    let b' := b - (b &&& fm) + (nv / 2 ^ (8 * i) % 256)
    let m' := m ||| fm
    out := out.push (if m' == 255 then .lit (UInt8.ofNat b') else .bits (UInt8.ofNat b') (UInt8.ofNat m'))
  writeBytes id o out
  return .int (if bf.signed then ofBitsSigned bf.width bits else bits)

/-- The bytes of the object `lv` designates, as a value (`.agg`) that a
store copies, indeterminate bytes and pointer fragments included: GCC's
generic atomic builtins copy their buffers so (the `buffer` form of the
atomic nodes). -/
def readBytesLV (lv : LVal) (loc : SrcPos) : M Value := do
  let ty := lv.ty.ty.nonAtomic
  let n ← typeSize ty
  let (id, o) ← checkAccess lv.ptr n lv.align false loc (.bytes true)
  return .agg (← readBytes id o n)

/-- What an access of type `ty` (not a bit-field) through `lv` stands for in
the unsequenced-access check, as the compiler's semantics builds its
touches: a scalar's one touch, with `lvRepr` of the lvalue and the kind
`touchKind` gives it (a whole complex object for a complex type, a part
for `__real__`/`__imag__`), and a structure or union's touches of each
byte and bit (`aggTouches`, `aggBits`, `aggBitWrites`). -/
def lvForm (lv : LVal) (ty : CType) : AccessForm :=
  if isScalar ty then
    .scalar lv.repr (if ty matches .complex _ then .whole else if lv.part then .part else .plain)
  else .bytes true

/-- A floating access that its lvalue does not show to be of a part of a
complex object (`.plain`), but whose bytes have the effective type of a
complex object whose parts have its type, is to a part of that object
(C17 6.2.5p13): `*p` with `double *p = &__real__ z`. The last logged
access, this one's, gets the kind `.part`. Stricter than the compiler's
syntactic `isPartLv` (docs/INTERP.md, *Stricter than the compiler*). -/
def refinePart (lv : LVal) (ty : CType) (id : AllocId) (o n : Nat) : M Unit := do
  let .scalar r .plain := lvForm lv ty | return
  if !(ty matches .float _) || n == 0 then return
  let s ← get
  let tag := scalarTag s.ctx.prog s.ctx.ptrTags ty
  let tags := (← getAlloc id).tags
  if (List.range n).all fun i => let tg := tags[o + i]!; tg != tag && Tag.partOf tg == tag then
    modify fun s => { s with log := s.log.modify (s.log.size - 1) fun a => { a with form := .scalar r .part } }

def readLV (lv : LVal) (loc : SrcPos) (freedOk : Bool := false) : M Value := do
  match lv.bf with
  | some bf => readBitField lv bf loc
  | none =>
    -- An atomic object holds a value of its non-atomic type.
    let ty := lv.ty.ty.nonAtomic
    let n ← typeSize ty
    match ty with
    | .function _ | .void => internal loc "reading an object of function or void type"
    | _ =>
      let (id, o) ← checkAccess lv.ptr n lv.align false loc (lvForm lv ty)
      refinePart lv ty id o n
      if isScalar ty then effCheck id o n ty loc (lvMayAlias lv)
      let v ← decode ty (← readBytes id o n) loc
      -- The lvalue conversion of a pointer object that holds a pointer to
      -- a dead object reads an indeterminate value (C17 6.2.4p2).
      -- With `freedOk`, a pointer to freed memory passes (`freeArg?`).
      if ty matches .pointer _ then
        if let .ptr (.addr id ..) := v then
          if !(freedOk && (← getAlloc id).kind == .heap) then checkLiveValue v loc "read of"
      return v

/-- Store `v` into the object; returns the value it then holds. `init`
allows the initialisation of a `const` object. -/
def writeLV (lv : LVal) (v : Value) (loc : SrcPos) (init : Bool := false)
    (checkLive : Bool := true) : M Value := do
  -- Storing a pointer to a dead object uses its value (C17 6.2.4p2).
  -- (`runInit` checks when the value is computed: `checkLive := false`.)
  if checkLive then checkLiveValue v loc "store of"
  match lv.bf with
  | some bf => writeBitField lv bf v init loc
  | none =>
    let ty := lv.ty.ty.nonAtomic
    let n ← typeSize ty
    let bs ← encode ty v loc
    -- The byte copy of a generic atomic builtin (a `buffer` form) writes
    -- the bytes, as `readBytesLV` reads them.
    let (id, o) ← checkAccess lv.ptr n lv.align true loc
      (if v matches .agg _ then .bytes true else lvForm lv ty)
    if !(v matches .agg _) then refinePart lv ty id o n
    let a ← getAlloc id
    if a.readOnly && !init then ub "modify-const" loc s!"write to the read-only object '{a.name}'"
    if isScalar ty then
      if a.declared then effCheck id o n ty loc (lvMayAlias lv)
      else
        let s ← get
        -- A store through a `may_alias` lvalue gives the bytes no effective
        -- type, as a character type's does.
        let tag := if lvMayAlias lv then Tag.char else scalarTag s.ctx.prog s.ctx.ptrTags ty
        -- A store to a part of a complex object in allocated storage
        -- gives the object its effective type (`__real__ *p = x`), and
        -- one through a real lvalue keeps it.
        let tags := (← getAlloc id).tags
        let inPart := tag != Tag.char && (List.range n).all fun i =>
          let tg := tags[o + i]!
          Tag.partOf tg == tag && tg != tag
        match lv.partOf with
        | some (off, cty) =>
          -- (Through a `may_alias` complex lvalue: no effective type.)
          if lvMayAlias lv then setTags id o n Tag.none
          else if o ≥ off then
            setTags id (o - off) (← typeSize cty) (scalarTag s.ctx.prog s.ctx.ptrTags cty)
        | none => if !inPart then setTags id o n (if tag == Tag.char then Tag.none else tag)
    else if !a.declared then
      -- An aggregate store into allocated storage gives its bytes the
      -- effective types of the aggregate's members (C11 6.5p6); through a
      -- `may_alias` lvalue or of a `may_alias` structure or union, none.
      let s ← get
      let compMA := match ty with
        | .composite c => (s.ctx.prog.composites[c]?.map (·.mayAlias)).getD false
        | _ => false
      if lvMayAlias lv || compMA then setTags id o n Tag.none
      else
      copyTags id o (declTags s.ctx.prog s.ctx.target s.ctx.ptrTags ty 0 (ByteArray.mk (Array.replicate n Tag.none)))
    writeBytes id o (bs.extract 0 n)
    return v

/-! ## Conversions and arithmetic -/

def truthy (v : Value) (loc : SrcPos) : M Bool := do
  match v with
  | .int x => return x != 0
  | .raw _ => return (← forceInt v none loc) != 0
  | .float b _ => return !b.isZero
  | .complex re im _ _ => return !re.isZero || !im.isZero
  | .ptr p => checkLivePtr p loc "test of"; return p != .null
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc "a condition that is not scalar"

/-- The truth value of a scalar of type `ty`. -/
def truthOf (ty : CType) (v : Value) (loc : SrcPos) : M Bool := do
  match ty, v with
  | .float _, .float b _ => return !b.isZero
  -- Nonzero when either part is (a NaN is nonzero).
  | .complex _, .complex re im _ _ => return !re.isZero || !im.isZero
  | _, _ => truthy v loc

/-- An argument converted into a transparent union (`ConvKind.toTransparentUnion`):
the union whose member of type `src` has the value `v`, at offset 0, the
other bytes indeterminate. -/
def toTransparent (src dst : CType) (v : Value) (loc : SrcPos) : M Value := do
  -- The member's value is passed: a pointer's is used (C17 6.2.4p2).
  checkLiveValue v loc "passing"
  let s ← get
  let bs ← encode src v loc
  let n := sizeOf s.ctx.prog s.ctx.target dst
  return .agg (bs ++ Array.replicate (n - bs.size) MByte.undef)

/-- Whether the implicit conversion `k` (not a cast), as the conversion
of an arm of a conditional operator to the result's type (C11 6.5.15p5,
p6), carries the missing value of a call that returned without one
(`Value.missing`) to the conditional's result: the arm's value is used
only if the conditional's is (C11 6.9.1p12: discarded, or cast to `void`,
it is not), and every use of the result rejects it. -/
def carriesMissing (k : ConvKind) (fromCast : Bool) : Bool :=
  !fromCast && (k matches .intPromotion | .usualArith | .pointerToPointer)

/-- Whether the arm `a` of a conditional operator is such a conversion
(`carriesMissing`) of an operand that may call a function, the only way
its value can be missing (`condConv`). -/
def armCarries (a : Expr) : Bool :=
  match a.node with
  | .conv k x fc _ _ => carriesMissing k fc && mayCall {} x
  | _ => false

/-- Convert `v` from type `src` to type `dst` (C11 6.3). A floating
conversion is recorded if its result is free (`noteFloat`). -/
def convert (src dst : CType) (v : Value) (loc : SrcPos) : M Value := do
  let s ← get
  let p := s.ctx.prog
  let t := s.ctx.target
  if v == .missing && dst != .void then
    ub "no-return-value" loc "use of the value of a function that returned without one"
  match dst with
  | .void => return .void
  | .nullptr => return .ptr .null
  | .pointer pt =>
    match v with
    | .ptr q =>
      checkLivePtr q loc "conversion of"
      -- A pointer to a character type or `void` may reach every byte of
      -- the object (C11 6.3.2.3p7): converted to one, a pointer is not
      -- limited to a subarray, unless it already pointed to characters
      -- (or was a `void *`) limited to one: a qualification conversion
      -- (`char *` to `const char *`, a string function's parameter) keeps
      -- the bound of a character subarray.
      let charOrVoid (t : CType) : Bool := t == .void || (intKindOf? p t).any isCharKind
      match q with
      | .addr a o (some _) =>
        -- A conversion to the pointer's own type (an identity cast, kept in
        -- the AST) changes nothing, its subarray bound included.
        if src.same dst then return .ptr q
        let fromChars := match src with
          | .pointer spt => charOrVoid spt.ty
          | _ => false
        if charOrVoid pt.ty && !fromChars then return .ptr (.addr a o none)
        else return .ptr q
      | _ => return .ptr q
    | _ => return .ptr (← intToPtr (toBits 64 (← forceInt v (intKindOf? p src) loc)))
  | .float k =>
    let a64 := t.isAArch64
    -- A conversion to the operand's own format is exact (`noteFloat`).
    let fmt := t.floatFormat k
    -- The result and whether its sign is free: a conversion keeps the
    -- operand's sign, and so whether it is free (`Value.float`); a NaN
    -- from an inexact one has a free sign.
    let cv (b : FloatBits) (f : Bool) : M (FloatBits × Bool) := do
      let r := b.convert a64 fmt
      let exact := r.format == b.format
      noteFloat loc exact [b] [r]
      return (r, f || (!exact && r.isNaN))
    match v, src with
    | .float b f, .float _ => let (r, rf) ← cv b f; return .float r rf
    -- A complex value: its real part (C11 6.3.1.7p2).
    | .complex re _ f _, .complex _ => let (r, rf) ← cv re f; return .float r rf
    | _, _ => return .float (FloatBits.ofInt fmt (← forceInt v (intKindOf? p src) loc)) false
  | .complex k =>
    -- Part by part from a complex value; a real or integer value becomes
    -- the real part, with a `+0` imaginary part (C11 6.3.1.6, 6.3.1.7p1).
    let a64 := t.isAArch64
    let fmt := t.floatFormat k
    let cv (b : FloatBits) (f : Bool) : M (FloatBits × Bool) := do
      let r := b.convert a64 fmt
      let exact := r.format == b.format
      noteFloat loc exact [b] [r]
      return (r, f || (!exact && r.isNaN))
    match v, src with
    | .complex re im fr fi, .complex _ =>
      let (r, rf) ← cv re fr
      let (i, imf) ← cv im fi
      return .complex r i rf imf
    | .float b f, .float _ => let (r, rf) ← cv b f; return .complex r (.zero fmt) rf false
    | _, _ => return .complex (FloatBits.ofInt fmt (← forceInt v (intKindOf? p src) loc)) (.zero fmt) false false
  | .composite _ | .array .. | .function _ => return v
  | _ =>
    let some k := intKindOf? p dst | internal loc "conversion to a non-scalar type"
    if k == .bool then
      return .int (if (← truthOf src v loc) then 1 else 0)
    match v with
    | .int x => return .int (wrapKind t k x)
    | .raw _ =>
      match intKindOf? p src with
      | some sk => if isCharKind k && isCharKind sk then return v
                   else return .int (wrapKind t k (← forceInt v (some sk) loc))
      | none => return .int (wrapKind t k (← forceInt v none loc))
    | .float b _ | .complex b _ _ _ =>
      -- A complex value converts through its real part (C11 6.3.1.7p2);
      -- a free sign of a number is lost (`dropSign`).
      dropSign v
      match b.toInt? (t.intMin k) (t.intMax k) with
      | some x => return .int x
      | none =>
        if b.isFinite then
          ub "float-to-int-overflow" loc s!"conversion of a floating value to an integer type that cannot represent it"
        else ub "float-to-int-overflow" loc "conversion of an infinite or NaN value to an integer type"
    -- The address, sign-extended to a wider integer type, as GCC converts
    -- on both targets (`(__int128)(void *)-1` is -1).
    | .ptr q =>
      checkLivePtr q loc "conversion to an integer of"
      return .int (wrapKind t k (ofBitsSigned (8 * t.pointer.size) (← ptrAddress q)))
    | _ => internal loc s!"conversion of {repr v} to an integer type"

def opName : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%" | .shl => "<<"
  | .shr => ">>" | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"

/-- Complex arithmetic (`docs/AST.md`, *Complex arithmetic*): each operand
is a complex value or a real value of the corresponding real type, which
takes part as a real value (C11 G.5.1). The products and quotients of two
complex values, and a real value divided by a complex one, are GCC's
(`LeanCFrontend.Float.Complex`); `double _Complex` division depends on the
target. Each part computed is recorded if its result is free
(`noteFloat`); a part copied from an operand is not an operation. -/
def complexArith (op : ArithOp) (dbl : Bool) (a b : Value) (loc : SrcPos) : M Value := do
  -- A part copied keeps its flag; but a number's free sign is lost
  -- (`dropSign`).
  dropSign a; dropSign b
  let a64 := (← tgt).isAArch64
  let cdiv (a b c d : FloatBits) : FloatBits × FloatBits :=
    if dbl then LeanCFrontend.Float.Complex.divDouble a64 a b c d
    else LeanCFrontend.Float.Complex.divFloat a64 a b c d
  let bin (f : FloatBits → FloatBits → FloatBits) (x y : FloatBits) : M FloatBits := do
    let r := f x y
    noteFloat loc false [x, y] [r]
    return r
  let neg (x : FloatBits) : M FloatBits := do
    noteFloat loc true [x] [x.neg]
    return x.neg
  -- A product or quotient of complex values: every part takes part.
  let whole (ops : List FloatBits) (r : FloatBits × FloatBits) : M Value := do
    noteFloat loc false ops [r.1, r.2]
    return .complex r.1 r.2 r.1.isNaN r.2.isNaN
  -- Two computed parts (a NaN's sign free), or a computed one and a copied
  -- or negated one, which keeps its operand's (`Value.complex`).
  let both (re im : FloatBits) : Value := .complex re im re.isNaN im.isNaN
  let first (re im : FloatBits) (fi : Bool) : Value := .complex re im re.isNaN fi
  let add := FloatBits.add a64
  let sub := FloatBits.sub a64
  let mul := FloatBits.mul a64
  let div := FloatBits.div a64
  match a, b with
  | .complex x y _ _, .complex u w _ _ =>
    match op with
    | .add => return both (← bin add x u) (← bin add y w)
    | .sub => return both (← bin sub x u) (← bin sub y w)
    | .mul => whole [x, y, u, w] (LeanCFrontend.Float.Complex.mul a64 x y u w)
    | .div => whole [x, y, u, w] (cdiv x y u w)
    | _ => internal loc "a complex operator that is not + - * /"
  | .float x _, .complex u w _ wf =>
    match op with
    | .add => return first (← bin add x u) w wf
    | .sub => return first (← bin sub x u) (← neg w) wf
    | .mul => return both (← bin mul x u) (← bin mul x w)
    | .div => whole [x, u, w] (cdiv x (.zero x.format) u w)
    | _ => internal loc "a complex operator that is not + - * /"
  | .complex x y _ yf, .float u _ =>
    match op with
    | .add => return first (← bin add x u) y yf
    | .sub => return first (← bin sub x u) y yf
    | .mul => return both (← bin mul x u) (← bin mul y u)
    | .div => return both (← bin div x u) (← bin div y u)
    | _ => internal loc "a complex operator that is not + - * /"
  | .missing, _ | _, .missing =>
    ub "no-return-value" loc "use of the value of a function that returned without one"
  | _, _ => internal loc s!"complex arithmetic on {repr a} and {repr b}"

/-- Integer and floating arithmetic in the tagged kind. -/
def arith (op : ArithOp) (kind : ArithKind) (a b : Value) (loc : SrcPos) : M Value := do
  match kind with
  | .complexFloat | .complexDouble => complexArith op (kind == .complexDouble) a b loc
  | .float | .double | .longDouble =>
    let a64 := (← tgt).isAArch64
    let x ← asFloat a loc
    let y ← asFloat b loc
    let r ← match op with
      | .add => pure (x.add a64 y)
      | .sub => pure (x.sub a64 y)
      | .mul => pure (x.mul a64 y)
      | .div => pure (x.div a64 y)
      | _ => internal loc "a floating operator that is not + - * /"
    noteFloat loc false [x, y] [r]
    return freeF r
  | .signed w | .unsigned w =>
    let x ← forceInt a none loc
    let y ← forceInt b none loc
    let signed := kind matches .signed _
    let lo : Int := if signed then -((2 ^ (w - 1) : Nat) : Int) else 0
    let hi : Int := if signed then ((2 ^ (w - 1) : Nat) : Int) - 1 else ((2 ^ w : Nat) : Int) - 1
    let tyName := if signed then s!"{w}-bit signed" else s!"{w}-bit unsigned"
    let fin (r : Int) : M Value := do
      if signed then
        if r < lo || r > hi then
          ub "signed-overflow" loc s!"signed integer overflow: {x} {opName op} {y} in {tyName} arithmetic"
        return .int r
      else return .int (toBits w r)
    match op with
    | .add => fin (x + y)
    | .sub => fin (x - y)
    | .mul => fin (x * y)
    | .div | .rem =>
      if y == 0 then ub "division-by-zero" loc s!"{if op == .div then "division" else "remainder"} by zero"
      if signed && x == lo && y == -1 then
        ub "signed-overflow" loc s!"signed integer overflow: {x} {opName op} -1 in {tyName} arithmetic"
      fin (if op == .div then Int.tdiv x y else Int.tmod x y)
    | .shl | .shr =>
      if y < 0 || y ≥ w then ub "shift-count" loc s!"shift by {y}, outside 0..{w - 1}"
      if op == .shl then
        if signed then
          if x < 0 then ub "shift-overflow" loc s!"left shift of the negative value {x}"
          let r := x * (2 ^ y.toNat : Nat)
          if r > hi then ub "shift-overflow" loc s!"{x} << {y} is not representable in {tyName} arithmetic"
          return .int r
        else return .int (toBits w (x * (2 ^ y.toNat : Nat)))
      else
        -- Right shift of a negative value is implementation-defined; GCC
        -- shifts arithmetically.
        return .int (Int.fdiv x ((2 ^ y.toNat : Nat) : Int))
    | .bitAnd | .bitOr | .bitXor =>
      let f : Nat → Nat → Nat := match op with
        | .bitAnd => (· &&& ·) | .bitOr => (· ||| ·) | _ => (· ^^^ ·)
      let r := f (toBits w x) (toBits w y)
      return .int (if signed then ofBitsSigned w r else r)

def unaryOp (op : UnaryArith) (kind : ArithKind) (v : Value) (loc : SrcPos) : M Value := do
  match kind, op with
  | .float, .neg | .double, .neg | .longDouble, .neg =>
    -- Exact: a NaN whose sign is free keeps it free (`Value.float`).
    let (x, f) ← asFloatF v loc
    noteFloat loc true [x] [x.neg]
    return .float x.neg f
  | .complexFloat, .neg | .complexDouble, .neg =>
    let (re, im, fr, fi) ← asComplexF v loc
    noteFloat loc true [re, im] [re.neg, im.neg]
    return .complex re.neg im.neg fr fi
  | .signed w, .neg => arith .sub (.signed w) (.int 0) v loc
  | .unsigned w, .neg => arith .sub (.unsigned w) (.int 0) v loc
  | .signed w, .bitNot => return .int (ofBitsSigned w (toBits w (-(← forceInt v none loc) - 1)))
  | .unsigned w, .bitNot => return .int (toBits w (-(← forceInt v none loc) - 1))
  | _, _ => internal loc "a bitwise complement of a floating or complex value"

def cmpResult (op : CmpOp) (o : Ordering) : Bool :=
  match op with
  | .lt => o == .lt | .gt => o == .gt | .le => o != .gt | .ge => o != .lt
  | .eq => o == .eq | .ne => o != .eq

def compare (op : CmpOp) (kind : CmpKind) (a b : Value) (loc : SrcPos) : M Bool := do
  match kind with
  | .complexFloat | .complexDouble =>
    -- Equal when both parts are (IEEE equality: `-0 == +0`, a NaN is
    -- unequal to everything).
    let (x, y) ← asComplex a loc
    let (u, w) ← asComplex b loc
    let eq := x.compare? u == some .eq && y.compare? w == some .eq
    match op with
    | .eq => return eq
    | .ne => return !eq
    | _ => internal loc "an ordered comparison of complex values"
  | .signed _ | .unsigned _ =>
    let x ← forceInt a none loc
    let y ← forceInt b none loc
    return cmpResult op (Ord.compare x y)
  | .float | .double | .longDouble =>
    let x ← asFloat a loc
    let y ← asFloat b loc
    match x.compare? y with
    | some o => return cmpResult op o
    | none => return op == .ne
  | .pointer =>
    let p ← match a with | .ptr p => pure p | _ => pure (Ptr.int (toBits 64 (← forceInt a none loc)))
    let q ← match b with | .ptr q => pure q | _ => pure (Ptr.int (toBits 64 (← forceInt b none loc)))
    checkLivePtr p loc "comparison of"
    checkLivePtr q loc "comparison of"
    if op == .eq || op == .ne then
      let x ← ptrAddress p
      let y ← ptrAddress q
      return (x == y) == (op == .eq)
    match p, q with
    | .addr i o .., .addr j o' .. =>
      if i != j then ub "pointer-compare" loc "relational comparison of pointers to different objects"
      return cmpResult op (Ord.compare o o')
    | .addr .., _ | _, .addr .. =>
      ub "pointer-compare" loc "relational comparison of pointers to different objects"
    | _, _ => return cmpResult op (Ord.compare (← ptrAddress p) (← ptrAddress q))

/-! ## The floating-point environment

`docs/INTERP.md`, *The floating-point environment*. An operation that
carries the `fenvAccess` flag (in the scope of `#pragma STDC FENV_ACCESS
ON`) rounds in the dynamic rounding mode and raises its exceptions
(`FenvState.raised`), by `Float.Fenv`. One that does not computes as
above, which is right in the default mode only: one that can round,
executed in another mode, is undefined (C11 7.6.1p2: the translator may
have evaluated it in the default mode, or moved it), and the exceptions it
raises are `unknown`. Binary128 `long double` operations (AArch64), which
GCC computes by calls of its run-time library, are covered as the others
(`Float.Fenv`). -/

open Float.Fenv (Exc) in
/-- Record the exceptions `e` of an operation: raised, for one with the
`fenvAccess` flag (`flagged`); otherwise unknown, when the program can
observe them (`Ctx.fenvUsed`). -/
def raiseExc (flagged : Bool) (e : Exc) : M Unit := do
  if e == 0 then return
  let s ← get
  if flagged then set { s with fenv := { s.fenv with raised := s.fenv.raised ||| e } }
  else if s.ctx.fenvUsed then set { s with fenv := { s.fenv with unknown := s.fenv.unknown ||| e } }

/-- An operation without the `fenvAccess` flag that can round: undefined
in a rounding mode other than the default one (C11 7.6.1p2). -/
def offScope (loc : SrcPos) : M Unit := do
  if (← get).fenv.mode != .nearestEven then
    ub "fenv-access-off" loc "a floating-point operation translated with FENV_ACCESS off, executed \
      in a rounding mode other than to nearest (C11 7.6.1p2)"

def fenvUnsupported (loc : SrcPos) (what : String) : M α :=
  unsupported "fenv-access" loc s!"{what} in the scope of #pragma STDC FENV_ACCESS ON"

/-- The `Float.Fenv` operation of a floating operator. -/
def fenvOp? : ArithOp → Option Float.Fenv.Op
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | _ => none

/-- `x op y` for the operator `op` of real floating values: with the flag
(`fe`), in the dynamic mode, raising its exceptions. -/
def fenvBin (fe : Bool) (op : ArithOp) (x y : FloatBits) (loc : SrcPos) : M FloatBits := do
  let a64 := (← tgt).isAArch64
  let some o := fenvOp? op | internal loc "a floating operator that is not + - * /"
  if fe then
    match Float.Fenv.binop a64 (← get).fenv.mode o x y with
    | some (r, ex) =>
      raiseExc true ex
      noteFloat loc false [x, y] [r]
      return r
    | none => fenvUnsupported loc "floating arithmetic on operands of different formats"
  offScope loc
  let r := match o with
    | .add => x.add a64 y
    | .sub => x.sub a64 y
    | .mul => x.mul a64 y
    | .div => x.div a64 y
  noteFloat loc false [x, y] [r]
  if (← get).ctx.fenvUsed then
    raiseExc false ((Float.Fenv.binop a64 .nearestEven o x y).elim Float.Fenv.all (·.2))
  return r

/-- The operations of `LeanCFrontend.Float.Complex` rounded in the mode `rm`,
with their exceptions (`Float.Fenv`); a format they do not cover (none of
those of complex values) gives the C view's value and every exception. -/
def fenvComplexOps (a64 : Bool) (rm : IEEEFloat.RoundingMode) : Float.Complex.Ops :=
  let d := Float.Complex.Ops.default a64
  let bin (o : Float.Fenv.Op) (f : FloatBits → FloatBits → FloatBits × Nat) (x y : FloatBits) :=
    (Float.Fenv.binop a64 rm o x y).getD ((f x y).1, Float.Fenv.all)
  { add := bin .add d.add, sub := bin .sub d.sub, mul := bin .mul d.mul, div := bin .div d.div
    fma := fun x y z => (Float.Fenv.fma a64 rm x y z).getD ((d.fma x y z).1, Float.Fenv.all)
    convert := fun f x => (Float.Fenv.convert a64 rm f x).getD ((d.convert f x).1, Float.Fenv.all) }

/-- Complex arithmetic (`complexArith`), with the flag `fe`: the parts
computed by one operation each by `fenvBin`; the products and quotients of
two complex values, and a real value divided by a complex one, which GCC
computes by calls of its run-time library, by the algorithms of
`LeanCFrontend.Float.Complex` on the operations of the dynamic mode, raising
their exceptions (`docs/INTERP.md`, *The floating-point environment*): for
operands that are not all finite, whose results the algorithms' recovery
computes, the exceptions are unknown. Without the flag, those make every
exception unknown. -/
def complexArithE (fe : Bool) (op : ArithOp) (dbl : Bool) (a b : Value) (loc : SrcPos) : M Value := do
  dropSign a; dropSign b
  let bin (o : ArithOp) (x y : FloatBits) : M FloatBits := fenvBin fe o x y loc
  let neg (x : FloatBits) : M FloatBits := do
    noteFloat loc true [x] [x.neg]
    return x.neg
  let whole : M Value := do
    if fe then
      let a64 := (← tgt).isAArch64
      let o := fenvComplexOps a64 (← get).fenv.mode
      let (ops, r) : List FloatBits × LeanCFrontend.Float.Complex.CM (FloatBits × FloatBits) :=
        match a, b, op with
        | .complex x y _ _, .complex u w _ _, .mul => ([x, y, u, w], LeanCFrontend.Float.Complex.mulM o x y u w)
        | .complex x y _ _, .complex u w _ _, _ =>
          ([x, y, u, w], if dbl then LeanCFrontend.Float.Complex.divDoubleM a64 o x y u w
            else LeanCFrontend.Float.Complex.divFloatM o x y u w)
        | .float x _, .complex u w _ _, _ =>
          let z := FloatBits.zero x.format
          ([x, u, w], if dbl then LeanCFrontend.Float.Complex.divDoubleM a64 o x z u w
            else LeanCFrontend.Float.Complex.divFloatM o x z u w)
        | _, _, _ => ([], pure (.zero .binary64, .zero .binary64))
      let ((re, im), ex) := r.run 0
      raiseExc true ex
      if !ops.all (·.isFinite) then raiseExc false Float.Fenv.all
      noteFloat loc false ops [re, im]
      return .complex re im re.isNaN im.isNaN
    offScope loc
    let r ← complexArith op dbl a b loc
    raiseExc false Float.Fenv.all
    return r
  -- Computed parts have a NaN's sign free; a copied or negated part keeps
  -- its operand's (`Value.complex`).
  let both (re im : FloatBits) : Value := .complex re im re.isNaN im.isNaN
  let first (re im : FloatBits) (fi : Bool) : Value := .complex re im re.isNaN fi
  match a, b, op with
  | .complex x y _ _, .complex u w _ _, .add => return both (← bin .add x u) (← bin .add y w)
  | .complex x y _ _, .complex u w _ _, .sub => return both (← bin .sub x u) (← bin .sub y w)
  | .complex .., .complex .., .mul | .complex .., .complex .., .div => whole
  | .float x _, .complex u w _ wf, .add => return first (← bin .add x u) w wf
  | .float x _, .complex u w _ wf, .sub => return first (← bin .sub x u) (← neg w) wf
  | .float x _, .complex u w _ _, .mul => return both (← bin .mul x u) (← bin .mul x w)
  | .float .., .complex .., .div => whole
  | .complex x y _ yf, .float u _, .add => return first (← bin .add x u) y yf
  | .complex x y _ yf, .float u _, .sub => return first (← bin .sub x u) y yf
  | .complex x y _ _, .float u _, .mul => return both (← bin .mul x u) (← bin .mul y u)
  | .complex x y _ _, .float u _, .div => return both (← bin .div x u) (← bin .div y u)
  | _, _, _ => complexArith op dbl a b loc

/-- Arithmetic of a floating kind, with the flag `fe`. -/
def arithE (fe : Bool) (op : ArithOp) (kind : ArithKind) (a b : Value) (loc : SrcPos) : M Value := do
  match kind with
  | .float | .double | .longDouble => return freeF (← fenvBin fe op (← asFloat a loc) (← asFloat b loc) loc)
  | .complexFloat | .complexDouble => complexArithE fe op (kind == .complexDouble) a b loc
  | _ => arith op kind a b loc

/-- `arith`, or `arithE` for a floating kind. -/
def arithF (fe : Bool) (op : ArithOp) (kind : ArithKind) (a b : Value) (loc : SrcPos) : M Value :=
  if Ast.Fenv.floatingArith kind then arithE fe op kind a b loc else arith op kind a b loc

/-- A comparison of a floating kind, with the flag `fe`: the relational
operators raise invalid for a NaN operand, `==` and `!=` for a signalling
one (C11 F.3, F.9.3). Those of complex values, which GCC makes of two
comparisons, the second only when the first is equal, give unknown
exceptions. -/
def compareE (fe : Bool) (op : CmpOp) (kind : CmpKind) (a b : Value) (loc : SrcPos) : M Bool := do
  -- Without the flag, any floating-point operation executed in another
  -- mode than the default one is undefined (C11 7.6.1p2).
  if !fe then offScope loc
  let r ← compare op kind a b loc
  match kind with
  | .float | .double | .longDouble =>
    let x ← asFloat a loc
    let y ← asFloat b loc
    let sig := op == .lt || op == .gt || op == .le || op == .ge
    if !Float.Fenv.covered x then
      if fe then fenvUnsupported loc "an x87 long double comparison"
      raiseExc false Float.Fenv.all
    else raiseExc fe (Float.Fenv.cmpExc sig x y)
  | _ =>
    let (x, y) ← asComplex a loc
    let (u, w) ← asComplex b loc
    if fe && !Float.Fenv.covered x then fenvUnsupported loc "an x87 long double comparison"
    raiseExc false (if Float.Fenv.covered x then Float.Fenv.cmpExc false x u ||| Float.Fenv.cmpExc false y w
      else Float.Fenv.all)
  return r

/-- `compare`, or `compareE` for a floating kind. -/
def compareF (fe : Bool) (op : CmpOp) (kind : CmpKind) (a b : Value) (loc : SrcPos) : M Bool :=
  if Ast.Fenv.floatingCmp kind then compareE fe op kind a b loc else compare op kind a b loc

/-- A conversion from or to a floating type (C11 6.3.1.4, 6.3.1.5,
6.3.1.6, 6.3.1.7), with the flag `fe`: to a floating type, rounded in the
dynamic mode, raising its exceptions (invalid for a signalling NaN, even
widening); to `_Bool`, a comparison with zero; to another integer type,
truncated, raising inexact or not for a value that is not integral (C11
F.4 leaves it unspecified: an unknown exception, with the flag or without
it; an infinity, a NaN or a value out of range is undefined, 6.3.1.4p1).
Without the flag, the value is `convert`'s, and the conversion (but to the
operand's own type, which is no operation) is undefined in another mode
than the default one, as every floating-point operation without the flag. -/
def convertE (fe : Bool) (src dst : CType) (v : Value) (loc : SrcPos) : M Value := do
  let s ← get
  let t := s.ctx.target
  let p := s.ctx.prog
  let a64 := t.isAArch64
  let mode := if fe then s.fenv.mode else .nearestEven
  -- One part: the value converted to `fmt` and the exceptions, if covered.
  let part (b : FloatBits) (fmt : FloatFormat) : Option (FloatBits × Float.Fenv.Exc) :=
    if b.format == fmt then some (b, 0) else Float.Fenv.convert a64 mode fmt b
  -- To the floating format `fmt`, from the scalar `v` of type `src`, or
  -- its real part.
  let toFloat (fmt : FloatFormat) : M (Option (FloatBits × Float.Fenv.Exc)) := do
    match v, src with
    | .float b _, .float _ | .complex b _ _ _, .complex _ => return part b fmt
    | _, _ =>
      let n ← forceInt v (intKindOf? p src) loc
      return Float.Fenv.ofInt a64 mode fmt n
  match dst with
  | .float k | .complex k =>
    let fmt := t.floatFormat k
    let r ← toFloat fmt
    -- The imaginary part of a complex value converted to a complex type.
    let im : Option (FloatBits × Float.Fenv.Exc) := match v, src, dst with
      | .complex _ b _ _, .complex _, .complex _ => part b fmt
      | _, _, _ => some (.zero fmt, 0)
    if fe then
      match r, im with
      | some (re, e1), some (imv, e2) =>
        raiseExc true (e1 ||| e2)
        -- Each part converted, as `convert` records it; a conversion keeps a
        -- free sign, and an inexact one frees a NaN's (`Value.float`).
        let (rf, imf) ← match v, src with
          | .float b f, .float _ =>
            noteFloat loc (re.format == b.format) [b] [re]
            pure (f || (re.format != b.format && re.isNaN), false)
          | .complex x y fx fy, .complex _ =>
            noteFloat loc (re.format == x.format) [x] [re]
            if dst matches .complex _ then noteFloat loc (imv.format == y.format) [y] [imv]
            pure (fx || (re.format != x.format && re.isNaN),
              fy || (imv.format != y.format && imv.isNaN))
          | _, _ => pure (false, false)
        match dst with
        | .complex _ => return .complex re imv rf imf
        | _ => return .float re rf
      | _, _ => fenvUnsupported loc "a conversion between unknown floating formats"
    if !src.same dst then offScope loc
    let out ← convert src dst v loc
    match r, im with
    | some (_, e1), some (_, e2) => raiseExc false (e1 ||| e2)
    | _, _ => raiseExc false Float.Fenv.all
    return out
  | _ =>
    if !fe then offScope loc
    let out ← convert src dst v loc
    match v with
    | .float b _ | .complex b _ _ _ =>
      let im := match v with | .complex _ i _ _ => i | _ => b
      if intKindOf? p dst == some .bool then
        if Float.Fenv.covered b then raiseExc fe (Float.Fenv.cmpExc false b im)
        else if fe then fenvUnsupported loc "a conversion of an x87 long double value"
        else raiseExc false Float.Fenv.all
      else if (b.toRat?.map fun q => q.den != 1).getD false then raiseExc false Float.Fenv.inexact
    | _ => pure ()
    return out

/-- `convert`, or `convertE` for a conversion from or to a floating type. -/
def convertF (fe : Bool) (src dst : CType) (v : Value) (loc : SrcPos) : M Value :=
  if Ast.Fenv.floatingTy src || Ast.Fenv.floatingTy dst then convertE fe src dst v loc
  else convert src dst v loc

/-- The truth value of a scalar (`truthOf`), compared with zero: for a
signalling NaN, the invalid exception is unknown (the comparison carries
no flag). -/
def truthOfE (ty : CType) (v : Value) (loc : SrcPos) : M Bool := do
  match v with
  | .float b _ | .complex b _ _ _ =>
    let im := match v with | .complex _ i _ _ => i | _ => b
    raiseExc false (if Float.Fenv.covered b then Float.Fenv.cmpExc false b im else Float.Fenv.all)
  | _ => pure ()
  truthOf ty v loc

/-- Pointer plus an integer number of bytes (C11 6.5.6p8). -/
def ptrAddBytes (p : Ptr) (d : Int) (loc : SrcPos) : M Ptr := do
  match p with
  | .null =>
    if d == 0 then return .null
    ub "pointer-arithmetic" loc "arithmetic on a null pointer"
  | .int n => return .int (toBits 64 ((n : Int) + d))
  | .addr id o bounds =>
    let a ← getAlloc id
    if !a.live then
      if a.kind == .heap then ub "use-after-free" loc "arithmetic on a pointer to freed memory"
      else ub "dead-object" loc s!"arithmetic on a pointer to '{a.name}' after the end of its lifetime"
    let o' := o + d
    if o' < 0 || o' > a.size then
      ub "pointer-arithmetic" loc s!"pointer arithmetic to offset {o'} of '{a.name}' ({a.size} bytes)"
    if let some (lo, hi) := bounds then
      if o' < lo || o' > hi then
        ub "pointer-arithmetic" loc s!"pointer arithmetic to offset {o'} of '{a.name}', outside its subarray at offsets {lo} to {hi}"
    return .addr id o' bounds

/-- The hidden bounds of the variable length arrays of an array type. -/
partial def lenBounds : CType → List String
  | .array e (.variable b) => b :: lenBounds e.ty
  | .array e _ => lenBounds e.ty
  | _ => []

/-- A call that passes `v` for a parameter declared `T a[static n]`
(`OuterBound.static`) is undefined unless `v` points to the first element of
an array with at least `n` elements (C11 6.7.6.3p7): here, unless `n`
elements of `T` fit from `v` to the end of its object (or subarray). An
address without provenance is not checked. A variable length array
element's size is that of its bounds, which the body's entry statements
set (`Frame.staticChecks`). -/
def checkStaticMin (name : String) (n : Nat) (pointee : CType) (v : Value) (loc : SrcPos) : M Unit := do
  if n == 0 then return
  let bad (why : String) : M Unit :=
    ub "static-array" loc s!"argument for '{name}', declared with [static {n}], {why}"
  match v with
  | .ptr .null => bad "is a null pointer"
  | .ptr (.addr id o bounds) =>
    let a ← getAlloc id
    if !a.live then bad s!"points to '{a.name}' after the end of its lifetime"
    let hi := match bounds with
      | some (_, h) => min h a.size
      | none => a.size
    let need := n * (← typeSize pointee)
    if o + need > hi then
      bad s!"points to {hi - o} bytes of '{a.name}', fewer than {n} elements ({need} bytes)"
  | _ => pure ()

def ptrDiff (p q : Ptr) (elemSize : Nat) (loc : SrcPos) : M Int := do
  checkLivePtr p loc "subtraction of"
  checkLivePtr q loc "subtraction of"
  let d ← match p, q with
    | .addr i o .., .addr j o' .. =>
      if i != j then ub "pointer-subtract" loc "subtraction of pointers to different objects"
      let a ← getAlloc i
      if !a.live then
        if a.kind == .heap then ub "use-after-free" loc "subtraction of pointers to freed memory"
        else ub "dead-object" loc s!"subtraction of pointers to '{a.name}' after the end of its lifetime"
      pure (o - o')
    | .addr .., _ | _, .addr .. => ub "pointer-subtract" loc "subtraction of pointers to different objects"
    | _, _ => pure ((← ptrAddress p : Int) - (← ptrAddress q))
  return if elemSize == 0 then d else Int.tdiv d elemSize

/-! ## Interleaving calls with sibling evaluations

A call is indeterminately sequenced with every evaluation in a sibling
operand (C11 6.5.2.2p10), not with the operand as a whole: in
`(i * 10 + i) + f()` the call may come between the two reads of `i`. The
operands of an unsequenced node are therefore flattened through the nodes
that only compute a value from their operands' values (arithmetic,
comparisons, pointer arithmetic, unary operators and value conversions):
their *leaves* are evaluated in a chosen order, and the values are then
combined. -/

/-- An operand, flattened: a leaf (by index) or a node combining values. -/
inductive Plan where
  | leaf (idx : Nat)
  | node (e : Expr) (kids : Array Plan)
  deriving Inhabited

/-- Whether `e` is a `vlaSizeof`, whose size expression only reads hidden
bounds and constants. -/
def isVlaSizeof (e : Expr) : Bool := e.node matches .vlaSizeof ..

/-- The builtins whose operands' values the evaluation planner combines
(`combinerKids?`): Clang's elementwise builtins, of two operands, and
`__builtin_floor` and the others (`toIntegral`), of one, whose rounding
reads the mode. -/
def plannedBuiltin (b : Builtin) (n : Nat) : Bool :=
  match b with
  | .elementwise _ => n == 2
  | .toIntegral _ => n == 1
  | _ => false

/-- The operands of `e` when it only combines their values, accessing no
memory itself. A `vlaBoundExpr` of a `sizeof` type name (whose `rest` is the
`vlaSizeof`) is flattened through its size too, so that the calls of the
size and of sibling operands interleave (C11 6.5.2.2p10); its store and
`rest` run once the size is computed (`runPlan`). Its store is to a hidden
bound and `rest` reads only bounds, so no other evaluation conflicts with
them. -/
def combinerKids? (e : Expr) : Option (Array Expr) :=
  match e.node with
  | .vlaBoundExpr _ s r => if isVlaSizeof r then some #[s] else none
  | .arith _ _ a b _ | .cmp _ _ a b _ => some #[a, b]
  | .ptrAdd a b _ _ | .ptrDiff a b _ => some #[a, b]
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c => some #[a, b, c]
  | .unary _ _ x | .logNot x => some #[x]
  | .builtin b args _ _ => if plannedBuiltin b args.size then some args else none
  | .conv k x _ _ _ =>
    match k with
    | .lvalue | .arrayDecay | .functionDecay | .toVoid | .nullToPointer => none
    | _ => some #[x]
  | _ => none

theorem sizeOf_lt_of_combinerKids {e : Expr} {kids : Array Expr} {k : Expr}
    (h : combinerKids? e = some kids) (hk : k ∈ kids) : SizeOf.sizeOf k < SizeOf.sizeOf e := by
  have hn := Ast.Expr.sizeOf_node_lt e
  unfold combinerKids? at h
  generalize e.node = nd at h hn
  cases nd <;> (try simp at h)
  all_goals first
    | (subst h; simp at hk; simp at hn; (try rcases hk with rfl | rfl | rfl) <;> omega)
    | (rename_i ck _ _ _ _; cases ck <;> simp at h <;>
        (subst h; simp at hk; simp at hn; subst hk; omega))
    | (obtain ⟨-, rfl⟩ := h; simp at hk; simp at hn; subst hk; omega)
    | (obtain ⟨-, rfl⟩ := h
       have := Array.sizeOf_lt_of_mem hk; simp at hn; omega)

/-- Flatten `e`, appending its leaves to `leaves`. -/
def mkPlan (e : Expr) (leaves : Array Expr) : Plan × Array Expr :=
  match _h : combinerKids? e with
  | some kids =>
    let (ps, leaves) := kids.attach.foldl (init := (#[], leaves)) fun (ps, ls) ⟨k, _⟩ =>
      let (p, ls) := mkPlan k ls
      (ps.push p, ls)
    (.node e ps, leaves)
  | none => (.leaf leaves.size, leaves.push e)
termination_by e
decreasing_by exact sizeOf_lt_of_combinerKids _h (by assumption)

/-- Whether combining at the node `e` acts on the floating-point
environment: a floating-point operation (`floatOpNode`) with the
`fenvAccess` flag, which reads the dynamic rounding mode and raises its
exceptions, or any one in a program that observes the environment
(`Ctx.fenvUsed`: its exceptions are unknown there, and it is undefined in
another mode than the default one). Its place among the calls of its
siblings' leaves, which may change the mode or test the flags, is a
choice (`evalInterleaved`). -/
def envEvent (used : Bool) (e : Expr) : Bool :=
  floatOpNode e && (used || match e.node with
    | .arith _ _ _ _ fe | .cmp _ _ _ _ fe | .conv _ _ _ fe _ | .builtin _ _ _ fe => fe
    | _ => false)

/-- Whether combining at the node `e` uses a pointer value, checking that
it does not point to a dead object (`checkLivePtr`): a pointer comparison,
pointer arithmetic, `!` of a pointer, or a conversion from a pointer. A
sibling call may free what it points to, so its place among the calls is a
choice too (`evalInterleaved`), as for an `envEvent`: in
`(p != 0) + release()` the comparison may come before the call. -/
def ptrEvent (e : Expr) : Bool :=
  match e.node with
  | .cmp _ .pointer _ _ _ | .ptrAdd .. | .ptrDiff .. | .vmPtrAdd .. | .vmPtrDiff .. => true
  | .logNot x | .conv _ x _ _ _ => (x.ty.ty matches .pointer _)
  | _ => false

/-- An `envEvent` or a `ptrEvent`: a node whose place among the calls of
its siblings' leaves is a choice. -/
def planEvent (used : Bool) (e : Expr) : Bool := envEvent used e || ptrEvent e

/-- Whether a plan has a node that is a `planEvent`. -/
partial def Plan.hasEvent (used : Bool) : Plan → Bool
  | .leaf _ => false
  | .node e kids => planEvent used e || kids.any (Plan.hasEvent used)

/-- Whether a plan makes a pointer of a value that is not one (an integer
converted to a pointer, which may regain the provenance of an allocation,
`intToPtr`). -/
partial def Plan.makesPtr : Plan → Bool
  | .leaf _ => false
  | .node e kids =>
    (match e.node with
      | .conv _ x _ _ _ => (e.ty.ty matches .pointer _) && !(x.ty.ty matches .pointer _)
      | _ => false) || kids.any Plan.makesPtr

/-- The leaves (by index) of a plan, appended to `acc`. -/
partial def Plan.leaves : Plan → Array Nat → Array Nat
  | .leaf i, acc => acc.push i
  | .node _ kids, acc => kids.foldl (fun acc k => k.leaves acc) acc

/-- The `planEvent` nodes of a plan, appended to `evs` innermost first,
each replaced by the leaf `base + k` (`k` its index in `evs`), in the plan
returned and in the events that contain it. -/
partial def Plan.extractEvents (used : Bool) (base : Nat) (pl : Plan) (evs : Array Plan) :
    Plan × Array Plan :=
  match pl with
  | .leaf i => (.leaf i, evs)
  | .node e kids =>
    let (kids, evs) := kids.foldl (init := (#[], evs)) fun (ks, evs) k =>
      let (k, evs) := k.extractEvents used base evs
      (ks.push k, evs)
    if planEvent used e then (.leaf (base + evs.size), evs.push (.node e kids)) else (.node e kids, evs)

/-! ## Functions -/

/-! ### Type compatibility

`compatT` is decided by `compatCM`, which takes the pointer-equality
shortcut (`sameOr`) at every component, and compares
each pair of function types once, through a memo of the pairs met
(`CompatMemo`): the elaborator shares the components of types, so that a
type may be exponentially larger as a tree than in memory (a chain of
typedefs, each a pointer to a function taking and returning the one
before, issue #298), and a structural walk of a type compared with itself,
as a call through a pointer of the function's own type is, or with an equal
type built from another chain, would take time exponential in its depth.
Its specification, by structural recursion, is `compatSpecC`, reflexive
(`compatSpecC_refl`), as the shortcut needs. -/

/-- An array length that is not a constant. -/
def notConstLen (l : ArrayLen) : Bool := l matches .incomplete | .variable _ | .unspecified

/-- Whether the default argument promotions (C11 6.5.2.2p6) leave `t`
unchanged (for an atomic type, its base). -/
def promotionInvariant (p : Program) : CType → Bool
  | .float .float => false
  -- An atomic type is as its base (`Elab.selfPromoting`).
  | .atomic b _ _ => promotionInvariant p b
  | t => match intKindOf? p t with
    | some k => !(k matches .bool | .char | .schar | .uchar | .short | .ushort)
    | none => true

mutual
/-- Type compatibility (C11 6.2.7), within one translation unit, and of
the entries of a linked program that stand for a tag's forward declarations
and its completions in separate units, or for definitions of separate units
compatible though not the same type (`Program.linkedTagCompat`): the
specification, by structural recursion. -/
def compatSpecC (p : Program) : CType → CType → Bool
  | .enum e, .int k | .int k, .enum e => intKindOf? p (.enum e) == some k
  | .pointer a, .pointer b => compatSpecQ p a b
  -- 6.7.6.2p6: arrays whose sizes are not both constant are compatible
  -- (they must have the same size when used together: not checked).
  | .array a n, .array b m => compatSpecQ p a b && (n == m || notConstLen n || notConstLen m)
  | .function f, .function g => compatSpecF p f g
  -- Atomic versions of compatible types of the same size, whatever their
  -- alignments (`Check.Compatible`): those of a structure formed before
  -- and after its completion are compatible, as in GCC.
  -- (Of the entry of forward declarations of a linked program, below, and
  -- one of the completions, whatever their sizes: 0 for the incomplete one.)
  | .atomic a sz _, .atomic b sz' _ => sz == sz' && compatSpecC p a b || p.linkedTagCompatTy a b
  -- In a linked program, the entry of forward declarations linked with
  -- several completions of the tag and each of them, and two compatible
  -- definitions of separate units (C11 6.2.7p1, across units;
  -- `Program.linkedTagCompat`).
  | .composite i, .composite j => i == j || p.linkedTagCompat i j
  | a, b => a.same b
termination_by structural a => a
def compatSpecQ (p : Program) : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q.cvr == q'.cvr && compatSpecC p t t'
termination_by structural a => a
/-- Function type compatibility (C11 6.7.6.3p15), of the unqualified
return and parameter types. When only one type has a prototype, it must
not be variadic, and each parameter type must be unchanged by the default
argument promotions. -/
def compatSpecF (p : Program) : FunType → FunType → Bool
  | .mk (.mk r _ _) ps v pr, .mk (.mk r' _ _) ps' v' pr' =>
    compatSpecC p r r' &&
    match pr, pr' with
    | true, true => compatSpecL p ps ps' && v == v'
    | true, false => !v && ps.all (promotionInvariant p ·.ty)
    | false, true => !v' && ps'.all (promotionInvariant p ·.ty)
    | false, false => true
termination_by structural f => f
/-- Parameter lists of the same length whose unqualified types are
pairwise compatible. -/
def compatSpecL (p : Program) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: as, .mk t' _ _ :: bs => compatSpecC p t t' && compatSpecL p as bs
  | _, _ => false
termination_by structural l => l
end

mutual
theorem compatSpecC_refl (p : Program) : ∀ t : CType, compatSpecC p t t = true
  | .void | .int _ | .enum _ | .float _ | .complex _ | .nullptr => by
    simp [compatSpecC, CType.same_refl]
  | .composite _ => by simp [compatSpecC]
  | .pointer a => by simp [compatSpecC, compatSpecQ_refl p a]
  | .array a n => by simp [compatSpecC, compatSpecQ_refl p a]
  | .function f => by simp [compatSpecC, compatSpecF_refl p f]
  | .atomic a _ _ => by simp [compatSpecC, compatSpecC_refl p a]
theorem compatSpecQ_refl (p : Program) : ∀ a : QualType, compatSpecQ p a a = true
  | .mk t _ _ => by simp [compatSpecQ, compatSpecC_refl p t]
theorem compatSpecF_refl (p : Program) : ∀ f : FunType, compatSpecF p f f = true
  | .mk (.mk r _ _) ps _ pr => by
    cases pr <;> simp [compatSpecF, compatSpecC_refl p r, compatSpecL_refl p ps]
theorem compatSpecL_refl (p : Program) : ∀ l : List QualType, compatSpecL p l l = true
  | [] => by simp [compatSpecL]
  | .mk t _ _ :: as => by simp [compatSpecL, compatSpecC_refl p t, compatSpecL_refl p as]
end

/-- Pairs of function types found compatible or not, by the pair of their
addresses (`PairMemo`). -/
abbrev CompatMemo (p : Program) := PairMemo (compatSpecC p)

/-- What the comparisons return: the memo, and the result with its proof. -/
abbrev CompatRes (p : Program) (x : Bool) := PairRes (compatSpecC p) x

/-- Compatible at once when `a` and `b` are the same value in memory
(where `TypeIntern.typeEqC` returns at once, and `compatSpecC` is
reflexive), otherwise `k` (`Ast.PairMemo.sameOr`). -/
@[inline] def sameOr (p : Program) (S : Squash (CompatMemo p)) (a b : CType)
    (k : Unit → CompatRes p (compatSpecC p a b)) : CompatRes p (compatSpecC p a b) :=
  PairMemo.sameOr (fun _ => true) (compatSpecC_refl p) S a b k

mutual
/-- `compatSpecC`, with the pointer-equality shortcut at every type
(`sameOr`), and through the memo of pairs of function types: each
pair of function types met again, as the return type and as a parameter
of the next level of two chains of typedefs built separately, is compared
once. (Each a `partial def` whose result carries its proof.) -/
partial def compatCM (p : Program) (S : Squash (CompatMemo p)) (a b : CType) :
    CompatRes p (compatSpecC p a b) :=
  sameOr p S a b fun _ =>
    match ha : a, hb : b with
    | .pointer x, .pointer y =>
      let r := compatQM p S x y
      ⟨r.1, by simp [compatSpecC, r.2]⟩
    | .array x n, .array y m =>
      let r := compatQM p S x y
      ⟨(r.1.1, r.1.2 && (n == m || notConstLen n || notConstLen m)), by simp [compatSpecC, r.2]⟩
    | .function f, .function g =>
      let r := compatFunNode p S a b f g (by rw [ha, hb]; simp [compatSpecC])
      ⟨r.1, by simp [compatSpecC, r.2]⟩
    | .atomic x sz _, .atomic y sz' _ =>
      if hsz : (sz == sz') = true then
        let r := compatCM p S x y
        ⟨(r.1.1, r.1.2 || p.linkedTagCompatTy x y), by simp only [compatSpecC, r.2, hsz, Bool.true_and]⟩
      else ⟨(S, p.linkedTagCompatTy x y), by simp only [compatSpecC]; simp [hsz]⟩
    | a, b => ⟨(S, compatSpecC p a b), rfl⟩

/-- Two function types, the nodes `a` and `b`, through the memo. -/
partial def compatFunNode (p : Program) (S : Squash (CompatMemo p)) (a b : CType) (f g : FunType)
    (hab : compatSpecC p a b = compatSpecF p f g) : CompatRes p (compatSpecF p f g) :=
  let r := PairMemo.through S a b fun S =>
    let r := compatFM p S f g
    ⟨r.1, by rw [r.2, hab]⟩
  ⟨r.1, by rw [r.2, hab]⟩

partial def compatQM (p : Program) (S : Squash (CompatMemo p)) (a b : QualType) :
    CompatRes p (compatSpecQ p a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    -- The qualifiers first: a mismatch there ends the walk.
    if hq : (q.cvr == q'.cvr) = true then
      let r := compatCM p S t t'
      ⟨r.1, by simp only [compatSpecQ, r.2, hq, Bool.true_and]⟩
    else ⟨(S, false), by simp only [compatSpecQ]; simp [hq]⟩

partial def compatFM (p : Program) (S : Squash (CompatMemo p)) (f g : FunType) :
    CompatRes p (compatSpecF p f g) :=
  match f, g with
  | .mk (.mk r rq rw) ps v pr, .mk (.mk r' rq' rw') ps' v' pr' =>
    let rr := compatCM p S r r'
    if hr : rr.1.2 = true then
      match pr, pr' with
      | true, true =>
        let rl := compatLM p rr.1.1 ps ps'
        ⟨(rl.1.1, rl.1.2 && v == v'), by simp [compatSpecF, ← rr.2, hr, rl.2]⟩
      | true, false =>
        ⟨(rr.1.1, !v && ps.all (promotionInvariant p ·.ty)), by simp [compatSpecF, ← rr.2, hr]⟩
      | false, true =>
        ⟨(rr.1.1, !v' && ps'.all (promotionInvariant p ·.ty)), by simp [compatSpecF, ← rr.2, hr]⟩
      | false, false => ⟨(rr.1.1, true), by simp [compatSpecF, ← rr.2, hr]⟩
    else ⟨(rr.1.1, false), by simp [compatSpecF, ← rr.2, hr]⟩

partial def compatLM (p : Program) (S : Squash (CompatMemo p)) (l l' : List QualType) :
    CompatRes p (compatSpecL p l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [compatSpecL]⟩
  | .mk t _ _ :: as, .mk t' _ _ :: bs =>
    let r := compatCM p S t t'
    if hr : r.1.2 = true then
      let rs := compatLM p r.1.1 as bs
      ⟨rs.1, by simp [compatSpecL, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [compatSpecL, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [compatSpecL]⟩
end

/-- Type compatibility (C11 6.2.7), within one translation unit
(`compatSpecC`). -/
def compatT (p : Program) (a b : CType) : Bool := (compatCM p default a b).1.2

/-- Compatibility of qualified types: the same qualifiers, and compatible
types (`compatSpecQ`). -/
def compatQ (p : Program) (a b : QualType) : Bool := (compatQM p default a b).1.2

/-- Function type compatibility (C11 6.7.6.3p15, `compatSpecF`). -/
def compatFn (p : Program) (f g : FunType) : Bool := (compatFM p default f g).1.2

/-- Argument and parameter types agree for a call without a prototype
(C11 6.5.2.2p6): compatible; or one is a signed integer type and the other
the corresponding unsigned type, with a value representable in both; or
both are pointers to qualified or unqualified versions of a character type
or `void`. -/
def argCompat (p : Program) (t : Target) (arg param : QualType) (v : Value) : Bool :=
  let charOrVoid : QualType → Bool := fun q => match q.ty with
    | .void => true
    | ty => (intKindOf? p ty).any isCharKind
  compatQ p arg.unqual param.unqual ||
  match arg.ty, param.ty with
  | .pointer a, .pointer b => charOrVoid a && charOrVoid b
  | _, _ =>
  match intKindOf? p arg.ty, intKindOf? p param.ty, v with
  | some a, some b, .int x =>
    a.rank == b.rank && t.isSigned a != t.isSigned b &&
      t.intMin a ≤ x && x ≤ t.intMax a && t.intMin b ≤ x && x ≤ t.intMax b
  | _, _, _ => false

/-- The type `want` of a `va_arg` agrees with the type `arg` of the
argument (C11 7.16.1.1p2): compatible; or one is a signed integer type and
the other the corresponding unsigned type, with a value representable in
both; or one is a pointer to `void` and the other a pointer to a character
type; or, as C23 adds, both are pointers to qualified or unqualified
versions of compatible types. -/
def vaArgCompat (p : Program) (t : Target) (arg want : QualType) (v : Value) : Bool :=
  let isVoid : QualType → Bool := fun q => q.ty matches .void
  let isChar : QualType → Bool := fun q => (intKindOf? p q.ty).any isCharKind
  compatQ p arg.unqual want.unqual ||
  match arg.ty, want.ty with
  | .pointer a, .pointer b =>
    compatT p a.ty b.ty || (isVoid a && isChar b) || (isChar a && isVoid b)
  | _, _ =>
  match intKindOf? p arg.ty, intKindOf? p want.ty, v with
  | some a, some b, .int x =>
    a.rank == b.rank && t.isSigned a != t.isSigned b &&
      t.intMin a ≤ x && x ≤ t.intMax a && t.intMin b ≤ x && x ≤ t.intMax b
  | _, _, _ => false

/-- The largest variable length array the interpreter allocates. -/
def vlaLimit : Nat := 2 ^ 28

/-- The element type of a (multidimensional) array that is not an array. -/
partial def innermostElem : CType → CType
  | .array e _ => innermostElem e.ty
  | t => t

/-- Allocate a block's objects. -/
def enterLocals (names : Array String) (loc : SrcPos) : M (Array AllocId) := do
  let s ← get
  let info := s.ctx.localInfo[s.frame.fn]?.getD {}
  let mut ids := #[]
  for n in names do
    let some lv := info[n]? | internal loc s!"unknown local object '{n}'"
    let size ← typeSize lv.type.ty
    let id ← newAlloc (if lv.source.isEmpty then n else lv.source) .auto size lv.align
      (Array.replicate size .undef) (some lv.type.ty)
    modify fun s => { s with frame := { s.frame with locals := s.frame.locals.insert n id } }
    ids := ids.push id
  return ids

def localLV (name : String) (loc : SrcPos) : M LVal := do
  let s ← get
  let info := s.ctx.localInfo[s.frame.fn]?.getD {}
  let some lv := info[name]? | internal loc s!"unknown local object '{name}'"
  let id ← match s.frame.locals[name]? with
    | some id => pure id
    | none => do
      let ids ← enterLocals #[name] loc
      pure ids[0]!
  return { ptr := .addr id 0, ty := lv.type, align := alignOf s.ctx.prog s.ctx.target lv.type.ty }

mutual
/-- The alignment an access through the lvalue `e` needs: its type's,
reduced by the placement of the members on its path (a packed member, or a
member of a packed structure, is accessed unaligned, as GCC does). It is
computed from the expression alone; a pointer that is not the decay of an
array lvalue gives its pointee type's alignment. -/
partial def lvalueAlign (e : Expr) : M Nat := do
  match e.node with
  | .member x c i =>
    let some m := (← prog).composites[c]?.bind (·.members[i]?) | typeAlign e.ty.ty
    let base ← if x.cat == .lvalue then lvalueAlign x else typeAlign x.ty.ty
    return min (min base m.align) (← typeAlign e.ty.ty)
  | .bitField .. => return 1
  | .deref p _ => derefAlign p e.ty.ty
  | .complexPart _ x =>
    if x.cat == .lvalue then return min (← lvalueAlign x) (← typeAlign e.ty.ty)
    else typeAlign e.ty.ty
  | _ => typeAlign e.ty.ty

/-- The alignment of `*p` (of type `ty`): reduced when `p` is an element
address of an array lvalue whose own alignment is reduced (`p.a[1]` for an
array `a` in a packed structure). -/
partial def derefAlign (p : Expr) (ty : CType) : M Nat := do
  let natural ← typeAlign ty
  let arr? : Option Expr := match p.node with
    | .conv .arrayDecay y _ _ _ => some y
    | .ptrAdd q _ _ _ => match q.node with
      | .conv .arrayDecay y _ _ _ => some y
      | _ => none
    | _ => none
  match arr? with
  | some y => if y.cat == .lvalue then return min natural (← lvalueAlign y) else return natural
  | none => return natural
end

partial def isConstType : CType → Quals → Bool
  | .array e _, q => q.const || isConstType e.ty e.quals
  | _, q => q.const

def markReadOnly (p : Ptr) : M Unit := do
  if let .addr id .. := p then
    modify fun s => { s with mem := s.mem.modify id fun a => { a with readOnly := true } }

/-- `__builtin_floor` and the others (`Builtin.toIntegral op`) of the
value `v`: docs/INTERP.md, *Rounding to an integral value*. The rounding
and its exceptions are one environment event (`envEvent`), after the
operand's evaluation, which may change the mode (`combinerKids?`). -/
def toIntegral (op : IntegralOp) (fe : Bool) (v : Value) (loc : SrcPos) : M Value := do
  let x ← asFloat v loc
  let a64 := (← tgt).isAArch64
  if !fe then offScope loc
  let mode := (← get).fenv.mode
  let rm : IEEEFloat.RoundingMode := match op with
    | .floor => .down | .ceil => .up | .trunc => .towardZero | .round => .nearestAway
    | .rint => mode
  let (r, inexact) := x.roundIntegral a64 rm
  -- Invalid for a signalling NaN (an x87 encoding outside the model is
  -- one, `x87.isSNaN`).
  let invalidE := if x.isSNaN then Float.Fenv.invalid else 0
  let inexactE := if inexact then Float.Fenv.inexact else 0
  if op matches .rint then
    -- F.10.6.4: inexact exactly when the result differs from `x`.
    raiseExc fe (invalidE ||| inexactE)
  else
    -- Whether the others raise inexact C leaves unspecified (F.10p7).
    raiseExc fe invalidE
    raiseExc false inexactE
  noteFloat loc false [x] [r]
  return freeF r

/-- Clang's elementwise builtin `op` (`name`) of the values `a` and `b`:
IEEE 754-2019's result (a signalling NaN operand does not free it), and
its exception, which is not observable outside the scope of `FENV_ACCESS
ON` (docs/INTERP.md, *Clang's elementwise builtins*). Nothing rounds, but
without the flag it is undefined in a mode other than the default one, as
every floating-point operation is (`offScope`). -/
def elementwise (op : MinMaxOp) (name : String) (fe : Bool) (a b : Value) (loc : SrcPos) : M Value := do
  let x ← asFloat a loc
  let y ← asFloat b loc
  if !fe then offScope loc
  let number := op matches .minimumNumber | .maximumNumber
  let max := op matches .maximum | .maximumNumber
  let some (r, ex) := Float.Fenv.minMax (← tgt).isAArch64 number max x y
    | internal loc s!"{name} of operands that are not both float or both double"
  raiseExc fe ex
  noteFloat loc false [] [r]
  return freeF r

/-- The value of a node that only combines its operands' values `vs`. -/
def combine (e : Expr) (vs : Array Value) : M Value := do
  let loc := e.loc
  match e.node with
  | .arith op kind _ _ fe => arithF fe op kind vs[0]! vs[1]! loc
  | .cmp op kind _ _ fe => return .int (if (← compareF fe op kind vs[0]! vs[1]! loc) then 1 else 0)
  | .ptrAdd _ _ sz sub =>
    let q ← asPtr vs[0]! loc
    let i ← forceInt vs[1]! none loc
    return .ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)
  | .ptrDiff _ _ sz => return .int (← ptrDiff (← asPtr vs[0]! loc) (← asPtr vs[1]! loc) sz loc)
  | .vmPtrAdd _ _ _ sub =>
    let q ← asPtr vs[0]! loc
    let i ← forceInt vs[1]! none loc
    let sz ← forceInt vs[2]! none loc
    return .ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)
  | .vmPtrDiff .. =>
    let sz ← forceInt vs[2]! none loc
    return .int (← ptrDiff (← asPtr vs[0]! loc) (← asPtr vs[1]! loc) sz.toNat loc)
  | .unary op kind _ => unaryOp op kind vs[0]! loc
  | .builtin (.elementwise op) _ n fe => elementwise op n fe vs[0]! vs[1]! loc
  | .builtin (.toIntegral op) _ _ fe => toIntegral op fe vs[0]! loc
  | .logNot x => return .int (if (← truthOfE x.ty.ty vs[0]! loc) then 0 else 1)
  | .conv .toTransparentUnion x _ _ _ => toTransparent x.ty.ty e.ty.ty vs[0]! loc
  | .conv _ x _ fe _ =>
    if runtimeFloatConv x e.ty.ty then convertE fe x.ty.ty e.ty.ty vs[0]! loc
    else convert x.ty.ty e.ty.ty vs[0]! loc
  | _ => internal loc "combining the operands of a node that is not a value combinator"


/-- The store of an assignment: sequenced after the value computations of
its operands, unsequenced with their side effects (log range `r`). -/
def store (lv : LVal) (v : Value) (r : Nat × Nat) (loc : SrcPos) : M Value := do
  let stored ← writeLV lv v loc
  let st := (← get).log.back!
  checkStore loc r st
  match lv.bf with
  | some _ => return stored
  | none => return v


/-- Allocate a parameter object. -/
def enterLocals' (v : LocalVar) (_loc : SrcPos) : M AllocId := do
  let size ← typeSize v.type.ty
  let id ← newAlloc (if v.source.isEmpty then v.name else v.source) .auto size v.align
    (Array.replicate size .undef) (some v.type.ty)
  modify fun s => { s with frame := { s.frame with locals := s.frame.locals.insert v.name id } }
  return id


/-- The subobject at `path` of the object `lv`. -/
def subobject (lv : LVal) (path : Array SubobjectStep) (loc : SrcPos) : M LVal := do
  let mut cur := lv
  for st in path do
    match st with
    | .member c i =>
      let (_, m) ← getMember c i loc
      match m.bitField with
      | some bf => cur := { ptr := cur.ptr, ty := m.type, align := 1, bf := some bf }
      | none =>
        let ma ← typeAlign m.type.ty
        cur := { ptr := ptrOffset cur.ptr m.offset, ty := m.type, align := min (min cur.align m.align) ma }
    | .element i =>
      let .array et _ := cur.ty.ty | internal loc "element of a non-array"
      let es ← typeSize et.ty
      cur := { ptr := ptrOffset cur.ptr (i * es), ty := et, align := min cur.align (← typeAlign et.ty) }
  return cur


/-- End the lifetimes of variable length arrays (C11 6.2.4p7). -/
def freeVLAs (names : Array String) : M Unit := do
  for n in names do
    if let some id := (← get).frame.locals[n]? then
      if (← getAlloc id).live then killAlloc id


/-- Whether the jump target `t` is inside `st` (a `case` or `default` of an
enclosing switch is never inside a nested switch). -/
def contains (t : Seek) (st : Stmt) : Bool :=
  match st with
  | .label n s => t == .label n || contains t s
  | .case lo hi s =>
    (match t with | .caseV v => lo ≤ v && v ≤ hi | _ => false) || contains t s
  | .default s => t == .dflt || contains t s
  | .block _ body => body.any (contains t)
  | .ite _ a b => contains t a || contains t b
  | .while _ b | .doWhile b _ | .for _ _ b _ => contains t b
  | .switch _ b => (t matches .label _) && contains t b
  | _ => false
termination_by st


/-- The end of the interpreter's recursion budget (see `Fuel`). -/
def outOfDepth : M α := throw (.outOfFuel "the interpreter's recursion budget is exhausted")

/-!
## The evaluator

The evaluator's functions are mutually recursive (expressions contain
statement expressions and calls, statements contain expressions). Each takes
a recursion budget `dn` as its first argument, which every call decreases,
so that the definitions are structurally recursive and total: they can be
reasoned about (`Interp/ConstFoldProof.lean`). The budget never runs out
before the step budget does: along any chain of nested calls, at most five
calls are made between two that `tick` (the longest is a call of `qsort`'s
comparison function: `evalRV`, `callPtr`, `callFunction`, `callExternal`,
`callPtr`, `callFunction`, `exec`), and each `tick` uses one step, so the
nesting depth is less than 6 times the steps used plus 6. The entry points
(`evalRV`, `callFunction`) give a budget of 8 times the remaining steps
plus 8.
-/

/-- Set the hidden bound `b` to the size `n` (`Stmt.vlaBound`,
`ExprNode.vlaBoundExpr`): C11 6.7.6.2p5 requires it to be positive; then
the `[static n]` preconditions waiting for this bound are checked. -/
def setBound (b : String) (n : Int) (loc : SrcPos) : M Unit := do
  let t ← tgt
  if n ≤ 0 then
    ub "vla-size" loc s!"variable length array bound {n} is not positive"
  if n > t.intMax t.sizeT then
    ub "vla-size" loc s!"variable length array bound {n} is too large"
  let lv ← localLV b loc
  let _ ← writeLV lv (.int n) loc (init := true)
  -- The `[static n]` preconditions waiting for this bound (a variable
  -- `n` is this bound's value).
  let pend := (← get).frame.staticChecks
  if !pend.isEmpty then
    let pend := pend.map fun c =>
      { c with waits := c.waits.filter (· != b),
               len := if c.len == .variable b then .fixed n.toNat else c.len }
    modify fun s => { s with frame := { s.frame with staticChecks := pend.filter (!·.waits.isEmpty) } }
    for c in pend do
      if c.waits.isEmpty then
        if let .fixed k := c.len then checkStaticMin c.name k c.elem c.arg c.loc

/-- The label a computed goto (`goto *v`, `Stmt.computedGoto`) goes to: `v`
must be the address of a label of the current function, taken in any
activation of it or by a static initialiser; the jump continues in the
current activation (`docs/INTERP.md`, *Labels as values*). -/
def computedGotoLabel (v : Value) (loc : SrcPos) : M String := do
  let p ← asPtr v loc
  checkLivePtr p loc "goto * to"
  let s ← get
  let fnName (i : Nat) : String := (s.ctx.prog.functions[i]?.map (·.name)).getD "?"
  match p with
  | .addr id off _ =>
    let a ← getAlloc id
    match a.kind with
    | .label fn l =>
      if off != 0 then
        ub "computed-goto-target" loc s!"goto * to an address {off} bytes from that of the label '{l}'"
      if fn != s.frame.fn then
        ub "computed-goto-function" loc
          s!"goto * to the label '{l}' of the function '{fnName fn}', in the function '{fnName s.frame.fn}'"
      return l
    | _ => ub "computed-goto-target" loc s!"goto * to an address in '{a.name}', which is not the address of a label"
  | .null => ub "computed-goto-target" loc "goto * to a null pointer"
  | .int n =>
    ub "computed-goto-target" loc s!"goto * to the address 0x{String.ofList (Nat.toDigits 16 n)}, which is not the address of a label"

namespace Fuel

mutual
/-- Whether the lvalue `e` designates, directly, a part of a member of a
`may_alias` structure or union (`Composite.mayAlias`): the member, a part
of it (`p->m.n`, `__real__ p->z`) or an element of an array it is
(`p->a[0]`), as GCC 14 exempts them (an access through a pointer stored
elsewhere, `double *q = p->a; q[0]`, is not). -/
partial def lvMemberMayAlias (e : Expr) : M Bool := do
  match e.node with
  | .member x c i | .bitField x c i =>
    let (comp, _) ← getMember c i e.loc
    if comp.mayAlias then return true else lvMemberMayAlias x
  | .complexPart _ x => lvMemberMayAlias x
  | .deref p _ => ptrMemberMayAlias p
  | _ => return false
/-- `lvMemberMayAlias` of the array that the pointer `p` points into, when
`p` is the array's decay, plus or minus an offset. -/
partial def ptrMemberMayAlias (p : Expr) : M Bool := do
  match p.node with
  | .conv .arrayDecay x .. => lvMemberMayAlias x
  | .ptrAdd q _ _ _ => ptrMemberMayAlias q
  | _ => return false
end

mutual


/-- The object an lvalue designates. -/
def evalLV (dn : Nat) (e : Expr) : M LVal := do
  let dn + 1 := dn | outOfDepth
  tick
  let loc := e.loc
  -- How the accesses through the lvalue are classified (`Interp/Touch.lean`).
  let repr := lvRepr e
  let part := isPartLv e
  match e.node with
  | .var (.local n) =>
    let s ← get
    let some id := s.frame.locals[n]? | internal loc s!"local object '{n}' is not live"
    return { ptr := .addr id 0, ty := e.ty, align := ← varAlign id e.ty.ty, repr, part }
  | .var (.global sym _) | .stringLit sym =>
    let some id := (← get).symbols[sym]? | internal loc s!"unknown symbol '{sym}'"
    return { ptr := .addr id 0, ty := e.ty, align := ← varAlign id e.ty.ty, repr, part }
  | .deref x _ =>
    let p ← asPtr (← evalRV dn x) loc
    -- Designating an object through a pointer to a dead one uses it
    -- (`&*p`, which does not, is `evalRV`'s).
    checkLivePtr p loc "dereference of"
    -- An array designated through a pointer (`a[i]` of `int a[2][3]`) is a
    -- subarray.
    let ext ← match p, e.ty.ty with
      | .addr _ o .., .array _ (.fixed _) | .addr _ o .., .array _ (.variable _) =>
        pure (some (o, o + (← typeSize e.ty.ty)))
      | _, _ => pure none
    return { ptr := p, ty := e.ty, align := ← derefAlign x e.ty.ty, ext, repr, part,
             mayAlias := ← ptrMemberMayAlias x }
  | .member x c i =>
    let base ← objectOf dn x
    let (comp, m) ← getMember c i loc
    let ma ← typeAlign m.type.ty
    let ptr := ptrOffset base.ptr m.offset
    -- An array member of a structure, other than its last (which code may
    -- use as a flexible array), is a subarray.
    let ext ← match ptr, m.type.ty with
      | .addr _ o .., .array _ (.fixed _) =>
        if !comp.isUnion && i + 1 < comp.members.size then
          pure (some (o, o + (← typeSize m.type.ty)))
        else pure none
      | _, _ => pure none
    -- A member is as aligned as its placement (`Member.align`, reduced for
    -- a packed member) within its containing object.
    return { ptr, ty := e.ty, align := min (min base.align m.align) ma, ext, repr, part,
             mayAlias := base.mayAlias || comp.mayAlias }
  | .bitField x c i =>
    let base ← objectOf dn x
    let (comp, m) ← getMember c i loc
    return { ptr := base.ptr, ty := e.ty, align := 1, bf := m.bitField, repr, part,
             mayAlias := base.mayAlias || comp.mayAlias }
  | .complexPart imag x =>
    -- The part object: offset 0 (real) or `sizeof (R)` (imaginary) of the
    -- complex object, of the real type.
    let base ← evalLV dn x
    match x.ty.ty with
    | .complex _ =>
      let off ← if imag then typeSize e.ty.ty else pure 0
      return { ptr := ptrOffset base.ptr off, ty := e.ty, align := min base.align (← typeAlign e.ty.ty),
               partOf := some (off, x.ty.ty), repr, part, mayAlias := lvMayAlias base }
    | _ => internal loc "the part of an lvalue that is not complex"
  | .compoundLit n steps =>
    let lv ← localLV n loc
    runInit dn lv steps loc
    if isConstType lv.ty.ty lv.ty.quals then markReadOnly lv.ptr
    return { lv with repr, part }
  | _ => return { (← materialize dn e) with repr, part }
termination_by structural dn

/-- The value of the chosen arm `a` of a conditional operator when
`armCarries a`: the conversion to the result's type, with a missing
operand value passed through (`carriesMissing`). -/
def condConv (dn : Nat) (a : Expr) : M Value := do
  let dn + 1 := dn | outOfDepth
  tick
  match a.node with
  | .conv _ x _ fe _ =>
    let v ← if armCarries x then condConv dn x else evalRV dn x
    -- A pointer to a dead object passes as a missing value does: only a
    -- use of the conditional's result uses it.
    if v == .missing || (← isDeadPtr v) then return v
    if runtimeFloatConv x a.ty.ty then convertE fe x.ty.ty a.ty.ty v a.loc
    else convert x.ty.ty a.ty.ty v a.loc
  | _ => internal a.loc "a conditional arm that is not a conversion"
termination_by structural dn

/-- The object of a member access: an lvalue, or a temporary holding an
rvalue structure (C11 6.2.4p8). -/
def objectOf (dn : Nat) (x : Expr) : M LVal := do
  let dn + 1 := dn | outOfDepth
  if x.cat == .lvalue then evalLV dn x else materialize dn x
termination_by structural dn

def materialize (dn : Nat) (e : Expr) : M LVal := do
  let dn + 1 := dn | outOfDepth
  let v ← evalRV dn e
  if v == .missing then
    ub "no-return-value" e.loc "use of the value of a function that returned without one"
  let .agg bs := v | internal e.loc "an lvalue was expected"
  let n ← typeSize e.ty.ty
  let id ← newAlloc "a temporary" .temp n (← typeAlign e.ty.ty) bs (some e.ty.ty)
  modify fun s => { s with temps := s.temps.push id }
  return { ptr := .addr id 0, ty := e.ty, align := ← typeAlign e.ty.ty }
termination_by structural dn

/-- Evaluate unsequenced operands, flattened (see `Plan`): the leaves of all
of them in a chosen order, then the nodes that combine their values; with
calls among the leaves and nodes that act on the floating-point
environment, by `evalInterleaved`. -/
def evalOperands (dn : Nat) (loc : SrcPos) (es : Array Expr) : M (Array Value × Nat × Nat) := do
  let dn + 1 := dn | outOfDepth
  let (plans, leaves) := es.foldl (init := (#[], #[])) fun (ps, ls) e =>
    let (p, ls) := mkPlan e ls
    (ps.push p, ls)
  let s ← get
  if leaves.any (mayCall s.ctx.pureFns) && plans.any (Plan.hasEvent s.ctx.fenvUsed) then
    evalInterleaved dn loc plans leaves
  else
  let (rs, a, b) ← unseq loc leaves (leaves.map fun x => do return { v := ← evalRV dn x })
  let vals := rs.map (·.v)
  return (← plans.mapM (runPlan dn vals), a, b)
termination_by structural dn

/-- `evalOperands` for leaves with calls and nodes whose place among the
calls is a choice (`planEvent`), each of which is evaluated once the leaves
it combines are: the leaves in a chosen order (as `unseq`), and before each
call, every node then ready or not (two such nodes, or one and a leaf
without a call, commute).

A `ptrEvent` that is neither an `envEvent` nor makes a pointer of an
integer (`Plan.makesPtr`) gives the same value before a call as after it,
unless the call frees memory a pointer it combines points to, when after
it is undefined (`checkLivePtr`): it is evaluated before the first call it
is ready for, and once a later call has freed such memory, the choice is
made whether it came after that call instead (and is undefined), so that
the exploration has a choice only where a call does free it. The trivial
leaves such a node waits for (constants, reads no call can change: the
same values in any order) are evaluated early for it, so that `p != 0`'s
null pointer does not hold it back past a call. -/
def evalInterleaved (dn : Nat) (loc : SrcPos) (plans : Array Plan) (leaves : Array Expr) :
    M (Array Value × Nat × Nat) := do
  let dn + 1 := dn | outOfDepth
  let s ← get
  let n := leaves.size
  let (plans, evs) := plans.foldl (init := (#[], #[])) fun (ps, evs) p =>
    let (p, evs) := p.extractEvents s.ctx.fenvUsed n evs
    (ps.push p, evs)
  let deps := evs.map (·.leaves #[])
  -- The events placed by a choice before each call (an `envEvent`, or one
  -- that makes a pointer of an integer, which may regain the provenance of
  -- an allocation a call ends); the others are pointer uses (`ptrEvent`).
  let chosen := evs.map fun
    | pl@(.node e _) => envEvent s.ctx.fenvUsed e || pl.makesPtr
    | .leaf _ => false
  let priv := s.ctx.privateLocals[s.frame.fn]?.getD {}
  let flex := leaves.map (!trivialExpr priv ·)
  let order ← chooseOrder leaves flex
  let start := (← get).log.size
  let mut vals : Array Value := Array.replicate (n + evs.size) default
  let mut done : Array Bool := Array.replicate (n + evs.size) false
  -- The pointer uses evaluated before a call, still open to the choice.
  let mut early : Array Bool := Array.replicate evs.size false
  let mut ranges : Array (Nat × Nat) := Array.replicate n (0, 0)
  for i in order do
    if done[i]! then continue
    let call := mayCall s.ctx.pureFns leaves[i]!
    if call then
      for h : k in [0:evs.size] do
        if !done[n + k]! && !chosen[k]! then
          let pending := deps[k]!.filter (!done[·]!)
          if !pending.isEmpty && pending.all (fun j => j < n && !flex[j]!) then
            for j in pending do
              let a := (← get).log.size
              vals := vals.set! j (← evalRV dn leaves[j]!)
              done := done.set! j true
              ranges := ranges.set! j (a, (← get).log.size)
        if !done[n + k]! && deps[k]!.all (done[·]!) then
          if chosen[k]! then
            if (← choose 2) == 0 then
              vals := vals.set! (n + k) (← runPlan dn vals evs[k])
              done := done.set! (n + k) true
          else
            vals := vals.set! (n + k) (← runPlan dn vals evs[k])
            done := done.set! (n + k) true
            early := early.set! k true
    let a := (← get).log.size
    let v ← evalRV dn leaves[i]!
    let b := (← get).log.size
    vals := vals.set! i v
    done := done.set! i true
    ranges := ranges.set! i (a, b)
    if call then
      for h : k in [0:evs.size] do
        if early[k]! then
          let freed ← deps[k]!.anyM fun j => do
            match vals[j]! with
            | .ptr (.addr id ..) =>
              let a ← getAlloc id
              return !a.live && a.kind == .heap
            | _ => return false
          if freed then
            early := early.set! k false
            -- After this call instead: a use of the freed pointer.
            if (← choose 2) == 1 then
              let _ ← runPlan dn vals evs[k]
  for h : k in [0:evs.size] do
    if !done[n + k]! then
      vals := vals.set! (n + k) (← runPlan dn vals evs[k])
      done := done.set! (n + k) true
  for i in [0:ranges.size] do
    for j in [i + 1:ranges.size] do
      checkUnseq loc ranges[i]! ranges[j]!
  return (← plans.mapM (runPlan dn vals), start, (← get).log.size)
termination_by structural dn

/-- The value of a flattened operand, from the values of its leaves. -/
def runPlan (dn : Nat) (vals : Array Value) (pl : Plan) : M Value := do
  let dn + 1 := dn | outOfDepth
  match pl with
  | .leaf i => return vals[i]!
  | .node e kids =>
    tick
    let vs ← kids.mapM (runPlan dn vals)
    match e.node with
    -- The bound of a `sizeof` type name, once its size is computed: the
    -- store, then the size of the type (`combinerKids?`).
    | .vlaBoundExpr bd se r =>
      setBound bd (← forceInt vs[0]! none se.loc) se.loc
      evalRV dn r
    | _ => combine e vs
termination_by structural dn

/-- The value of an expression. -/
def evalRV (dn : Nat) (e : Expr) : M Value := do
  let dn + 1 := dn | outOfDepth
  tick
  let loc := e.loc
  let s ← get
  let p := s.ctx.prog
  match e.node with
  | .intConst v => if e.ty.ty matches .nullptr then return .ptr .null else return .int v
  | .sizeofType _ v _ | .alignofType _ v _ => return .int v
  | .labelAddr _ l => return .ptr (.addr (← labelAlloc (← get).frame.fn l) 0)
  | .vlaSizeof _ x => evalRV dn x
  | .floatConst b => return .float b false
  | .complexConst re im => return .complex re im false false
  | .complexPart imag x =>
    if x.cat == .lvalue then lvalueConv dn e
    else
      let (re, im, fr, fi) ← asComplexF (← evalRV dn x) loc
      return if imag then .float im fi else .float re fr
  | .var _ | .stringLit _ | .deref .. | .member .. | .bitField .. | .compoundLit .. =>
    lvalueConv dn e
  | .conv k x _ fe _ =>
    match k with
    | .lvalue => lvalueConv dn x
    | .arrayDecay | .functionDecay =>
      let lv ← objectOf dn x
      match lv.ptr, lv.ext with
      | .addr a o _, some b => return .ptr (.addr a o (some b))
      | p, _ => return .ptr p
    | .toVoid => let _ ← evalRV dn x; return .void
    | .nullToPointer => let _ ← evalRV dn x; return .ptr .null
    | .toTransparentUnion => toTransparent x.ty.ty e.ty.ty (← evalRV dn x) loc
    | _ =>
      let v ← evalRV dn x
      if runtimeFloatConv x e.ty.ty then convertE fe x.ty.ty e.ty.ty v loc
      else convert x.ty.ty e.ty.ty v loc
  | .unary op kind x => unaryOp op kind (← evalRV dn x) loc
  | .logNot x => return .int (if (← truthOfE x.ty.ty (← evalRV dn x) loc) then 0 else 1)
  | .arith op kind a b fe =>
    let (vs, _, _) ← evalOperands dn loc #[a, b]
    arithF fe op kind vs[0]! vs[1]! loc
  | .cmp op kind a b fe =>
    let (vs, _, _) ← evalOperands dn loc #[a, b]
    return .int (if (← compareF fe op kind vs[0]! vs[1]! loc) then 1 else 0)
  | .ptrAdd pe ie sz sub =>
    let (vs, _, _) ← evalOperands dn loc #[pe, ie]
    let q ← asPtr vs[0]! loc
    let i ← forceInt vs[1]! none loc
    return .ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)
  | .ptrDiff a b sz =>
    let (vs, _, _) ← evalOperands dn loc #[a, b]
    return .int (← ptrDiff (← asPtr vs[0]! loc) (← asPtr vs[1]! loc) sz loc)
  | .vmPtrAdd pe ie se sub =>
    let (vs, _, _) ← evalOperands dn loc #[pe, ie, se]
    let q ← asPtr vs[0]! loc
    let i ← forceInt vs[1]! none loc
    let sz ← forceInt vs[2]! none loc
    return .ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)
  | .vmPtrDiff a b se =>
    let (vs, _, _) ← evalOperands dn loc #[a, b, se]
    let sz ← forceInt vs[2]! none loc
    return .int (← ptrDiff (← asPtr vs[0]! loc) (← asPtr vs[1]! loc) sz.toNat loc)
  | .logAnd a b =>
    let st := (← get).log.size
    let x ← truthOfE a.ty.ty (← evalRV dn a) loc
    settle st
    if !x then return .int 0
    return .int (if (← truthOfE b.ty.ty (← evalRV dn b) loc) then 1 else 0)
  | .logOr a b =>
    let st := (← get).log.size
    let x ← truthOfE a.ty.ty (← evalRV dn a) loc
    settle st
    if x then return .int 1
    return .int (if (← truthOfE b.ty.ty (← evalRV dn b) loc) then 1 else 0)
  | .cond c a b =>
    let st := (← get).log.size
    let x ← truthOfE c.ty.ty (← evalRV dn c) loc
    settle st
    let arm := if x then a else b
    if armCarries arm then condConv dn arm else evalRV dn arm
  | .comma a b =>
    let st := (← get).log.size
    let _ ← evalRV dn a
    settle st
    evalRV dn b
  | .addrOf x =>
    match x.ty.ty, x.node with
    | .function _, _ => return .ptr (← evalLV dn x).ptr
    -- `&*e` is `e`, neither operator evaluated (C11 6.5.3.2p3): a pointer
    -- to a dead object is not used by it. (The tick of the `*` node.)
    | _, .deref y _ => tick; return .ptr (← asPtr (← evalRV dn y) loc)
    | _, _ => return .ptr (← objectOf dn x).ptr
  | .assign lhs rhs =>
    let (rs, a, b) ← unseq loc #[lhs, rhs] #[do return { lv := ← evalLV dn lhs }, do return { v := ← evalRV dn rhs }]
    let some lv := rs[0]!.lv | internal loc "assignment"
    store lv rs[1]!.v (a, b) loc
  | .compoundAssign op kind lhs rhs cty _ _ fe =>
    let (rs, a, b) ← unseq loc #[lhs, rhs] #[do
        let lv ← evalLV dn lhs
        return { lv := lv, v := ← readLV lv loc }, do return { v := ← evalRV dn rhs }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "compound assignment"
    let old ← convertF fe lhs.ty.ty cty.ty rs[0]!.v loc
    let r ← arithF fe op kind old rs[1]!.v loc
    -- A complex operation's result has the complex type, whether the
    -- computation type is it or its real type.
    let rty : CType := match kind with
      | .complexFloat => .complex .float
      | .complexDouble => .complex .double
      | _ => cty.ty
    store lv (← convertF fe rty lhs.ty.ty r loc) (a, b) loc
  | .ptrCompoundAssign lhs ie sz sub =>
    let (rs, a, b) ← unseq loc #[lhs, ie] #[do
        let lv ← evalLV dn lhs
        return { lv := lv, v := ← readLV lv loc }, do return { v := ← evalRV dn ie }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "compound assignment"
    let q ← asPtr rs[0]!.v loc
    let i ← forceInt rs[1]!.v none loc
    store lv (.ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)) (a, b) loc
  | .intPtrAddAssign lhs pe sz _ =>
    -- One read-modify-write of `lhs`, unsequenced with `pe` (as
    -- `compoundAssign`): the pointer plus the integer, converted back.
    let (rs, a, b) ← unseq loc #[lhs, pe] #[do
        let lv ← evalLV dn lhs
        return { lv := lv, v := ← readLV lv loc }, do return { v := ← evalRV dn pe }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "compound assignment"
    let i ← forceInt rs[0]!.v (intKindOf? p lhs.ty.ty) loc
    let q ← asPtr rs[1]!.v loc
    let sum : Value := .ptr (← ptrAddBytes q (i * sz) loc)
    store lv (← convert pe.ty.ty lhs.ty.ty sum loc) (a, b) loc
  | .incDec pre inc lhs kind cty fe =>
    let a := (← get).log.size
    let lv ← evalLV dn lhs
    let old ← readLV lv loc
    let b := (← get).log.size
    let x ← convertF fe lhs.ty.ty cty.ty old loc
    let ldFmt := (← tgt).floatFormat .longDouble
    let one : Value := match kind with
      | .float => .float (FloatBits.ofInt .binary32 1) false
      | .double => .float (FloatBits.ofInt .binary64 1) false
      | .longDouble => .float (FloatBits.ofInt ldFmt 1) false
      | _ => .int 1
    let r ← arithF fe (if inc then .add else .sub) kind x one loc
    let new ← store lv (← convertF fe cty.ty lhs.ty.ty r loc) (a, b) loc
    return if pre then new else old
  | .ptrIncDec pre inc lhs sz =>
    let a := (← get).log.size
    let lv ← evalLV dn lhs
    let old ← readLV lv loc
    let b := (← get).log.size
    let q ← asPtr old loc
    let new ← store lv (.ptr (← ptrAddBytes q (if inc then sz else -(sz : Int)) loc)) (a, b) loc
    return if pre then new else old
  | .vmPtrCompoundAssign lhs ie se sub =>
    -- One read-modify-write of `lhs`, scaled by the run-time element
    -- size: the operands (the object `lhs` designates, `idx` and the size)
    -- are evaluated unsequenced, then `lhs` is read and stored, so a call
    -- in `idx`, whose value the store needs, comes before the read too
    -- (6.5.16.2p3). The read is unsequenced with the operands' side
    -- effects, as the store is.
    let (rs, a, b) ← unseq loc #[lhs, ie, se] #[do return { lv := ← evalLV dn lhs },
        do return { v := ← evalRV dn ie }, do return { v := ← evalRV dn se }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "compound assignment"
    let r0 := (← get).log.size
    let old ← readLV lv loc
    checkUnseq loc (a, b) (r0, (← get).log.size)
    let q ← asPtr old loc
    let i ← forceInt rs[1]!.v none loc
    let sz ← forceInt rs[2]!.v none loc
    store lv (.ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc)) (a, b) loc
  | .vmPtrIncDec pre inc lhs se =>
    let (rs, a, b) ← unseq loc #[lhs, se] #[do
        let lv ← evalLV dn lhs
        return { lv := lv, v := ← readLV lv loc }, do return { v := ← evalRV dn se }]
        (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "increment"
    let old := rs[0]!.v
    let q ← asPtr old loc
    let sz ← forceInt rs[1]!.v none loc
    let new ← store lv (.ptr (← ptrAddBytes q (if inc then sz else -sz) loc)) (a, b) loc
    return if pre then new else old
  | .vlaBoundExpr bd se rest =>
    -- The bound of a type name (C11 6.7.6.2p5), sequenced before `rest`
    -- as the left operand of a comma is.
    let st := (← get).log.size
    setBound bd (← forceInt (← evalRV dn se) none se.loc) se.loc
    settle st
    evalRV dn rest
  -- A generated call (#228) has the meaning of any other.
  | .call fn args fnType _ =>
    if let some (x, converted) := freeArg? s.ctx fn args then
      -- `free(p)`: the designator is a constant; `p` is read letting a
      -- pointer to freed memory through, for `free` to report
      -- `double-free` (`freeArg?`). Any other dead pointer is reported.
      -- The steps are those of the general path: the read's node, and the
      -- conversion's.
      let st := (← get).log.size
      let fp ← asPtr (← evalRV dn fn) loc
      tick
      if converted then tick
      let lv ← evalLV dn x
      let v ← readLV lv x.loc (freedOk := true)
      let a := args[0]!
      let v ← if (← isDeadPtr v) then pure v else convert x.ty.ty.nonAtomic a.ty.ty v a.loc
      settle st
      return ← callPtr dn fp fnType #[(a.ty, v)] loc
    -- `__builtin_va_arg_pack()` as the last argument: the variadic
    -- arguments of the enclosing function's call are passed in its place.
    let (args, pack) := match args.back? with
      | some (.mk (.builtin .vaArgPack _ _ _) _ _ _) => (args.pop, true)
      | _ => (args, false)
    let (vs, st, _) ← evalOperands dn loc (#[fn] ++ args)
    -- Passing a missing value uses it (C11 6.9.1p12), even as a variadic
    -- argument the callee never reads.
    -- So does passing a pointer to a dead object (C17 6.2.4p2).
    for h : i in [0:args.size] do
      if vs[i + 1]? == some .missing then
        ub "no-return-value" args[i].loc "use of the value of a function that returned without one"
      checkLiveValue (vs[i + 1]?.getD .void) args[i].loc "passing"
    -- A sequence point before the call (C11 6.5.2.2p10).
    settle st
    let fp ← asPtr vs[0]! loc
    let argVals := (args.map (·.ty)).zip (vs.extract 1 vs.size)
    let fr := (← get).frame
    let argVals := if pack then argVals ++ fr.varargs else argVals
    -- The forwarded arguments are passed again: each is used.
    if pack then
      for (_, v) in fr.varargs do checkLiveValue v loc "passing"
    callPtr dn fp fnType argVals loc
  | .builtin b args n fe => builtin dn b args n fe loc
  | .vaArg ap =>
    let q ← asPtr (← evalRV dn ap) loc
    let h ← vaHandle q true loc
    let st := (← get).vaLists[h]!
    let some (aty, v) := st.args[st.pos]?
      | ub "va-arg" loc "va_arg with no more variadic arguments"
    let t := (← get).ctx.target
    if !vaArgCompat p t aty e.ty v then ub "va-arg" loc "va_arg with a type incompatible with the argument's"
    modify fun s => { s with vaLists := s.vaLists.modify h fun st => { st with pos := st.pos + 1 } }
    -- A value transfer, not a conversion: the argument's type is
    -- compatible with the one asked for (`vaArgCompat`), so a free result
    -- `convert` records is not one.
    let saved := (← get).freeFloat
    let r ← convert aty.ty e.ty.ty v loc
    modify fun s => { s with freeFloat := saved }
    return r
  | .stmtExpr locals body value =>
    let savedTemps := (← get).temps
    modify fun s => { s with temps := #[] }
    let v ← isolated do
      let ids ← enterLocals locals loc
      let mut r := Flow.normal
      for st in body do
        r ← exec dn st
        match r with
        | .normal => pure ()
        | _ => break
      match r with
      | .normal => pure ()
      | _ => unsupported "stmt-expr-jump" loc "a jump out of a statement expression"
      let v ← match value with
        | some x => evalRV dn x
        | none => pure .void
      for id in ids do killAlloc id
      return v
    modify fun s => { s with temps := savedTemps ++ s.temps }
    return v
  -- Atomic operations: one thread runs, so each is an indivisible access
  -- and the memory orders do not matter (see `docs/INTERP.md`).
  -- The `buffer` forms copy bytes: the object's into the result buffer
  -- (the assignment this node is the right operand of), the value
  -- operand's buffer (the operand of its lvalue conversion) into the
  -- object.
  | .atomicLoad obj _ buf =>
    let lv ← evalLV dn obj
    if buf then readBytesLV lv loc else readLV lv loc
  | .atomicStore obj v _ buf =>
    let (rs, a, b) ← unseq loc #[obj, v] #[do return { lv := ← evalLV dn obj }, do
        match buf, v.node with
        | true, .conv .lvalue l _ _ _ => return { v := ← readBytesLV (← evalLV dn l) loc }
        | _, _ => return { v := ← evalRV dn v }]
    let some lv := rs[0]!.lv | internal loc "atomic store"
    let r ← store lv rs[1]!.v (a, b) loc
    return if e.ty.ty == .void then .void else r
  | .atomicExchange obj v _ buf =>
    let (rs, a, b) ← unseq loc #[obj, v] #[do
        let lv ← evalLV dn obj
        return { lv := lv, v := ← if buf then readBytesLV lv loc else readLV lv loc }, do
        match buf, v.node with
        | true, .conv .lvalue l _ _ _ => return { v := ← readBytesLV (← evalLV dn l) loc }
        | _, _ => return { v := ← evalRV dn v }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "atomic exchange"
    let _ ← store lv rs[1]!.v (a, b) loc
    return rs[0]!.v
  | .atomicRMW op obj v fetchOld _ =>
    let (rs, a, b) ← unseq loc #[obj, v] #[do
        let lv ← evalLV dn obj
        return { lv := lv, v := ← readLV lv loc }, do return { v := ← evalRV dn v }] (readsFirst := true)
    let some lv := rs[0]!.lv | internal loc "atomic read-modify-write"
    let vt := e.ty.ty
    let old := rs[0]!.v
    let new ← match op with
      | .arith aop kind cty _ _ fe =>
        -- With the flag, as a compound assignment with it.
        let r ← arithF fe aop kind (← convertF fe vt cty.ty old loc) rs[1]!.v loc
        -- A complex operation's result has the complex type, as in
        -- compound assignment.
        let rty : CType := match kind with
          | .complexFloat => .complex .float
          | .complexDouble => .complex .double
          | _ => cty.ty
        convertF fe rty vt r loc
      | .nand kind cty _ _ =>
        let r ← arith .bitAnd kind (← convert vt cty.ty old loc) rs[1]!.v loc
        convert cty.ty vt (← unaryOp .bitNot kind r loc) loc
      | .ptrAdd sz sub false =>
        -- Pointer arithmetic (`p += n` on an atomic pointer).
        let q ← asPtr old loc
        let i ← forceInt rs[1]!.v none loc
        pure (.ptr (← ptrAddBytes q ((if sub then -i else i) * sz) loc))
      | .ptrAdd sz sub true =>
        -- On the address, as GCC's fetch builtins compute it (`docs/AST.md`,
        -- *Atomic operations*): never undefined, and the result regains
        -- provenance as an integer converted to a pointer does.
        let q ← asPtr old loc
        let i ← forceInt rs[1]!.v none loc
        let w := 8 * (← tgt).pointer.size
        checkLivePtr q loc "arithmetic on"
        let addr := toBits w ((← ptrAddress q : Int) + (if sub then -i else i) * sz)
        pure (.ptr (← intToPtr addr))
      | .intPtrAdd sz _ =>
        let i ← forceInt old (intKindOf? p vt) loc
        let q ← asPtr rs[1]!.v loc
        convert v.ty.ty vt (.ptr (← ptrAddBytes q (i * sz) loc)) loc
    let stored ← store lv new (a, b) loc
    return if fetchOld then old else stored
  | .atomicCompareExchange obj ex d _ _ _ buf wb =>
    -- A weak compare-exchange is run as a strong one: it never fails
    -- spuriously (one of the behaviours it allows).
    let (rs, a, b) ← unseq loc #[obj, ex, d] #[do return { lv := ← evalLV dn obj },
        do return { lv := ← evalLV dn ex }, do
        match buf, d.node with
        | true, .conv .lvalue l _ _ _ => return { v := ← readBytesLV (← evalLV dn l) loc }
        | _, _ => return { v := ← evalRV dn d }]
    let (some lv, some elv) := (rs[0]!.lv, rs[1]!.lv) | internal loc "atomic compare-exchange"
    -- The desired value is used whether or not it is stored (C11 6.9.1p12).
    if rs[2]!.v == .missing then
      ub "no-return-value" d.loc "use of the value of a function that returned without one"
    -- So is a pointer to a dead object (the buffer forms copy bytes).
    if !buf then checkLiveValue rs[2]!.v d.loc "store of"
    let rd (lv : LVal) : M Value := if buf then readBytesLV lv loc else readLV lv loc
    let cur ← rd lv
    let expected ← rd elv
    let vt := lv.ty.ty.nonAtomic
    -- The comparison is of the representations, as by `memcmp`: of the
    -- machine bytes, whatever their provenance (a pointer's fragment
    -- equals the plain byte of its address); an indeterminate byte equals
    -- only itself.
    let same (x y : MByte) : M Bool := do
      if x == y then return true
      match ← byteValue x loc, ← byteValue y loc with
      | some u, some v => return u == v
      | _, _ => return false
    let ce ← encode vt cur loc
    let ee ← encode vt expected loc
    let mut eq := ce.size == ee.size
    for h : k in [0:ce.size] do
      if eq && !(← same ce[k] (ee[k]?.getD .undef)) then eq := false
    if eq then
      let _ ← store lv rs[2]!.v (a, b) loc
      -- `writeBack` (`__sync_val_compare_and_swap`): `expected` receives
      -- the old value on success too, with its own provenance, which may
      -- differ from that of the equal value compared (#163).
      if wb then let _ ← writeLV elv cur loc
      return .int 1
    let _ ← writeLV elv cur loc
    return .int 0
  | .atomicFence _ | .atomicSignalFence _ => return .void
termination_by structural dn

/-- Lvalue conversion (C11 6.3.2.1p2). Reading an indeterminate character
is allowed (it copies the byte), except from an automatic object that could
have been declared `register` (its address is never taken) and that has
never been stored into: that is undefined. -/
def lvalueConv (dn : Nat) (x : Expr) : M Value := do
  let dn + 1 := dn | outOfDepth
  let lv ← evalLV dn x
  let v ← readLV lv x.loc
  if let .raw b := v then
    if (← byteValue b x.loc).isNone then
      if let some n := localBase? x then
        let s ← get
        if ((s.ctx.privateLocals[s.frame.fn]?).map (·.contains n)).getD false then
          if let .addr id .. := lv.ptr then
            if !(← getAlloc id).written then
              ub "indeterminate-read" x.loc
                s!"read of the uninitialised automatic object '{(← getAlloc id).name}', whose address is never taken (C11 6.3.2.1p2)"
  return v
termination_by structural dn

def builtin (dn : Nat) (b : Builtin) (args : Array Expr) (n : String) (fe : Bool) (loc : SrcPos) :
    M Value := do
  let dn + 1 := dn | outOfDepth
  -- The operand of `objectSize` is not evaluated, and the answer is always
  -- the "unknown" one (docs/INTERP.md, *Builtins*).
  if let .objectSize t _ := b then
    let tg := (← get).ctx.target
    return .int (if t < 2 then ((2 ^ tg.intWidth tg.sizeT - 1 : Nat) : Int) else 0)
  -- The third operand of `overflowP` is evaluated for its side effects
  -- only, as GCC does: not at all when it has none (`Expr.effectFree`),
  -- and without the final read of its value (`overflowWitnessEffects`).
  let args := match b with
    | .overflowP .. =>
      if args.size = 3 then
        if args[2]!.effectFree then #[args[0]!, args[1]!] else args.set! 2 (overflowWitnessEffects args[2]!)
      else args
    | _ => args
  let (vs, st, _) ← evalOperands dn loc args
  let intArg (i : Nat) : M Int := forceInt vs[i]! none loc
  match b with
  -- What an embedder's builtin does is the embedder's.
  | .embedder => unsupported "embedder-builtin" loc s!"the embedder's builtin '{n}'"
  | .complex =>
    let (re, fr) ← asFloatF vs[0]! loc
    let (im, fi) ← asFloatF vs[1]! loc
    return .complex re im fr fi
  | .vaStart =>
    let ap ← asPtr vs[0]! loc
    let s ← get
    let h := s.vaLists.size
    modify fun s => { s with vaLists := s.vaLists.push { args := s.frame.varargs, depth := s.depth } }
    vaSetHandle ap h loc
    return .void
  | .vaEnd =>
    let h ← vaHandle (← asPtr vs[0]! loc) false loc
    modify fun s => { s with vaLists := s.vaLists.modify h fun st => { st with live := false } }
    return .void
  | .vaCopy =>
    let src ← vaHandle (← asPtr vs[1]! loc) false loc
    let s ← get
    let h := s.vaLists.size
    let st := s.vaLists[src]!
    modify fun s => { s with vaLists := s.vaLists.push { st with depth := st.depth } }
    vaSetHandle (← asPtr vs[0]! loc) h loc
    return .void
  | .unreachable => ub "unreachable" loc "__builtin_unreachable() reached"
  | .trap => throw (.abort "__builtin_trap() reached")
  | .bswap w | .clz w | .ctz w | .popcount w =>
    match b.bitValue (toBits w (← intArg 0)) with
    | some r => return .int r
    | none => ub "builtin-zero" loc s!"__builtin_{if b matches .clz _ then "clz" else "ctz"} of zero"
  | .fabs =>
    -- Its operand's sign is replaced, so not lost (`asFloatF`).
    let (x, _) ← asFloatF vs[0]! loc
    noteFloat loc true [x] [x.fabs]
    -- Exact, and its sign is fixed (`Value.float`).
    return .float x.fabs false
  | .sqrt =>
    let x ← asFloat vs[0]! loc
    let a64 := (← tgt).isAArch64
    if fe then
      match Float.Fenv.sqrt a64 (← get).fenv.mode x with
      | some (r, ex) =>
        raiseExc true ex
        noteFloat loc false [x] [r]
        return freeF r
      | none => fenvUnsupported loc "sqrt of an unknown floating format"
    offScope loc
    let r := x.sqrt a64
    noteFloat loc false [x] [r]
    if (← get).ctx.fenvUsed then
      raiseExc false ((Float.Fenv.sqrt a64 .nearestEven x).elim Float.Fenv.all (·.2))
    return freeF r
  | .elementwise op => elementwise op n fe vs[0]! vs[1]! loc
  | .copysign =>
    let (x, _) ← asFloatF vs[0]! loc
    let (y, yf) ← asFloatF vs[1]! loc
    let r := x.copysign y
    noteFloat loc true [x, y] [r]
    -- Exact: the result's sign is `y`'s, free if `y`'s is (`Value.float`),
    -- a NaN's or a number's.
    return .float r yf
  | .toIntegral op => toIntegral op fe vs[0]! loc
  | .memcpy =>
    -- Its pointer arguments are passed as to the library's (with a count
    -- of zero too); the bytes are only copied.
    for h : i in [0:vs.size] do checkLiveValue vs[i] loc "passing"
    isolated (callLibc "memcpy" ((args.map (·.ty)).zip vs) loc)
  | .overflow op =>
    let x ← intArg 0
    let y ← intArg 1
    let r := match op with | .add => x + y | .sub => x - y | .mul => x * y
    let q ← asPtr vs[2]! loc
    let .pointer pt := args[2]!.ty.ty | internal loc "overflow builtin"
    let t := (← get).ctx.target
    let some k := intKindOf? (← prog) pt.ty | internal loc "overflow builtin"
    let wrapped := wrapKind t k r
    let _ ← writeLV { ptr := q, ty := pt.unqual, align := ← typeAlign pt.ty } (.int wrapped) loc
    return .int (if wrapped == r then 0 else 1)
  | .overflowP op sg w =>
    -- The third operand gives only its type's range (`sg`, `w`).
    return .int (Builtin.overflowPValue op sg w (← intArg 0) (← intArg 1))
  | .vaArgPackLen => return .int (← get).frame.varargs.size
  | .alloca a _ =>
    -- A fresh object of `size` bytes with indeterminate contents and no
    -- declared type, which the function's return ends (the size bound
    -- `m` is a hint, not checked: GCC does not check it either). Zero
    -- bytes give a distinct non-null pointer, as GCC's is non-null.
    -- A call: a sequence point after its operand (C11 6.5.2.2p10).
    settle st
    let size := (← intArg 0).toNat
    if size > vlaLimit then
      unsupported "alloca-large" loc
        s!"{n} of {size} bytes is larger than the interpreter allows"
    let align := max (← tgt).biggestAlignment ((a.getD 8) / 8)
    let id ← newAlloc s!"{n} storage" .auto size align (Array.replicate size .undef) none
    modify fun s => { s with frame := { s.frame with allocas := s.frame.allocas.push id } }
    return .ptr (.addr id 0)
  | .vaArgPack => internal loc "__builtin_va_arg_pack() that is not the last argument of a call"
  | .objectSize .. => internal loc "object size builtin"
termination_by structural dn

/-- Call through a function pointer. -/
def callPtr (dn : Nat) (fp : Ptr) (fnType : FunType) (args : Array (QualType × Value)) (loc : SrcPos) :
    M Value := do
  let dn + 1 := dn | outOfDepth
  checkLivePtr fp loc "call through"
  match fp with
  | .null => ub "null-dereference" loc "call through a null function pointer"
  | .addr id 0 .. =>
    let a ← getAlloc id
    match a.kind with
    | .function idx => callFunction dn idx fnType args loc
    | _ => ub "invalid-pointer" loc s!"call through a pointer to the object '{a.name}'"
  | _ => ub "invalid-pointer" loc "call through a pointer that does not point to a function"
termination_by structural dn

def callFunction (dn : Nat) (idx : Nat) (fnType : FunType) (args : Array (QualType × Value)) (loc : SrcPos) :
    M Value := do
  let dn + 1 := dn | outOfDepth
  let s ← get
  let p := s.ctx.prog
  let t := s.ctx.target
  let some fd := p.functions[idx]? | internal loc "unknown function"
  -- The function's own type must be compatible with the type it is called
  -- through (C11 6.5.2.2p9); without a prototype, the promoted arguments
  -- must match the parameters (6.5.2.2p6).
  -- A definition without a prototype (an identifier list, or `()`): its
  -- parameters' promoted types.
  let noProtoDef : Option (List QualType) := match fd.body with
    | some b => if b.knr || !fd.type.prototyped then some (b.params.toList.map (·.incoming)) else none
    | none => none
  let bad (why : String) : M Unit :=
    ub "incompatible-call" loc s!"call to '{fd.name}' {why}"
  if !compatQ p fnType.ret.unqual fd.type.ret.unqual then
    bad "through a function type with an incompatible return type"
  match fnType.prototyped, noProtoDef with
  | true, some ps =>
    -- 6.7.6.3p15: the same number of parameters, each compatible with the
    -- definition's promoted parameter type.
    if fnType.variadic || fnType.params.length != ps.length ||
        !(fnType.params.zip ps).all (fun (a, b) => compatQ p a.unqual b.unqual) then
      bad "through a function type incompatible with its definition"
  | true, none =>
    if !compatFn p fnType fd.type then bad "through an incompatible function type"
  | false, some ps =>
    -- 6.5.2.2p6, for a definition without a prototype: the number of
    -- arguments, and the promoted types with their two exceptions.
    if args.size != ps.length then
      bad s!"with {args.size} arguments, but it has {ps.length} parameters"
    -- (A value, of the non-atomic type of an atomic parameter, as the
    -- caller passes it.)
    for ((aty, v), pty) in args.toList.zip ps do
      if !argCompat p t aty pty.valueType v then
        bad "with an argument whose promoted type does not match its parameter"
  | false, none =>
    -- 6.5.2.2p6, for a function with a prototype called without one: no
    -- ellipsis, and each promoted argument type compatible with its
    -- parameter's, without exceptions.
    if fd.type.prototyped then
      if fd.type.variadic then bad "without a prototype, but the function is variadic"
      if args.size != fd.type.params.length then
        bad s!"with {args.size} arguments, but it has {fd.type.params.length} parameters"
      for ((aty, _), pty) in args.toList.zip fd.type.params do
        if !compatQ p aty.unqual pty.valueType then
          bad "without a prototype, with an argument whose promoted type is not compatible with its parameter"
  match fd.body with
  | none => isolated (callExternal dn fd.symbol args loc)
  | some body =>
    if s.depth ≥ s.cfg.maxDepth then
      throw (.outOfFuel s!"call depth limit of {s.cfg.maxDepth} reached")
    isolated do
      let savedFrame := (← get).frame
      let savedTemps := (← get).temps
      let nfixed := body.params.size
      let varargs := if fd.type.variadic then args.extract nfixed args.size else #[]
      modify fun s => { s with frame := { fn := idx, varargs }, depth := s.depth + 1, temps := #[] }
      for h : i in [0:body.params.size] do
        let prm := body.params[i]
        let v := (args[i]?.map (·.2)).getD .missing
        -- (A K&R parameter's conversion: with its `fenvAccess` flag.)
        -- (An atomic parameter's: between the values' types.)
        let v ← if body.knr then
            convertF prm.fenvAccess prm.incoming.ty.nonAtomic prm.var.type.ty.nonAtomic v loc
          else pure v
        let ids ← enterLocals' prm.var loc
        let lv : LVal := { ptr := .addr ids 0, ty := prm.var.type, align := ← typeAlign prm.var.type.ty }
        let _ ← writeLV lv v prm.var.loc (init := true)
        if isConstType prm.var.type.ty prm.var.type.quals then markReadOnly lv.ptr
        -- A `[static n]` parameter: the call's precondition, on entry,
        -- once the entry has set the bounds of its length and element.
        if let some { len, static := true } := prm.outerBound then
          match prm.var.type.ty with
          | .pointer e | .atomic (.pointer e) _ _ =>
            let waits := (match len with | .variable b => [b] | _ => []) ++ lenBounds e.ty
            match len, waits with
            | .fixed n, [] => checkStaticMin prm.var.source n e.ty v loc
            | _, _ => modify fun s => { s with frame := { s.frame with
                staticChecks := s.frame.staticChecks.push
                  { name := prm.var.source, len, elem := e.ty, arg := v, loc, waits } } }
          | _ => pure ()
      let r ← exec dn body.body
      let ret ← match r with
        | .ret v => pure v
        | .normal => pure (if fd.type.ret.ty == .void then .void else .missing)
        | .goto l => internal loc s!"label '{l}' not found"
        | _ => internal loc "break or continue outside a loop"
      let fr := (← get).frame
      for (_, id) in fr.locals.toList do killAlloc id
      -- The storage of `__builtin_alloca` lives until the function returns.
      for id in fr.allocas do killAlloc id
      for id in (← get).temps do killAlloc id
      let d := (← get).depth
      modify fun s => { s with
        vaLists := s.vaLists.map fun st => if st.depth == d then { st with live := false } else st,
        frame := savedFrame, depth := s.depth - 1, temps := savedTemps }
      return ret
termination_by structural dn

/-- A call of a function this translation unit does not define: `qsort`
and `bsearch` (C11 7.22.5), which call back into the program, or the rest
of the libc model. -/
def callExternal (dn : Nat) (name : String) (args : Array (QualType × Value)) (loc : SrcPos) :
    M Value := do
  let dn + 1 := dn | outOfDepth
  if name != "qsort" && name != "bsearch" then return ← callLibcChecked name args loc
  let k := if name == "qsort" then 0 else 1
  if args.size != k + 4 then ub "incompatible-call" loc s!"{name} called with {args.size} arguments"
  let base ← asPtr args[k]!.2 loc
  let n := toBits 64 (← forceInt args[k + 1]!.2 none loc)
  let size := toBits 64 (← forceInt args[k + 2]!.2 none loc)
  let (cmpTy, cmpV) := args[k + 3]!
  let cmp ← asPtr cmpV loc
  let .pointer ft := cmpTy.ty | internal loc s!"{name}: the comparison function is not a pointer"
  let .function fnType := ft.ty | internal loc s!"{name}: the comparison function is not a pointer to a function"
  let pty : QualType := fnType.params.headD (.ofType (.pointer (.ofType .void)))
  let elt (i : Nat) : Ptr := ptrOffset base (i * size)
  let compare (a b : Ptr) : M Int := do
    let r ← callPtr dn cmp fnType #[(pty, .ptr a), (pty, .ptr b)] loc
    match r with
    | .int x => return x
    | .missing => ub "no-return-value" loc s!"{name}: the comparison function returned without a value"
    | _ => internal loc s!"{name}: the comparison function returned a non-integer"
  if name == "bsearch" then
    let key ← asPtr args[0]!.2 loc
    let mut lo := 0
    let mut hi := n
    while lo < hi do
      let mid := (lo + hi) / 2
      let r ← compare key (elt mid)
      if r < 0 then hi := mid
      else if r > 0 then lo := mid + 1
      else return .ptr (elt mid)
    return .ptr .null
  -- qsort: a binary insertion sort. Elements that compare equal keep
  -- their order (C11 leaves it unspecified; glibc's merge sort does the
  -- same). The comparison function is given pointers into the array.
  if n ≤ 1 || size == 0 then return .void
  for i in [1:n] do
    let x := elt i
    let mut lo := 0
    let mut hi := i
    while lo < hi do
      let mid := (lo + hi) / 2
      if (← compare (elt mid) x) > 0 then hi := mid else lo := mid + 1
    if lo < i then
      let (xid, xo) ← checkAccess x size 1 false loc
      let saved ← readBytes xid xo size
      let tags ← readTags xid xo size
      copyBytes (elt (lo + 1)) (elt lo) ((i - lo) * size) loc
      let (did, doff) ← checkAccess (elt lo) size 1 true loc
      writeBytes did doff saved
      if !(← getAlloc did).declared then copyTags did doff tags
  return .void
termination_by structural dn

/-- Run the initialisation steps of an automatic object or compound literal
(C11 6.7.9), in order: initialiser-list order (6.7.9p19). A step evaluates
its value and then stores it, so each value is evaluated at its own step,
after the stores before it (docs/AST.md, *Initialisers*). The value
expressions are indeterminately sequenced (6.7.9p23), and this is the one
order the interpreter takes; a GNU range temporary is assigned by the
first step of its range and read by the others, after it. -/
def runInit (dn : Nat) (lv : LVal) (steps : Array InitStep) (loc : SrcPos) : M Unit := do
  let dn + 1 := dn | outOfDepth
  for h : i in [0:steps.size] do
    match steps[i] with
    | .store path value =>
      let v ← evalRV dn value
      -- A pointer value is checked to be alive when it is computed, before
      -- its store (C17 6.2.4p2).
      checkLiveValue v value.loc "store of"
      -- The store designates the declared subobject (`Red.litStore`: not
      -- a representation access).
      let sub := { (← subobject lv path loc) with repr := false, part := false }
      let _ ← writeLV sub v value.loc (init := true) (checkLive := false)
    | .zero path =>
      let sub ← subobject lv path loc
      match sub.bf with
      | some bf => let _ ← writeBitField sub bf (.int 0) true loc
      | none =>
        let n ← typeSize sub.ty.ty
        if n > 0 then
          -- Every byte and bit written as a representation (`byteWrites`,
          -- with bits: stricter than the compiler, so that a bit-field it
          -- zeroes is seen, docs/INTERP.md, *Stricter than the compiler*),
          -- or each whole complex object of a complex subobject or an
          -- array of them (`zeroWrites`), as one entry.
          let form ← match cplxElem sub.ty.ty with
            | some ct => do
              let es ← typeSize ct
              pure (if es > 0 then .wholeArray (8 * es) else .bytes true)
            | none => pure (.bytes true)
          let (id, o) ← checkAccess sub.ptr n 1 true loc form
          writeBytes id o (Array.replicate n (.lit 0))
    | .string path units count =>
      let sub ← subobject lv path loc
      let .array et len := sub.ty.ty | internal loc "string initialiser of a non-array"
      let es ← typeSize et.ty
      let total := match len with | .fixed n => n | _ => units.size
      let mut bs : Array MByte := #[]
      for k in [0:total] do
        let u := if k < count then units[k]?.getD 0 else 0
        bs := bs ++ leBytes u es
      if bs.size > 0 then
        let (id, o) ← checkAccess sub.ptr bs.size 1 true loc (.bytes true)
        writeBytes id o bs
termination_by structural dn

/-- A full expression (C11 6.8p4): a fresh access log; temporaries end
with it. `use` is the statement's use of the value (a `return`'s), made
while they are alive: a pointer into one (`f().a`) is not dead yet. -/
def fullExpr (dn : Nat) (e : Expr) (use : Value → M Unit := fun _ => pure ()) : M Value := do
  let dn + 1 := dn | outOfDepth
  modify fun s => { s with log := #[] }
  let v ← evalRV dn e
  use v
  let ts := (← get).temps
  for id in ts do killAlloc id
  modify fun s => { s with temps := #[], log := #[] }
  return v
termination_by structural dn

/-- A controlling expression's truth value, taken before the temporaries
of the full expression end (`fullExpr`). -/
def condition (dn : Nat) (e : Expr) : M Bool := do
  let dn + 1 := dn | outOfDepth
  modify fun s => { s with log := #[] }
  let b ← truthOfE e.ty.ty (← evalRV dn e) e.loc
  let ts := (← get).temps
  for id in ts do killAlloc id
  modify fun s => { s with temps := #[], log := #[] }
  return b
termination_by structural dn

def execSeq (dn : Nat) (body : Array Stmt) (start : Nat) : M Flow := do
  let dn + 1 := dn | outOfDepth
  for h : i in [start:body.size] do
    let f ← exec dn body[i]
    match f with
    | .normal => pure ()
    | _ => return f
  return .normal
termination_by structural dn

def seekSeq (dn : Nat) (body : Array Stmt) (t : Seek) : M Flow := do
  let dn + 1 := dn | outOfDepth
  match body.findIdx? (contains t) with
  | none => return .normal
  | some j =>
    let f ← seekExec dn body[j]! t
    match f with
    | .normal => execSeq dn body (j + 1)
    | _ => return f
termination_by structural dn

/-- A block: its objects live from entry to every exit (C11 6.2.4p6); a
`goto` to a label inside it is resolved here. -/
def runBlock (dn : Nat) (locals : Array String) (body : Array Stmt) (start : Option Seek) : M Flow := do
  let dn + 1 := dn | outOfDepth
  let ids ← enterLocals locals default
  let mut r ← match start with
    | none => execSeq dn body 0
    | some t => seekSeq dn body t
  repeat
    match r with
    | .goto l =>
      if body.any (contains (.label l)) then r ← seekSeq dn body (.label l) else break
    | _ => break
  for id in ids do killAlloc id
  return r
termination_by structural dn

/-- A `while` or `for` loop, entered at the top or, with `start`, at a jump
target inside its body (the condition is then not evaluated first). -/
def loop (dn : Nat) (cond : Option Expr) (step : Option Expr) (body : Stmt) (start : Option Seek) :
    M Flow := do
  let dn + 1 := dn | outOfDepth
  let mut pending := start
  repeat
    tick
    let mut f := Flow.normal
    match pending with
    | some t =>
      pending := none
      f ← seekExec dn body t
    | none =>
      if let some c := cond then
        if !(← condition dn c) then break
      f ← exec dn body
    match f with
    | .brk => break
    | .normal | .cont => pure ()
    | other => return other
    if let some st := step then let _ ← fullExpr dn st
  return .normal
termination_by structural dn

def exec (dn : Nat) (st : Stmt) : M Flow := do
  let dn + 1 := dn | outOfDepth
  tick
  match st with
  | .expr e => let _ ← fullExpr dn e; return .normal
  | .init name steps =>
    if steps.isEmpty then
      -- A declaration without an initialiser: reaching it makes the
      -- object's value indeterminate (C11 6.7.9p10), and the object
      -- uninitialised for 6.3.2.1p2, as on entry to its block.
      let lv ← localLV name default
      if let .addr id .. := lv.ptr then
        modify fun s => { s with mem := s.mem.modify id fun a =>
          { a with bytes := Array.replicate a.bytes.size .undef, written := false } }
      if isConstType lv.ty.ty lv.ty.quals then markReadOnly lv.ptr
      return .normal
    modify fun s => { s with log := #[] }
    let lv ← localLV name default
    runInit dn lv steps (match steps[0]? with
      | some (InitStep.store _ e) => e.loc
      | _ => default)
    if isConstType lv.ty.ty lv.ty.quals then markReadOnly lv.ptr
    let ts := (← get).temps
    for id in ts do killAlloc id
    modify fun s => { s with temps := #[], log := #[] }
    return .normal
  | .block locals body => runBlock dn locals body none
  | .ite c t e => if (← condition dn c) then exec dn t else exec dn e
  | .while c b => loop dn (some c) none b none
  | .doWhile b c => doLoop dn b c none
  | .for c step b _ => loop dn c step b none
  | .switch e b =>
    let v ← forceInt (← fullExpr dn e) none e.loc
    if contains (.caseV v) b then switchBody dn b (.caseV v)
    else if contains .dflt b then switchBody dn b .dflt
    else return .normal
  | .case _ _ s | .default s | .label _ s => exec dn s
  | .goto l => return .goto l
  | .computedGoto e => return .goto (← computedGotoLabel (← fullExpr dn e) e.loc)
  | .break => return .brk
  | .continue => return .cont
  | .ret none => return .ret .void
  | .ret (some e) =>
    -- Returning a pointer to a dead object uses it (C17 6.2.4p2); a
    -- pointer to this function's own objects is still alive here.
    let v ← fullExpr dn e (checkLiveValue · e.loc "return of")
    -- Returning the value of a call that reached its callee's `}` uses
    -- it (C11 6.9.1p12, 6.8.6.4p3), whatever this function's caller then
    -- does with the result.
    if v == .missing then
      ub "no-return-value" e.loc "use of the value of a function that returned without one"
    return .ret v
  | .null | .pragma _ => return .normal
  | .vlaBound b e =>
    -- C11 6.7.6.2p5: the size must be greater than zero.
    setBound b (← forceInt (← fullExpr dn e) none e.loc) e.loc
    return .normal
  | .vlaAlloc name size align =>
    let t ← tgt
    let sz ← forceInt (← fullExpr dn size) none size.loc
    let info := (← get).ctx.localInfo[(← get).frame.fn]?.getD {}
    let some v := info[name]? | internal size.loc s!"unknown local object '{name}'"
    -- The size computation is in `size_t`: compare with the exact size.
    let exact ← typeSize v.type.ty
    if exact > t.intMax t.ptrdiffT || sz != exact then
      ub "vla-size" size.loc s!"variable length array '{v.source}' of {exact} bytes is too large"
    if exact > vlaLimit then
      unsupported "vla-large" size.loc
        s!"variable length array '{v.source}' of {exact} bytes is larger than the interpreter allows"
    -- A previous instance (reached again without leaving its scope cannot
    -- happen: every jump out of it frees it).
    if let some old := (← get).frame.locals[name]? then
      if (← getAlloc old).live then killAlloc old
    let id ← newAlloc (if v.source.isEmpty then name else v.source) .auto exact (max align v.align)
      (Array.replicate exact .undef) (some v.type.ty)
    -- Effective types: those of the innermost element type, repeated.
    let s ← get
    let el := innermostElem v.type.ty
    let es := sizeOf s.ctx.prog s.ctx.target el
    if es > 0 then
      let mut tags := ByteArray.mk (Array.replicate exact Tag.none)
      match el with
      | .int _ | .enum _ | .float _ | .pointer _ =>
        let tg := scalarTag s.ctx.prog s.ctx.ptrTags el
        tags := ByteArray.mk (Array.replicate exact tg)
      | _ =>
        for i in [0:exact / es] do
          tags := declTags s.ctx.prog s.ctx.target s.ctx.ptrTags el (i * es) tags
      modify fun s => { s with mem := s.mem.modify id fun a => { a with tags } }
    modify fun s => { s with frame := { s.frame with locals := s.frame.locals.insert name id } }
    return .normal
  | .vlaFree names => freeVLAs names; return .normal
  | .vmDecl _ | .vmStatic .. => return .normal
  | .vlaExit names j =>
    let f ← exec dn j
    freeVLAs names
    return f
  | .asm a _ _ =>
    unsupported "asm" a.loc "an asm statement (the interpreter cannot execute assembly)"
termination_by structural dn

def switchBody (dn : Nat) (b : Stmt) (t : Seek) : M Flow := do
  let dn + 1 := dn | outOfDepth
  match ← seekExec dn b t with
  | .brk => return .normal
  | f => return f
termination_by structural dn

def doLoop (dn : Nat) (body : Stmt) (c : Expr) (start : Option Seek) : M Flow := do
  let dn + 1 := dn | outOfDepth
  let mut pending := start
  repeat
    tick
    let f ← match pending with
      | some t => seekExec dn body t
      | none => exec dn body
    pending := none
    match f with
    | .brk => break
    | .normal | .cont => pure ()
    | other => return other
    if !(← condition dn c) then break
  return .normal
termination_by structural dn

/-- Run `st` from the jump target `t` inside it. -/
def seekExec (dn : Nat) (st : Stmt) (t : Seek) : M Flow := do
  let dn + 1 := dn | outOfDepth
  tick
  match st with
  | .label n s => if t == .label n then exec dn s else seekExec dn s t
  | .case lo hi s =>
    match t with
    | .caseV v => if lo ≤ v && v ≤ hi then exec dn s else seekExec dn s t
    | _ => seekExec dn s t
  | .default s => if t == .dflt then exec dn s else seekExec dn s t
  | .block locals body => runBlock dn locals body (some t)
  | .ite _ a b => if contains t a then seekExec dn a t else seekExec dn b t
  | .while c b => loop dn (some c) none b (some t)
  | .for c step b _ => loop dn c step b (some t)
  | .doWhile b c => doLoop dn b c (some t)
  | .switch _ b => switchBody dn b t
  | _ => return .normal
termination_by structural dn

end

end Fuel

/-- The recursion budget for an evaluation that starts now (see `Fuel`). -/
def depthBudget : M Nat := do return 8 * ((← get).fuel + 1)

/-- The value of an expression. -/
def evalRV (e : Expr) : M Value := do Fuel.evalRV (← depthBudget) e

/-- Call the function `idx` of the program. -/
def callFunction (idx : Nat) (fnType : FunType) (args : Array (QualType × Value)) (loc : SrcPos) :
    M Value := do
  Fuel.callFunction (← depthBudget) idx fnType args loc

end LeanCFrontend.Interp
