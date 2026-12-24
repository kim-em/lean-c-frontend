/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic
import Std.Data.HashMap

/-!
# The declarations of a typed function body

The automatic objects of a function are the declarations in its typed body
(`LocalDecl`): the `declare` statements and the declarations the nodes that
make objects hold (compound literals, hidden bounds, temporaries). Lowering
builds the AST's lists from them (`TypedSource.lower`): the function's
`locals` has every declaration, and the list of each block and statement
expression the declarations in its scope, each in the order typing made the
objects (`LocalDecl.index`).

One traversal of the body collects them (`collectBody`): the declarations
in what lowering lowers (not the operands it drops: the operand of
`sizeof`, a generic selection's controlling expression and other
associations, the arguments of a builtin call that lowers to a constant,
the written operands of an atomic compound assignment, which its
operation holds again), each object once (a value that a split range
copies holds its literals at each copy), with the scope
it is in: the innermost block or statement expression around its first
occurrence (`Stmt.block`'s `scope`). The hidden bounds of a statement
expression's value go to the enclosing scope, as typing moves them
(`Elab.closeScope`): the traversal records each statement
expression's bounds and enclosing scope once (`Collected.keeps`), and
the lists follow them (`Collected.lists`). An object that typing made in code it drops
is declared by a `declare` statement typing adds (`Elab.dropped`).
-/

namespace LeanCFrontend.TypedSource

/-- The hidden bounds of a variably modified type (`Elab.vmBounds`): those
of a statement expression's value are read after it, and are objects of
the enclosing scope. -/
def typeBounds : Ast.CType → List String
  | .array (.mk e _ _) (.variable b) => b :: typeBounds e
  | .array (.mk e _ _) _ => typeBounds e
  | .pointer (.mk q _ _) => typeBounds q
  | .function (.mk (.mk r _ _) _ _ _) => typeBounds r
  | .atomic b _ _ => typeBounds b
  | _ => []

/-- The declarations of a function body (`collectBody`).

The arrays by object and by scope hold the entries from an offset on
(`declBase`, `scopeBase`), the least index or scope seen, rather than from
0, so that collecting from an expression (`Expr.decls`, `Elab.dropped`)
takes time in what it holds, not in the number of objects and scopes the
function has made before it (#370, #454). -/
structure Collected where
  /-- By `LocalDecl.index`, from `declBase` on: each object's declaration,
  and the scope of its first occurrence (`Collected.decl?`). -/
  decls : Array (Option (LocalDecl × Nat)) := #[]
  declBase : Nat := 0
  /-- By scope, from `scopeBase` on: for a statement expression whose value
  has hidden bounds, the enclosing scope and the bounds (`typeBounds`),
  which move there (`Collected.keep?`). -/
  keeps : Array (Option (Nat × List String)) := #[]
  /-- By scope, from `scopeBase` on: whether the body has the block or
  statement expression of the scope (`checkDecls`, `Collected.scope?`). -/
  scopes : Array Bool := #[]
  scopeBase : Nat := 0
  /-- The number of variable length array objects in scope (`vlaObject`
  and `vlaAlloc` statements of the enclosing bodies before the point
  reached). -/
  depth : Nat := 0
  /-- The number of variable length array objects in scope at each label
  (`depth` there), from which lowering frees the arrays a `goto` leaves. -/
  labels : Std.HashMap String Nat := {}
  /-- Whether the body allocates a variable length array. -/
  vla : Bool := false
  deriving Inhabited

/-- The array `a` of the entries from `base` on, with `f` applied to the
entry `i` (`fill` until set), and the offset of the result: the first
entry set, an empty array's offset; an entry before the offset moves it
down by as many entries as `a` has at least (or to 0), so that entries
set in decreasing order take linear time. -/
def Collected.placeAt (a : Array α) (base i : Nat) (fill : α) (f : α → α) : Array α × Nat :=
  if a.isEmpty then (#[f fill], i) else
  if i < base then
    let nb := min i (base - min base a.size)
    ((Array.replicate (base - nb) fill ++ a).modify (i - nb) f, nb)
  else if i - base < a.size then (a.modify (i - base) f, base)
  else ((a ++ Array.replicate (i - base - a.size) fill).push (f fill), base)

/-- The declaration of the object `i` in `c`, and its scope, if any. -/
def Collected.decl? (c : Collected) (i : Nat) : Option (LocalDecl × Nat) :=
  if i < c.declBase then none else c.decls[i - c.declBase]?.getD none

/-- The enclosing scope and hidden bounds `c` records for the statement
expression of the scope `s`, if any (`Collected.keeps`). -/
def Collected.keep? (c : Collected) (s : Nat) : Option (Nat × List String) :=
  if s < c.scopeBase then none else c.keeps[s - c.scopeBase]?.getD none

/-- Whether `c` has the block or statement expression of the scope `s`. -/
def Collected.scope? (c : Collected) (s : Nat) : Bool :=
  if s < c.scopeBase then false else c.scopes[s - c.scopeBase]?.getD false

/-- `c` with the declaration `d`, in scope `cur`, if no other has its
index. -/
def Collected.add (cur : Nat) (c : Collected) (d : LocalDecl) : Collected :=
  let (ds, b) := Collected.placeAt c.decls c.declBase d.index none fun
    | some x => some x
    | none => some (d, cur)
  { c with decls := ds, declBase := b }

/-- `Collected.add`, of a declaration if any. -/
def Collected.addO (cur : Nat) (c : Collected) : Option LocalDecl → Collected
  | some d => c.add cur d
  | none => c

/-- `c` with the scope `s` in its arrays by scope (`keeps`, `scopes`, of
the same length and offset). -/
def Collected.withScope (c : Collected) (s : Nat) (k : Option (Nat × List String) → Option (Nat × List String))
    (e : Bool → Bool) : Collected :=
  let (ks, b) := Collected.placeAt c.keeps c.scopeBase s none k
  let (sc, _) := Collected.placeAt c.scopes c.scopeBase s false e
  { c with keeps := ks, scopes := sc, scopeBase := b }

/-- `c` with the statement expression `s` in the scope `cur`, of a value
whose hidden bounds are `keep`. -/
def Collected.keep (c : Collected) (s cur : Nat) (keep : List String) : Collected :=
  if keep.isEmpty then c else c.withScope s (fun _ => some (cur, keep)) id

/-- `c` with the block or statement expression of the scope `s`. -/
def Collected.enter (c : Collected) (s : Nat) : Collected :=
  c.withScope s id fun _ => true

/-- `c` with the variable length arrays in scope back to `depth`: at the
end of a body. -/
def Collected.leave (c : Collected) (depth : Nat) : Collected :=
  { c with depth }

/-- `c` with one more variable length array in scope. -/
def Collected.alloc (c : Collected) : Collected :=
  { c with depth := c.depth + 1, vla := true }

/-- `c` with the label `n` at the current point. -/
def Collected.label (c : Collected) (n : String) : Collected :=
  { c with labels := c.labels.insert n c.depth }

mutual

/-- `c` with the declarations in `e`, which is in the scope `cur`. -/
def Expr.collect (cur : Nat) (c : Collected) : Expr → Collected
  -- A statement expression that is an lvalue is its value (its body has
  -- only null statements, `ExprNode.stmtExpr`), whose objects are the
  -- enclosing scope's, as typing moves them (`Elab.stmtExprBody`).
  | .mk (.stmtExpr _ _ (some v)) _ .lvalue _ _ => Expr.collect cur c v
  | .mk n ty _ _ _ => ExprNode.collect cur ty.ty c n
termination_by e => sizeOf e

/-- `Expr.collect` of a node of type `ty`. -/
def ExprNode.collect (cur : Nat) (ty : Ast.CType) (c : Collected) : ExprNode → Collected
  | .paren e _ | .sizeofExpr _ e | .offsetof _ _ _ e | .typesCompatible _ _ _ _ e | .generic _ e _ _ _
  | .alignofExpr _ e | .unevaluatedBounds _ e | .folded _ e | .foldedArgs _ e
  | .extension e | .plus e | .calleeWrappers _ e | .staticCompoundLit e | .realImag _ e
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e
  | .member e _ _ | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ =>
    Expr.collect cur c e
  | .vlaSizeofExpr x sz ev => Expr.collect cur (if ev then Expr.collect cur c x else c) sz
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _
  | .logAnd a b | .logOr a b | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _
  | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _
  | .atomicRMW _ a b _ _ | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.collect cur (Expr.collect cur c a) b
  | .cond a b d | .atomicCompareExchange a b d _ _ _ _ _ | .vmPtrAdd a b d _ | .vmPtrDiff a b d
  | .vmPtrCompoundAssign a b d _ =>
    Expr.collect cur (Expr.collect cur (Expr.collect cur c a) b) d
  | .builtinCall _ args _ l =>
    match l with
    | .arg _ | .sequencedArg _ none | .libCall .. => args.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) c
    | .sequencedArg _ (some d) => args.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) (c.add cur d)
    | .atomic a => AtomicLowering.collect cur c a
    | _ => c
  | .atomicCompound _ _ _ a => AtomicLowering.collect cur c a
  | .atomicOp a => AtomicLowering.collect cur c a
  | .var _ | .intConst _ | .enumConst .. | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. | .atomicFence _ | .atomicSignalFence _ => c
  | .call f args _ _ => args.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) (Expr.collect cur c f)
  | .builtin _ args _ _ => args.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) c
  | .compoundLit _ init d => Init.collect cur (c.addO cur d) init
  | .stmtExprValue e d after =>
    after.attach.foldl (fun c ⟨s, _⟩ => Stmt.collect cur c s) (Expr.collect cur (c.add cur d) e)
  | .vaListCopy e d => Expr.collect cur (c.add cur d) e
  | .vmTypeName pre x => Expr.collect cur (pre.attach.foldl (fun c ⟨s, _⟩ => Stmt.collect cur c s) c) x
  | .stmtExpr s body v =>
    let depth := c.depth
    let c := body.attach.foldl (fun c ⟨x, _⟩ => Stmt.collect s c x) (c.enter s)
    let c := match v with
      | some v => Expr.collect s c v
      | none => c
    (c.leave depth).keep s cur (typeBounds ty)
termination_by n => sizeOf n

def AtomicLowering.collect (cur : Nat) (c : Collected) : AtomicLowering → Collected
  | .native e => Expr.collect cur c e
  | .libCall _ args => args.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) c
  | .load _ p _ o t => AtomicOrder.collect cur (Expr.collect cur (c.add cur t) p) o
  | .store _ p v _ o t _ => AtomicOrder.collect cur (Expr.collect cur (Expr.collect cur (c.add cur t) p) v) o
  | .exchange _ p v _ o t1 t2 =>
    AtomicOrder.collect cur (Expr.collect cur (Expr.collect cur ((c.add cur t1).add cur t2) p) v) o
  | .compareExchange _ p e d _ so fo t =>
    AtomicOrder.collect cur (AtomicOrder.collect cur
      (Expr.collect cur (Expr.collect cur (Expr.collect cur (c.add cur t) p) e) d) so) fo
  | .rmwLoop _ _ _ obj v _ o _ _ ot pt vt t1 t2 =>
    let c := ((((c.addO cur ot).addO cur pt).addO cur vt).add cur t1).add cur t2
    AtomicOrder.collect cur (Expr.collect cur (Expr.collect cur c obj) v) o
  | .syncCas obj old new _ t lib =>
    let c := c.add cur t
    let c := match lib with
      | some (_, _, t2) => c.add cur t2
      | none => c
    Expr.collect cur (Expr.collect cur (Expr.collect cur c obj) old) new
  | .syncValLoop _ _ p d _ dt v eq =>
    Expr.collect cur (Expr.collect cur (Expr.collect cur ((c.addO cur dt).add cur v) p) d) eq
  | .unseq ops inner =>
    AtomicLowering.collect cur (ops.attach.foldl (fun c ⟨⟨x, t⟩, h⟩ =>
      have : sizeOf x < sizeOf ops := by
        have := Array.sizeOf_lt_of_mem h; simp only [Prod.mk.sizeOf_spec] at this; omega
      (Expr.collect cur c x).addO cur t) c) inner
  | .withPre pre inner => AtomicLowering.collect cur (Expr.collect cur c pre) inner
termination_by a => sizeOf a

def AtomicOrder.collect (cur : Nat) (c : Collected) : AtomicOrder → Collected
  | .const _ => c
  | .runtime e => Expr.collect cur c e
termination_by o => sizeOf o

def InitStep.collect (cur : Nat) (c : Collected) : InitStep → Collected
  | .store _ v => Expr.collect cur c v
  | _ => c
termination_by s => sizeOf s

def Init.collect (cur : Nat) (c : Collected) : Init → Collected
  | .none | .empty .. | .string .. => c
  | .expr e _ | .scalar e _ _ _ => Expr.collect cur c e
  | .rangeValue t e _ => Expr.collect cur (c.add cur t) e
  | .steps ss => ss.attach.foldl (fun c ⟨x, _⟩ => InitStep.collect cur c x) c
  | .list items _ _ => items.attach.foldl (fun c ⟨x, _⟩ => InitItem.collect cur c x) c
  | .compound _ _ _ i => Init.collect cur c i
termination_by i => sizeOf i

/-- (Not an item later ones override: typing declares what it made with a
`declare` statement, as lowering drops it; nor its designators, constant
expressions, `Elab.constValue`.) -/
def InitItem.collect (cur : Nat) (c : Collected) : InitItem → Collected
  | .mk _ _ x o _ _ => if o != .live then c else Init.collect cur c x
termination_by e => sizeOf e

/-- `c` with the declarations in `s`, which is in the scope `cur`. -/
def Stmt.collect (cur : Nat) (c : Collected) : Stmt → Collected
  | .expr e | .computedGoto e => Expr.collect cur c e
  | .vlaAlloc _ e _ => (Expr.collect cur c e).alloc
  | .typeofOperand _ v => Expr.collect cur c v
  | .declare d => c.add cur d
  | .init _ steps => steps.attach.foldl (fun c ⟨x, _⟩ => InitStep.collect cur c x) c
  | .initObject _ _ init => Init.collect cur c init
  | .block s body =>
    let depth := c.depth
    (body.attach.foldl (fun c ⟨x, _⟩ => Stmt.collect s c x) (c.enter s)).leave depth
  | .seq body => body.attach.foldl (fun c ⟨x, _⟩ => Stmt.collect cur c x) c
  | .ite e a (some b) => Stmt.collect cur (Stmt.collect cur (Expr.collect cur c e) a) b
  | .ite e a none => Stmt.collect cur (Expr.collect cur c e) a
  | .while e s | .switch e s => Stmt.collect cur (Expr.collect cur c e) s
  | .doWhile s e => Expr.collect cur (Stmt.collect cur c s) e
  | .for e st s _ =>
    let c := match e with
      | some e => Expr.collect cur c e
      | none => c
    let c := match st with
      | some e => Expr.collect cur c e
      | none => c
    Stmt.collect cur c s
  | .case _ _ s | .default s => Stmt.collect cur c s
  | .label n s => Stmt.collect cur (c.label n) s
  | .ret e =>
    match e with
    | some e => Expr.collect cur c e
    | none => c
  | .vlaBound _ e d => Expr.collect cur (c.addO cur d) e
  | .goto _ | .break | .continue | .null | .vmStatic .. | .typedef .. | .pragma _ => c
  | .vlaObject .. => c.alloc
  | .asm _ outs ins =>
    ins.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) (outs.attach.foldl (fun c ⟨x, _⟩ => Expr.collect cur c x) c)
termination_by s => sizeOf s

end

/-- The scope whose list has an object `name` of the scope `s`: `s`, or,
for a hidden bound of a statement expression's value, the enclosing scope's
(`Collected.keeps`), through as many as keep it. -/
def Collected.owner (c : Collected) (name : String) : Nat → Nat → Nat
  | 0, s => s
  | fuel + 1, s =>
    match c.keep? s with
    | some (p, keep) => if keep.contains name then c.owner name fuel p else s
    | none => s

/-- The lists of a function body's declarations `c`: the names in each
scope's (by scope), and the function's declarations, each in the order
typing made the objects. -/
def Collected.lists (c : Collected) : Array (Array String) × Array LocalDecl :=
  c.decls.foldl (init := (#[], #[])) fun (ls, all) e =>
    match e with
    | none => (ls, all)
    | some (d, s) =>
      if !d.inBlock then (ls, all.push d) else
      let o := c.owner d.name c.keeps.size s
      let ls := if o < ls.size then ls.modify o (·.push d.name)
        else (ls ++ Array.replicate (o - ls.size) #[]).push #[d.name]
      (ls, all.push d)

/-- The declarations of a function body (`Collected`). -/
def collectBody (body : Stmt) : Collected := Stmt.collect 0 {} body

/-- A test aid (`Options.checkLocals`, `--emit=locals-check`): whether the
declarations of a function body agree with the objects typing made,
`locals` (in the order typing made them) and `owners` (by object, the
number of the scope whose list has it, 0 for none). `none` if they do,
otherwise what differs: an object with no declaration (code typing drops
without declaring what it made: lowering would leave the object out of
the AST's lists), a declaration of no object or of another one, or an
object listed in another scope, or listed in none (a declaration not in
the block's list, `LocalDecl.inBlock` false) though the body has its
scope's block: only the objects of a scope that typing dropped are listed
in none. -/
def checkDecls (locals : Array Ast.LocalVar) (owners : Array Nat) (body : Stmt) : Option String := Id.run do
  let c := collectBody body
  if c.declBase + c.decls.size > locals.size then
    return some s!"{c.declBase + c.decls.size} declarations for {locals.size} objects"
  for h : i in [0:locals.size] do
    let v := locals[i]
    match c.decl? i with
    | none => return some s!"the object '{v.name}' (number {i}) is not declared"
    | some (d, s) =>
      if d.name != v.name then
        return some s!"declaration {i} is of '{d.name}', not '{v.name}'"
      let o' := owners[i]?.getD 0
      if d.inBlock then
        let o := c.owner d.name c.keeps.size s
        if o != o' then
          return some s!"the object '{v.name}' is listed in scope {o}, not {o'}"
      else if o' != 0 && c.scope? o' then
        return some s!"the object '{v.name}' is listed in no scope, though the body has its scope {o'}"
  return none

/-- The declarations in `e`, each once, in the order typing made the
objects. -/
def Expr.decls (e : Expr) : Array LocalDecl :=
  (Expr.collect 0 {} e).decls.filterMap (·.map (·.1))

end LeanCFrontend.TypedSource
