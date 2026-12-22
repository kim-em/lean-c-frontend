/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.LowerAtomic
import LeanCFrontend.TypedSource.Locals
import LeanCFrontend.TypedSource.Resolve
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Lowering of expressions and statements

The part of lowering (`TypedSource.lower`) that maps the typed source
tree's expressions, initialisation steps and statements to the AST's: each
node becomes the AST node of the same name, and a `paren` node becomes the
expression it contains. It is total and structural, so that a proof can
unfold it.
-/

namespace LeanCFrontend.TypedSource

/-- The AST of `sizeof x` for an operand `x` of variable length array type
(lowered) and the size `sz` (lowered), of type `ty` at `loc`
(`ExprNode.vlaSizeofExpr`): `vlaSizeof`, after the evaluation of the
operand, converted to `void`, when `evaluate` (C11 6.5.3.4p2). The operand
is an array, which the evaluation decays. -/
def lowerVlaSizeof (x sz : Ast.Expr) (evaluate : Bool) (ty : Ast.QualType) (loc : SrcPos) : Ast.Expr :=
  let s : Ast.Expr := .mk (.vlaSizeof x.ty sz) ty .rvalue loc
  if !evaluate then s else
  let d : Ast.Expr := match x.ty.ty with
    | .array elem _ => .mk (.conv .arrayDecay x false false []) (.ofType (.pointer elem)) .rvalue x.loc
    | _ => x
  .mk (.comma (.mk (.conv .toVoid d false false []) (.ofType .void) .rvalue loc) s) ty .rvalue loc

/-- What lowering reads from the program beside the node it lowers: the
composite table, for the members of the structures that initialisers
initialise, and the target, for `size_t`. -/
structure LowerCtx where
  composites : Array Ast.Composite := #[]
  target : Target := default
  /-- The enumerations, for the values of a character array's code units
  (`InitCtx.unitValue`). -/
  enums : Array Ast.EnumInfo := #[]
  /-- The names of the objects of each scope of the function being
  lowered (`Collected.lists`), by `Stmt.block`'s `scope`. -/
  scopeLocals : Array (Array String) := #[]
  /-- The variable length array objects in scope where lowering is
  (allocated by the `vlaObject` statements of the enclosing bodies before
  it), innermost first, and their number. -/
  live : List String := []
  depth : Nat := 0
  /-- `depth` at the innermost loop or `switch`, to which a `break` jumps,
  and at the innermost loop, for `continue`. -/
  breakDepth : Nat := 0
  contDepth : Nat := 0
  /-- `depth` at each label of the function (`Collected.labels`; empty when
  the function allocates no variable length array). -/
  labels : Std.HashMap String Nat := {}
  deriving Inhabited

/-- The context after the statement `s` of a body: the variable length
array that `s` allocates, if any, is in scope (C11 6.2.1p4, 6.2.4p7). -/
def LowerCtx.after (C : LowerCtx) : Stmt → LowerCtx
  | .vlaObject x .. | .vlaAlloc x .. => { C with live := x :: C.live, depth := C.depth + 1 }
  | _ => C

/-- The jump `j` from where lowering is to a point where `target` variable
length arrays are in scope: wrapped in the `vlaExit` that frees the others,
innermost first, when there are any (`docs/AST.md`, *Variably modified
types*). Typing has refused a jump into the scope of a variably modified
declaration, so that those in scope at the target are the outermost here. -/
def LowerCtx.exit (C : LowerCtx) (target : Nat) (j : Ast.Stmt) : Ast.Stmt :=
  if C.depth ≤ target then j else .vlaExit (C.live.take (C.depth - target)).toArray j

/-- The statements `ss` of a body lowered from the context `C`, ending, when
the body allocates variable length arrays (`C'` is the context after its
last statement), with the `vlaFree` that ends their lifetimes, innermost
first (C11 6.2.4p7). -/
def LowerCtx.freeing (C C' : LowerCtx) (ss : Array Ast.Stmt) : Array Ast.Stmt :=
  if C'.depth ≤ C.depth then ss else ss.push (.vlaFree (C'.live.take (C'.depth - C.depth)).toArray)

/-- `C` in the body of a loop: `break` and `continue` jump to its end. -/
def LowerCtx.loop (C : LowerCtx) : LowerCtx := { C with breakDepth := C.depth, contDepth := C.depth }

/-- The AST statements of the declaration `d` (`Stmt.declare`): none, but
`vmDecl` for an object that a declaration declares of variably modified
type, not a variable length array (`LocalDecl.vmScope`, as typing
classified its type; a variable length array's `vlaObject` is its
declaration): its scope begins there (`docs/AST.md`, *Variably modified
types*). The other declarations (temporaries, hidden bounds, objects in
code typing drops, which is in no block's list when it declares them) are
of no statement. -/
def declareAst (d : LocalDecl) : Array Ast.Stmt :=
  if d.inBlock && d.vmScope then #[.vmDecl d.var.name] else #[]

/-- The AST of a builtin call with the lowered arguments `args`, of type
`ty`, category `cat` and position `loc`, for typing's choice `l` but an
atomic operation (`AtomicLowering.toAst`, which `Expr.toAst` applies). -/
def lowerBuiltin (l : BuiltinLowering) (args : Array Ast.Expr) (ty : Ast.QualType) (cat : Ast.ValueCat)
    (loc : SrcPos) : Ast.Expr :=
  match l with
  | .arg none => args[0]?.getD (.mk (.intConst 0) ty cat loc)
  | .arg (some (k, f, fa)) => .mk (.conv k (args[0]?.getD (.mk (.intConst 0) ty cat loc)) f fa []) ty cat loc
  | .sequencedArg c temp =>
    let a := args[0]?.getD (.mk (.intConst 0) ty cat loc)
    let v : Ast.Expr := match c with
      | none => a
      | some (k, f, fa) => .mk (.conv k a f fa []) ty cat loc
    let rest := (args.extract 1 args.size).map fun b =>
      Ast.Stmt.expr (.mk (.conv .toVoid b false false []) (.ofType .void) .rvalue b.loc)
    match temp with
    -- `({ (void) b; a; })`: the other arguments, then the first, the value
    -- (a full expression, so that its side effects are complete before the
    -- value is used, as a call's would be).
    | none => .mk (.stmtExpr #[] rest (some v)) ty .rvalue loc
    -- `({ long t = a; (void) b; t; })`: the first argument, into the
    -- temporary (an object of this statement expression, in no block's list,
    -- `LocalDecl.inBlock`), then the others; the value is the temporary's.
    | some d =>
      let t : Ast.Expr := .mk (.var (.local d.name)) d.var.type .lvalue loc
      .mk (.stmtExpr #[d.name] (#[Ast.Stmt.init d.name #[.store #[] v]] ++ rest)
        (some (.mk (.conv .lvalue t false false []) ty .rvalue loc))) ty .rvalue loc
  | .intConst v => .mk (.intConst v) ty cat loc
  | .floatConst b => .mk (.floatConst b) ty cat loc
  -- A `libCall` lowering is a libc builtin's (`Elab.libCallE`), never a
  -- libatomic helper call the lowering makes (#228): not generated.
  | .libCall fn declared called => LowerAtomic.libCallAst fn declared called false args ty cat loc
  | .atomic _ => .mk (.intConst 0) ty cat loc

/-- The AST of an atomic operation (`AtomicLowering`) for the node of
type `ty` at `loc`, with `f` lowering its operands: the expansion of
`LowerAtomic`. (`AtomicLowering.toAst` is this with `Expr.toAst`, written
out so that it is structural; the constant evaluator's lowering,
`Expr.toAstConst`, uses this.) -/
def AtomicLowering.lowerWith (tg : Target) (f : Expr → Ast.Expr) (ty : Ast.QualType) (loc : SrcPos) :
    AtomicLowering → Ast.Expr
  | .native e => f e
  | .libCall fn args => LowerAtomic.call fn (args.map f) loc
  | .load fn p sz o t => LowerAtomic.load tg fn (f p) sz (ord o) t.name ty loc
  | .store fn p v sz o val value => LowerAtomic.store tg fn (f p) (f v) sz (ord o) val.name value ty loc
  | .exchange fn p v sz o val t => LowerAtomic.exchange tg fn (f p) (f v) sz (ord o) val.name t.name ty loc
  | .compareExchange fn p e d sz s fo val =>
    LowerAtomic.compareExchange tg fn (f p) (f e) (f d) sz (ord s) (ord fo) val.name loc
  | .rmwLoop l c op obj v old o sz be ot pt vt oldT newT =>
    LowerAtomic.rmwLoop tg l c op (f obj) (f v) old (ord o) sz be (ot.map (·.name)) (pt.map (·.name))
      (vt.map (·.name)) oldT.name newT.name loc
  | .syncCas obj old new wb val lib =>
    LowerAtomic.syncCas tg (f obj) (f old) (f new) wb val.name (lib.map fun (fn, sz, t) => (fn, sz, t.name)) loc
  | .syncValLoop l c p d sz dt v eq =>
    LowerAtomic.syncValLoop tg l c (f p) (f d) sz (dt.map (·.name)) v.name (f eq) ty loc
  | .unseq ops inner =>
    LowerAtomic.unseq tg (ops.map fun (e, t) => (f e, t.map (·.name))) (inner.lowerWith tg f ty loc) loc
  | .withPre pre inner =>
    let i := inner.lowerWith tg f ty loc
    .mk (.comma (f pre) i) i.ty .rvalue i.loc
where
  ord : AtomicOrder → LowerAtomic.Order
    | .const o => .inl o
    | .runtime e => .inr (f e)

/-- The AST of `x` (lowered) after the bounds `pre` (lowered) of a type
name, at `loc` (`ExprNode.vmTypeName`): a `vlaBoundExpr` for each bound,
whose size expression stays a subexpression of the enclosing expression
(C11 6.5p2, p3), and for each evaluation of a `typeof` operand,
`(({ (void) y; })), rest`. -/
def lowerBounds (pre : Array Ast.Stmt) (x : Ast.Expr) (loc : SrcPos) : Ast.Expr :=
  pre.foldr (init := x) fun s rest => match s with
    | .vlaBound b e => .mk (.vlaBoundExpr b e rest) rest.ty .rvalue loc
    | s => .mk (.comma (.mk (.stmtExpr #[] #[s] none) (.ofType .void) .rvalue loc) rest) rest.ty .rvalue loc

/-- Whether a type is a variable length array type (C11 6.7.6.2p4). -/
def isVlaType : Ast.CType → Bool
  | .array (.mk e _ _) n => (match n with | .variable _ | .unspecified => true | _ => false) || isVlaType e
  | _ => false

/-- The size of a variable length array type `t` at `loc`, computed at run
time from its hidden bounds (`docs/AST.md`, *Variably modified types*):
`len * size(elem)` in `size_t`, where `len` reads the hidden bound (or is
the constant length) and `size(elem)` is the element's, computed the same
way for a variable length array element, and otherwise `elemSize`. -/
def vlaSizeAst (tg : Target) (elemSize : Nat) (loc : SrcPos) : Ast.CType → Ast.Expr
  | .array (.mk e _ _) n =>
    let st : Ast.QualType := .ofType (.int tg.sizeT)
    let len : Ast.Expr := match n with
      | .variable b => .mk (.conv .lvalue (.mk (.var (.local b)) st .lvalue loc) false false []) st .rvalue loc
      | .fixed k => .mk (.intConst k) st .rvalue loc
      -- (Not in a declaration: `[*]` is only in a prototype.)
      | _ => .mk (.intConst 0) st .rvalue loc
    let el := if isVlaType e then vlaSizeAst tg elemSize loc e else .mk (.intConst elemSize) st .rvalue loc
    .mk (.arith .mul (.unsigned (tg.intWidth tg.sizeT)) len el false) st .rvalue loc
  | _ => .mk (.intConst elemSize) (.ofType (.int tg.sizeT)) .rvalue loc

/-- The element type and length of an array type of known length. -/
def arrayElemOf (t : Ast.QualType) : Option (Ast.QualType × Nat) :=
  match t.ty.nonAtomic with
  | .array e (.fixed n) => some (e, n)
  | _ => none

/-- An initialisation step in layout order (`Resolved.toSteps`): the step, the
key of its initialiser (`none` for a zero fill) and whether it assigns a
range temporary (`Init.rangeValue`). -/
abbrev RawStep := Ast.InitStep × Option Nat × Bool

/-- The step `s` at the path `base` followed by its own. -/
def prefixRawStep (base : Array Ast.SubobjectStep) (s : RawStep) : RawStep :=
  match s with
  | (.store p v, k, r) => (.store (base ++ p) v, k, r)
  | (.zero p, k, r) => (.zero (base ++ p), k, r)
  | (.string p us n, k, r) => (.string (base ++ p) us n, k, r)

/-- `acc` followed by `zero` steps for the elements `lo` to `hi - 1` of
the array at `path`. -/
def zeroElements (acc : Array RawStep) (path : Array Ast.SubobjectStep) (lo hi : Nat) : Array RawStep :=
  (List.range' lo (hi - lo)).foldl (init := acc) fun acc i => acc.push (.zero (path.push (.element i)), none, false)

/-- The compound literal at the base of the lvalue `x`, made of member
accesses and subscripts of it: the split read of a literal
(`Elab.splitLiteralRead?`). -/
def literalBaseAst? : Ast.Expr → Option String
  | .mk (.compoundLit n _) .. => some n
  | .mk (.member y _ _) .. | .mk (.bitField y _ _) .. => literalBaseAst? y
  | .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay y _ _ _) ..) _ _ _) ..) _) .. => literalBaseAst? y
  | _ => none

/-- The compound literal whose part (or whole) the value `v` reads. -/
def literalReadAst? : Ast.Expr → Option String
  | .mk (.conv .lvalue x _ _ _) .. => literalBaseAst? x
  | _ => none

/-- The read `v` of a part of a compound literal (`literalReadAst?`), from
the literal's object rather than the literal. -/
def literalAsObjectAst : Ast.Expr → Ast.Expr
  | .mk (.compoundLit n _) ty _ loc => .mk (.var (.local n)) ty .lvalue loc
  | .mk (.conv k y a b rp) ty c loc => .mk (.conv k (literalAsObjectAst y) a b rp) ty c loc
  | .mk (.member y ci i) ty c loc => .mk (.member (literalAsObjectAst y) ci i) ty c loc
  | .mk (.bitField y ci i) ty c loc => .mk (.bitField (literalAsObjectAst y) ci i) ty c loc
  | .mk (.deref p sub) ty c loc => .mk (.deref (literalAsObjectAst p) sub) ty c loc
  | .mk (.ptrAdd q i sz sub) ty c loc => .mk (.ptrAdd (literalAsObjectAst q) i sz sub) ty c loc
  | x => x

/-- Layout-order steps (`Resolved.toSteps`) in initialiser-list order (C11
6.7.9p19), the order of the AST (`docs/AST.md`, *Initialisers*): by the
key of each explicit step's initialiser, a `zero` step immediately after
the explicit step that precedes it in layout (first, when none does), and
steps with the same key (the elements of a GNU range) in layout order.
The first step in that order that assigns a range temporary keeps the
assignment; the later ones read the temporary, so that the value is
evaluated once, before the elements that use it, and not at all when
every element it initialised was overridden (6.7.9p19). Likewise the
first of the reads of the parts of a compound literal (a split read,
`Elab.splitLiteralRead?`, whose parts share its key) evaluates the
literal, and the others read its object. -/
def initSteps (steps : Array RawStep) : Array Ast.InitStep := Id.run do
  -- The sort key: 0 before every explicit step, `k + 1` for key `k`.
  let mut keyed : Array (Nat × Ast.InitStep × Bool) := #[]
  let mut last := 0
  for (st, k, r) in steps do
    if let some k := k then last := k + 1
    keyed := keyed.push (last, st, r)
  -- A stable merge sort: worst case O(n log n), also for the long runs of
  -- equal keys that zero fills give (`int a[N] = { [N - 1] = 1, [0] = 2 }`).
  let sorted := (keyed.toList.mergeSort fun a b => a.1 ≤ b.1).toArray
  let reads := sorted.any fun (_, st, _) => match st with
    | .store _ v => (literalReadAst? v).isSome
    | _ => false
  if !sorted.any (·.2.2) && !reads then return sorted.map (·.2.1)
  let mut assigned : Std.HashSet String := {}
  let mut out := Array.mkEmpty sorted.size
  for (_, st, r) in sorted do
    match r, st with
    | true, .store p v@(.mk (.assign x@(.mk (.var (.local tmp)) ..) _) ty _ loc) =>
      if assigned.contains tmp then out := out.push (.store p (.mk (.conv .lvalue x false false []) ty .rvalue loc))
      else
        assigned := assigned.insert tmp
        out := out.push (.store p v)
    | _, .store p v =>
      match literalReadAst? v with
      | some n =>
        -- (Literal names are not range temporaries' names.)
        if assigned.contains n then out := out.push (.store p (literalAsObjectAst v))
        else
          assigned := assigned.insert n
          out := out.push st
      | none => out := out.push st
    | _, _ => out := out.push st
  return out

/-- The initialiser `C` resolves with (`InitCtx`). -/
def LowerCtx.initCtx (C : LowerCtx) : InitCtx :=
  { composites := C.composites, enums := C.enums, target := C.target }

/-- A leaf of an automatic initialiser being resolved (`Init.resolveAst`),
its value lowered: empty braces, a value stored, the value of a GNU range
assigned to its temporary `temp` (of type `ty`, at `loc`; `Init.rangeValue`),
a string literal's code units, or steps already made. Each has its
initialiser's key. -/
inductive ALeaf where
  | empty (key : Nat)
  | store (e : Ast.Expr) (key : Nat)
  | range (temp : String) (ty : Ast.QualType) (loc : SrcPos) (e : Ast.Expr) (key : Nat)
  | string (units : Array Nat) (key : Nat)
  | steps (ss : Array Ast.InitStep)
  deriving Inhabited

/-- The `LeafOps` of an automatic initialiser: a code unit of a string
literal that a designator splits is stored as the integer constant of its
value in the element type, with the literal's key. -/
def ALeaf.ops : LeafOps ALeaf where
  isEmpty := fun | .empty _ => true | _ => false
  string? := fun | .string us k => some (us, k) | _ => none
  unit := fun et v k => .store (.mk (.intConst v) et.unqual .rvalue default) k

/-- Whether a resolved initialiser is `none` (not explicitly initialised). -/
def Resolved.isNone {α : Type} : Resolved α → Bool
  | .none => true
  | _ => false

mutual

/-- The steps of the resolved initialiser of an object of type `t` at the
path `path`, in layout order, each explicit one with its key and whether
it is the assignment of a range temporary (`initSteps` puts them in list
order): the members not explicitly initialised are zero-initialised (C11
6.7.9p21); unnamed bit-fields are left alone (6.7.9p9), and so is a
flexible array member not initialised. -/
def Resolved.toSteps (C : LowerCtx) (t : Ast.QualType) (path : Array Ast.SubobjectStep) :
    Resolved ALeaf → Array RawStep
  | .none => #[(.zero path, Option.none, false)]
  | .leaf (.empty key) => #[(.zero path, some key, false)]
  | .leaf (.store e key) => #[(.store path e, some key, false)]
  | .leaf (.range tmp ty loc e key) =>
    -- `tmp = e`; `initSteps` keeps the first of them in list order, and
    -- makes the others reads of `tmp`.
    #[(.store path (.mk (.assign (.mk (.var (.local tmp)) ty .lvalue loc) e) ty .rvalue loc), some key, true)]
  | .leaf (.string units key) =>
    let n := (arrayElemOf t).map (·.2) |>.getD units.size
    #[(.string path units (min n units.size), some key, false)]
  -- (In order: one key, which `initSteps` keeps in layout order.)
  | .leaf (.steps ss) => ss.map fun x => prefixRawStep path (x, some 0, false)
  | .arr ⟨entries⟩ =>
    if entries.all (·.2.2.isNone) then #[(.zero path, Option.none, false)]
    else match arrayElemOf t with
      | some (et, n) => Resolved.entriesSteps C et path n 0 #[] entries
      | Option.none => #[]
  | .struct ⟨members⟩ =>
    if members.all (·.isNone) then #[(.zero path, Option.none, false)]
    else match t.ty.nonAtomic with
      | .composite c =>
        let ms := (C.composites[c]?.map (·.members)).getD #[]
        Resolved.membersSteps C c ms path 0 #[] members
      | _ => #[]
  | .uni idx v =>
    match t.ty.nonAtomic with
    | .composite c =>
      match C.composites[c]?.bind (·.members[idx]?) with
      | some m => v.toSteps C m.type (path.push (.member c idx))
      | Option.none => #[]
    | _ => #[]

/-- `acc` followed by the steps of the entries of an array of `n` elements
of type `et`, from the element `next` on: zero for the elements between
the entries and after the last, and each entry's initialiser for each of
its elements (lowered once, then placed at each element). (`acc` keeps
this linear in the number of entries.) -/
def Resolved.entriesSteps (C : LowerCtx) (et : Ast.QualType) (path : Array Ast.SubobjectStep) (n next : Nat)
    (acc : Array RawStep) : List (Nat × Nat × Resolved ALeaf) → Array RawStep
  | [] => zeroElements acc path next n
  | (lo, hi, x) :: rest =>
    let rel := x.toSteps C et #[]
    let elems := (List.range' lo (hi + 1 - lo)).foldl (init := zeroElements acc path next lo) fun acc i =>
      rel.foldl (init := acc) fun acc s => acc.push (prefixRawStep (path.push (.element i)) s)
    Resolved.entriesSteps C et path n (hi + 1) elems rest

/-- `acc` followed by the steps of the members `i` onwards of the
structure `c` with the members `ms`. (`acc` keeps this linear in the
number of members.) -/
def Resolved.membersSteps (C : LowerCtx) (c : Nat) (ms : Array Ast.Member) (path : Array Ast.SubobjectStep)
    (i : Nat) (acc : Array RawStep) : List (Resolved ALeaf) → Array RawStep
  | [] => acc
  | x :: rest =>
    let here : Array RawStep := match ms[i]? with
      | Option.none => #[]
      | some m =>
        if m.name.isNone && m.bitField.isSome then #[]
        -- A flexible array member has no elements to zero (C11 6.7.2.1p18).
        else if x.isNone && m.type.ty matches .array _ .incomplete then #[]
        else x.toSteps C m.type (path.push (.member c i))
    if i < ms.size then Resolved.membersSteps C c ms path (i + 1) (acc ++ here) rest else acc

end

/-- The statement of a position that holds one (a branch, a loop's body, a
labelled statement): the statements lowering gives there, which are one
(`Stmt.toAsts`; a block, should they not be). -/
def singleStmt : Array Ast.Stmt → Ast.Stmt
  | #[s] => s
  | ss => .block #[] ss

mutual

/-- The AST expression of a typed expression. -/
def Expr.toAst (C : LowerCtx) : Expr → Ast.Expr
  | .mk (.paren x _) _ _ _ _ => (x.toAst C)
  | .mk (.sizeofExpr _ v) _ _ _ _ => (v.toAst C)
  | .mk (.offsetof _ _ _ v) _ _ _ _ => (v.toAst C)
  | .mk (.typesCompatible _ _ _ _ v) _ _ _ _ => (v.toAst C)
  | .mk (.alignofExpr _ v) _ _ _ _ => (v.toAst C)
  | .mk (.unevaluatedBounds _ v) _ _ _ _ => (v.toAst C)
  | .mk (.folded _ v) _ _ _ _ => (v.toAst C)
  | .mk (.foldedArgs _ v) _ _ _ _ => (v.toAst C)
  | .mk (.extension v) _ _ _ _ | .mk (.plus v) _ _ _ _ | .mk (.calleeWrappers _ v) _ _ _ _
  | .mk (.staticCompoundLit v) _ _ _ _ | .mk (.realImag _ v) _ _ _ _ => (v.toAst C)
  | .mk (.generic _ x _ _ _) _ _ _ _ => (x.toAst C)
  | .mk (.builtinCall _ _ _ (.atomic a)) ty _ loc _ => a.toAst C ty loc
  | .mk (.builtinCall _ as _ l) ty cat loc _ => lowerBuiltin l (as.attach.map fun ⟨x, _⟩ => x.toAst C) ty cat loc
  | .mk (.atomicCompound _ _ _ a) ty _ loc _ => a.toAst C ty loc
  | .mk (.atomicOp a) ty _ loc _ => a.toAst C ty loc
  | .mk (.vlaSizeofExpr x sz ev) ty _ loc _ => lowerVlaSizeof (x.toAst C) (sz.toAst C) ev ty loc
  | .mk (.vmTypeName pre x) _ _ loc _ => lowerBounds (pre.attach.foldl (fun acc ⟨s, _⟩ => acc ++ s.toAsts C) #[]) (x.toAst C) loc
  -- (A statement expression that is an lvalue is the lvalue that is its
  -- value: its body has only null statements, `ExprNode.stmtExpr`.)
  | .mk (.stmtExpr _ _ (some v)) _ .lvalue _ _ => (v.toAst C)
  | .mk n ty cat loc _ => .mk (n.toAst C ty) ty cat loc
termination_by x => sizeOf x

/-- The AST node of a typed node of type `ty` (other than `paren`, which `Expr.toAst`
removes: here, the node of the expression inside it). -/
def ExprNode.toAst (C : LowerCtx) (ty : Ast.QualType) : ExprNode → Ast.ExprNode
  | .paren x _ => (x.toAst C).node
  | .sizeofExpr _ v => (v.toAst C).node
  | .offsetof _ _ _ v => (v.toAst C).node
  | .typesCompatible _ _ _ _ v => (v.toAst C).node
  | .alignofExpr _ v => (v.toAst C).node
  | .unevaluatedBounds _ v => (v.toAst C).node
  | .folded _ v => (v.toAst C).node
  | .foldedArgs _ v => (v.toAst C).node
  | .extension v | .plus v | .calleeWrappers _ v | .staticCompoundLit v | .realImag _ v => (v.toAst C).node
  | .generic _ x _ _ _ => (x.toAst C).node
  -- (`Expr.toAst` lowers it with the node's position.)
  | .builtinCall _ _ _ (.atomic a) => (a.toAst C ty default).node
  | .builtinCall _ as _ l => (lowerBuiltin l (as.attach.map fun ⟨x, _⟩ => x.toAst C) ty .rvalue default).node
  | .atomicCompound _ _ _ a => (a.toAst C ty default).node
  | .atomicOp a => (a.toAst C ty default).node
  -- (`Expr.toAst` lowers it with the node's type and position, which are
  -- the size's.)
  | .vlaSizeofExpr x sz ev => (lowerVlaSizeof (x.toAst C) (sz.toAst C) ev sz.ty sz.loc).node
  | .var v => .var v
  | .intConst value => .intConst value
  | .enumConst _ value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value m => .sizeofType operand value m
  | .alignofType operand value m => .alignofType operand value m
  | .vlaSizeof operand size => .vlaSizeof operand (size.toAst C)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (size.toAst C) (rest.toAst C)
  -- (`Expr.toAst` lowers it with the node's position.)
  | .vmTypeName pre x => (lowerBounds (pre.attach.foldl (fun acc ⟨s, _⟩ => acc ++ s.toAsts C) #[]) (x.toAst C) x.loc).node
  | .conv kind e fromCast fenvAccess rp => .conv kind (e.toAst C) fromCast fenvAccess rp
  | .unary op kind e => .unary op kind (e.toAst C)
  | .logNot e => .logNot (e.toAst C)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (lhs.toAst C) (rhs.toAst C) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (lhs.toAst C) (rhs.toAst C) fenvAccess
  | .ptrAdd ptr idx elemSize subtract => .ptrAdd (ptr.toAst C) (idx.toAst C) elemSize subtract
  | .ptrDiff lhs rhs elemSize => .ptrDiff (lhs.toAst C) (rhs.toAst C) elemSize
  | .vmPtrAdd ptr idx elemSize subtract => .vmPtrAdd (ptr.toAst C) (idx.toAst C) (elemSize.toAst C) subtract
  | .vmPtrDiff lhs rhs elemSize => .vmPtrDiff (lhs.toAst C) (rhs.toAst C) (elemSize.toAst C)
  | .logAnd lhs rhs => .logAnd (lhs.toAst C) (rhs.toAst C)
  | .logOr lhs rhs => .logOr (lhs.toAst C) (rhs.toAst C)
  | .cond c t e => .cond (c.toAst C) (t.toAst C) (e.toAst C)
  | .comma lhs rhs => .comma (lhs.toAst C) (rhs.toAst C)
  | .deref e subscript => .deref (e.toAst C) subscript
  | .addrOf e => .addrOf (e.toAst C)
  | .labelAddr f l => .labelAddr f l
  | .member e composite index => .member (e.toAst C) composite index
  | .bitField e composite index => .bitField (e.toAst C) composite index
  | .complexPart imag e => .complexPart imag (e.toAst C)
  | .assign lhs rhs => .assign (lhs.toAst C) (rhs.toAst C)
  | .compoundAssign op kind lhs rhs computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (lhs.toAst C) (rhs.toAst C) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign lhs idx elemSize subtract => .ptrCompoundAssign (lhs.toAst C) (idx.toAst C) elemSize subtract
  | .intPtrAddAssign lhs ptr elemSize fromCompute => .intPtrAddAssign (lhs.toAst C) (ptr.toAst C) elemSize fromCompute
  | .incDec pre inc lhs kind computeType fenvAccess => .incDec pre inc (lhs.toAst C) kind computeType fenvAccess
  | .ptrIncDec pre inc lhs elemSize => .ptrIncDec pre inc (lhs.toAst C) elemSize
  | .vmPtrCompoundAssign lhs idx elemSize subtract => .vmPtrCompoundAssign (lhs.toAst C) (idx.toAst C) (elemSize.toAst C) subtract
  | .vmPtrIncDec pre inc lhs elemSize => .vmPtrIncDec pre inc (lhs.toAst C) (elemSize.toAst C)
  | .call fn args fnType g => .call (fn.toAst C) (args.attach.map fun ⟨x, _⟩ => (x.toAst C)) fnType g
  | .builtin b args name fenvAccess => .builtin b (args.attach.map fun ⟨x, _⟩ => (x.toAst C)) name fenvAccess
  | .vaArg ap => .vaArg (ap.toAst C)
  | .compoundLit name init _ => .compoundLit name (initSteps ((init.resolveAst C ty).toSteps C ty #[]))
  -- The value of a statement expression held in its temporary
  -- (`ExprNode.stmtExprValue`): the body is followed by the temporary's
  -- declaration and initialisation and by the statements after them,
  -- before the frees of its variable length arrays, and the value is the
  -- temporary's read, of the node's type and position.
  | .stmtExpr sc body (some (.mk (.stmtExprValue e d after) vty _ vloc _)) =>
    let (ss, C') := Stmt.bodyToAsts C body
    let ss := (ss ++ declareAst d).push (.init d.name #[.store #[] (e.toAst C')])
    let (ss', C') := Stmt.bodyToAsts C' after
    .stmtExpr (C.scopeLocals[sc]?.getD #[]) (C.freeing C' (ss ++ ss'))
      (some (.mk (.conv .lvalue (.mk (.var (.local d.name)) d.var.type .lvalue vloc) false false []) vty .rvalue vloc))
  | .stmtExpr sc body value =>
    let (ss, C') := Stmt.bodyToAsts C body
    .stmtExpr (C.scopeLocals[sc]?.getD #[]) (C.freeing C' ss) (value.attach.map fun ⟨x, _⟩ => (x.toAst C'))
  -- (Only a statement expression's value, above; here, for the expressions
  -- typing lowers itself.)
  | .stmtExprValue e _ _ => (e.toAst C).node
  -- The copy of a `va_list` value: the compound literal, its temporary,
  -- initialised with it.
  | .vaListCopy e d => .compoundLit d.name #[.store #[] (e.toAst C)]
  | .atomicLoad obj order buffer => .atomicLoad (obj.toAst C) order buffer
  | .atomicStore obj val order buffer => .atomicStore (obj.toAst C) (val.toAst C) order buffer
  | .atomicExchange obj val order buffer => .atomicExchange (obj.toAst C) (val.toAst C) order buffer
  | .atomicRMW op obj val fetchOld order => .atomicRMW op (obj.toAst C) (val.toAst C) fetchOld order
  | .atomicCompareExchange obj expected desired weak success failure buffer writeBack => .atomicCompareExchange (obj.toAst C) (expected.toAst C) (desired.toAst C) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order
termination_by x => sizeOf x

/-- The AST of an atomic operation (`AtomicLowering`) for the node of
type `ty` at `loc`: `AtomicLowering.lowerWith` with `Expr.toAst`. -/
def AtomicLowering.toAst (C : LowerCtx) (ty : Ast.QualType) (loc : SrcPos) : AtomicLowering → Ast.Expr
  | .native e => e.toAst C
  | .libCall fn args => LowerAtomic.call fn (args.attach.map fun ⟨x, _⟩ => x.toAst C) loc
  | .load fn p sz o t => LowerAtomic.load C.target fn (p.toAst C) sz (o.toAst C) t.name ty loc
  | .store fn p v sz o val value =>
    LowerAtomic.store C.target fn (p.toAst C) (v.toAst C) sz (o.toAst C) val.name value ty loc
  | .exchange fn p v sz o val t =>
    LowerAtomic.exchange C.target fn (p.toAst C) (v.toAst C) sz (o.toAst C) val.name t.name ty loc
  | .compareExchange fn p e d sz s fo val =>
    LowerAtomic.compareExchange C.target fn (p.toAst C) (e.toAst C) (d.toAst C) sz (s.toAst C) (fo.toAst C)
      val.name loc
  | .rmwLoop l c op obj v old o sz be ot pt vt oldT newT =>
    LowerAtomic.rmwLoop C.target l c op (obj.toAst C) (v.toAst C) old (o.toAst C) sz be (ot.map (·.name))
      (pt.map (·.name)) (vt.map (·.name)) oldT.name newT.name loc
  | .syncCas obj old new wb val lib =>
    LowerAtomic.syncCas C.target (obj.toAst C) (old.toAst C) (new.toAst C) wb val.name
      (lib.map fun (fn, sz, t) => (fn, sz, t.name)) loc
  | .syncValLoop l c p d sz dt v eq =>
    LowerAtomic.syncValLoop C.target l c (p.toAst C) (d.toAst C) sz (dt.map (·.name)) v.name (eq.toAst C) ty loc
  | .unseq ops inner =>
    LowerAtomic.unseq C.target (ops.attach.map fun ⟨x, h⟩ =>
      have : sizeOf x.1 < sizeOf x := by cases x; simp only [Prod.mk.sizeOf_spec]; omega
      have := Array.sizeOf_lt_of_mem h
      (x.1.toAst C, x.2.map (·.name))) (inner.toAst C ty loc) loc
  | .withPre pre inner =>
    let i := inner.toAst C ty loc
    .mk (.comma (pre.toAst C) i) i.ty .rvalue i.loc
termination_by x => sizeOf x

/-- A memory order operand, lowered. -/
def AtomicOrder.toAst (C : LowerCtx) : AtomicOrder → LowerAtomic.Order
  | .const o => .inl o
  | .runtime e => .inr (e.toAst C)
termination_by x => sizeOf x

/-- The initialiser as written `i` of an object of type `t`, resolved
(`TypedSource.Resolve`), each leaf lowered: the items of each list applied
in order to the subobjects typing resolved them to (C11 6.7.9p19), but
for those lowering leaves out (`InitItem.leftOut`), which are not
lowered, so that a value overridden costs nothing to lower; a compound
literal as the initialiser is its list. -/
def Init.resolveAst (C : LowerCtx) (t : Ast.QualType) : Init → Resolved ALeaf
  | .none => .none
  | .empty k .. => .leaf (.empty k)
  | .expr e k => .leaf (.store (e.toAst C) k)
  | .scalar e _ _ k => .leaf (.store (e.toAst C) k)
  | .rangeValue tmp e k => .leaf (.range tmp.name e.ty.unqual e.loc (e.toAst C) k)
  | .string _ us k => .leaf (.string us k)
  | .steps ss => .leaf (.steps (ss.attach.map fun ⟨x, _⟩ => x.toAst C))
  | .compound _ _ _ i => Init.resolveAst C t i
  | .list items _ _ =>
    let L := C.initCtx
    items.attach.foldl (init := L.empty t) fun tree ⟨it, h⟩ =>
      match it, h with
      | .mk _ path init use _ _, h =>
        have : sizeOf init < sizeOf items := by
          have := Array.sizeOf_lt_of_mem h
          simp only [InitItem.mk.sizeOf_spec] at this
          omega
        -- (An item lowering leaves out is not lowered.)
        if use != .live then tree else
        match L.typeAt t path with
        | some st => tree.setAt L ALeaf.ops t path 0 (Init.resolveAst C st init)
        | none => tree
termination_by x => sizeOf x

def InitStep.toAst (C : LowerCtx) : InitStep → Ast.InitStep
  | .store path value => .store path (value.toAst C)
  | .zero path => .zero path
  | .string path units count => .string path units count
termination_by x => sizeOf x

/-- The AST statements of a typed statement: one, but for a statement
that lowering removes (`typedef`), only ever among a block's (or
statement expression's) items. -/
def Stmt.toAsts (C : LowerCtx) : Stmt → Array Ast.Stmt
  | .expr e => #[.expr (e.toAst C)]
  | .init name steps => #[.init name (steps.attach.map fun ⟨x, _⟩ => (x.toAst C))]
  | .initObject name ty init =>
    -- (`init x #[]` is only ever a declaration without an initialiser.)
    let steps := initSteps ((init.resolveAst C ty).toSteps C ty #[])
    #[.init name (if steps.isEmpty then #[.zero #[]] else steps)]
  | .block sc body =>
    let (ss, C') := Stmt.bodyToAsts C body
    #[.block (C.scopeLocals[sc]?.getD #[]) (C.freeing C' ss)]
  -- (In the enclosing scope: it allocates no variable length array.)
  | .seq body => #[.block #[] (Stmt.bodyToAsts C body).1]
  | .declare d => declareAst d
  | .ite c t (some e) => #[.ite (c.toAst C) (singleStmt (t.toAsts C)) (singleStmt (e.toAsts C))]
  | .ite c t none => #[.ite (c.toAst C) (singleStmt (t.toAsts C)) .null]
  | .while c body => #[.while (c.toAst C) (singleStmt (body.toAsts C.loop))]
  | .doWhile body c => #[.doWhile (singleStmt (body.toAsts C.loop)) (c.toAst C)]
  | .«for» cond step body init => #[.«for» (cond.attach.map fun ⟨x, _⟩ => (x.toAst C)) (step.attach.map fun ⟨x, _⟩ => (x.toAst C)) (singleStmt (body.toAsts C.loop)) init]
  | .switch e body => #[.switch (e.toAst C) (singleStmt (body.toAsts { C with breakDepth := C.depth }))]
  | .case lo hi s => #[.case lo hi (singleStmt (s.toAsts C))]
  | .default s => #[.default (singleStmt (s.toAsts C))]
  | .label name s => #[.label name (singleStmt (s.toAsts C))]
  | .goto name => #[C.exit (C.labels.getD name C.depth) (.goto name)]
  | .computedGoto e => #[.computedGoto (e.toAst C)]
  | .«break» => #[C.exit C.breakDepth .«break»]
  | .«continue» => #[C.exit C.contDepth .«continue»]
  -- (A `void` expression in a function returning `void`: `e; return;`,
  -- in a block without objects.)
  | .ret (some e) =>
    if e.ty.ty matches .void then #[.block #[] #[.expr (e.toAst C), C.exit 0 (.ret none)]]
    else #[C.exit 0 (.ret (some (e.toAst C)))]
  | .ret none => #[C.exit 0 (.ret none)]
  | .null => #[.null]
  | .vlaBound bound size _ => #[.vlaBound bound (size.toAst C)]
  | .typeofOperand _ value => #[.expr (value.toAst C)]
  | .vlaAlloc name size align => #[.vlaAlloc name (size.toAst C) align]
  | .vlaObject name type elemSize align loc => #[.vlaAlloc name (vlaSizeAst C.target elemSize loc type.ty) align]
  | .vmStatic symbol type => #[.vmStatic symbol type]
  | .typedef _ _ => #[]
  | .asm info outputs inputs => #[.asm info (outputs.attach.map fun ⟨x, _⟩ => (x.toAst C)) (inputs.attach.map fun ⟨x, _⟩ => (x.toAst C))]
  | .pragma directive => #[.pragma directive]
termination_by x => sizeOf x

/-- The AST statements of the statements `ss` of a body (a block's, a
statement expression's), each lowered in the scope the statements before
it leave (`LowerCtx.after`: the variable length arrays they allocate), and
the context after the last. -/
def Stmt.bodyToAsts (C : LowerCtx) (ss : Array Stmt) : Array Ast.Stmt × LowerCtx :=
  ss.attach.foldl (fun (acc, C) ⟨x, _⟩ => (acc ++ x.toAsts C, C.after x)) (#[], C)
termination_by sizeOf ss

end

/-- The AST statement of a typed statement in a position that holds one
(`Stmt.toAsts`). -/
def Stmt.toAst (C : LowerCtx) (s : Stmt) : Ast.Stmt := singleStmt (s.toAsts C)

mutual

/-- The typed expression of an AST expression, without spans (for the
values typing takes from the AST's tables, such as a named constant's). -/
def Expr.ofAst : Ast.Expr → Expr
  | .mk n ty cat loc => .mk (ExprNode.ofAst n) ty cat loc {}

def ExprNode.ofAst : Ast.ExprNode → ExprNode
  | .var v => .var v
  | .intConst value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value m => .sizeofType operand value m
  | .alignofType operand value m => .alignofType operand value m
  | .vlaSizeof operand size => .vlaSizeof operand (Expr.ofAst size)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (Expr.ofAst size) (Expr.ofAst rest)
  | .conv kind e fromCast fenvAccess rp => .conv kind (Expr.ofAst e) fromCast fenvAccess rp
  | .unary op kind e => .unary op kind (Expr.ofAst e)
  | .logNot e => .logNot (Expr.ofAst e)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (Expr.ofAst lhs) (Expr.ofAst rhs) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (Expr.ofAst lhs) (Expr.ofAst rhs) fenvAccess
  | .ptrAdd ptr idx elemSize subtract => .ptrAdd (Expr.ofAst ptr) (Expr.ofAst idx) elemSize subtract
  | .ptrDiff lhs rhs elemSize => .ptrDiff (Expr.ofAst lhs) (Expr.ofAst rhs) elemSize
  | .vmPtrAdd ptr idx elemSize subtract => .vmPtrAdd (Expr.ofAst ptr) (Expr.ofAst idx) (Expr.ofAst elemSize) subtract
  | .vmPtrDiff lhs rhs elemSize => .vmPtrDiff (Expr.ofAst lhs) (Expr.ofAst rhs) (Expr.ofAst elemSize)
  | .logAnd lhs rhs => .logAnd (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .logOr lhs rhs => .logOr (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .cond c t e => .cond (Expr.ofAst c) (Expr.ofAst t) (Expr.ofAst e)
  | .comma lhs rhs => .comma (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .deref e subscript => .deref (Expr.ofAst e) subscript
  | .addrOf e => .addrOf (Expr.ofAst e)
  | .labelAddr f l => .labelAddr f l
  | .member e composite index => .member (Expr.ofAst e) composite index
  | .bitField e composite index => .bitField (Expr.ofAst e) composite index
  | .complexPart imag e => .complexPart imag (Expr.ofAst e)
  | .assign lhs rhs => .assign (Expr.ofAst lhs) (Expr.ofAst rhs)
  | .compoundAssign op kind lhs rhs computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (Expr.ofAst lhs) (Expr.ofAst rhs) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign lhs idx elemSize subtract => .ptrCompoundAssign (Expr.ofAst lhs) (Expr.ofAst idx) elemSize subtract
  | .intPtrAddAssign lhs ptr elemSize fromCompute => .intPtrAddAssign (Expr.ofAst lhs) (Expr.ofAst ptr) elemSize fromCompute
  | .incDec pre inc lhs kind computeType fenvAccess => .incDec pre inc (Expr.ofAst lhs) kind computeType fenvAccess
  | .ptrIncDec pre inc lhs elemSize => .ptrIncDec pre inc (Expr.ofAst lhs) elemSize
  | .vmPtrCompoundAssign lhs idx elemSize subtract => .vmPtrCompoundAssign (Expr.ofAst lhs) (Expr.ofAst idx) (Expr.ofAst elemSize) subtract
  | .vmPtrIncDec pre inc lhs elemSize => .vmPtrIncDec pre inc (Expr.ofAst lhs) (Expr.ofAst elemSize)
  | .call fn args fnType g => .call (Expr.ofAst fn) (args.attach.map fun ⟨x, _⟩ => Expr.ofAst x) fnType g
  | .builtin b args name fenvAccess => .builtin b (args.attach.map fun ⟨x, _⟩ => Expr.ofAst x) name fenvAccess
  | .vaArg ap => .vaArg (Expr.ofAst ap)
  -- (Its steps, already made: `Init.steps`.)
  | .compoundLit name steps => .compoundLit name (.steps (steps.attach.map fun ⟨x, _⟩ => InitStep.ofAst x)) none
  | .stmtExpr _ body value => .stmtExpr 0 (body.attach.map fun ⟨x, _⟩ => Stmt.ofAst x) (value.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .atomicLoad obj order buffer => .atomicLoad (Expr.ofAst obj) order buffer
  | .atomicStore obj val order buffer => .atomicStore (Expr.ofAst obj) (Expr.ofAst val) order buffer
  | .atomicExchange obj val order buffer => .atomicExchange (Expr.ofAst obj) (Expr.ofAst val) order buffer
  | .atomicRMW op obj val fetchOld order => .atomicRMW op (Expr.ofAst obj) (Expr.ofAst val) fetchOld order
  | .atomicCompareExchange obj expected desired weak success failure buffer writeBack => .atomicCompareExchange (Expr.ofAst obj) (Expr.ofAst expected) (Expr.ofAst desired) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order

def InitStep.ofAst : Ast.InitStep → InitStep
  | .store path value => .store path (Expr.ofAst value)
  | .zero path => .zero path
  | .string path units count => .string path units count

def Stmt.ofAst : Ast.Stmt → Stmt
  | .expr e => .expr (Expr.ofAst e)
  | .init name steps => .init name (steps.attach.map fun ⟨x, _⟩ => InitStep.ofAst x)
  | .block _ body => .block 0 (body.attach.map fun ⟨x, _⟩ => Stmt.ofAst x)
  | .ite c t e => .ite (Expr.ofAst c) (Stmt.ofAst t) (some (Stmt.ofAst e))
  | .while c body => .while (Expr.ofAst c) (Stmt.ofAst body)
  | .doWhile body c => .doWhile (Stmt.ofAst body) (Expr.ofAst c)
  | .«for» cond step body init => .«for» (cond.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (step.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (Stmt.ofAst body) init
  | .switch e body => .switch (Expr.ofAst e) (Stmt.ofAst body)
  | .case lo hi s => .case lo hi (Stmt.ofAst s)
  | .default s => .default (Stmt.ofAst s)
  | .label name s => .label name (Stmt.ofAst s)
  | .goto name => .goto name
  | .computedGoto e => .computedGoto (Expr.ofAst e)
  | .«break» => .«break»
  | .«continue» => .«continue»
  | .ret e => .ret (e.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .null => .null
  | .vlaBound bound size => .vlaBound bound (Expr.ofAst size) none
  | .vlaAlloc name size align => .vlaAlloc name (Expr.ofAst size) align
  -- (Lowering makes these again from the `vlaAlloc` statements: a
  -- statement read back is a constant's, which has none.)
  | .vlaFree _ | .vmDecl _ => .null
  | .vlaExit _ jump => Stmt.ofAst jump
  | .vmStatic symbol type => .vmStatic symbol type
  | .asm info outputs inputs => .asm info (outputs.attach.map fun ⟨x, _⟩ => Expr.ofAst x) (inputs.attach.map fun ⟨x, _⟩ => Expr.ofAst x)
  | .pragma directive => .pragma directive

end

/-- The AST of the block of a function's body, `s`: for `main` (`isMain`)
of return type `int`, its statements end with `return 0` at `start`
(C11 5.1.2.2.3: reaching the end of `main` returns 0), before the
`vlaFree` of its variable length arrays, which that `return` frees. -/
def bodyBlockAst (C : LowerCtx) (isMain : Bool) (start : SrcPos) (s : Stmt) : Ast.Stmt :=
  match isMain, s with
  | true, .block sc ss =>
    let (out, C') := Stmt.bodyToAsts C ss
    let zero : Ast.Expr := .mk (.intConst 0) (.ofType (.int .int)) .rvalue start
    .block (C.scopeLocals[sc]?.getD #[]) (C.freeing C' (out.push (C'.exit 0 (.ret (some zero)))))
  | _, s => s.toAst C

/-- The AST of a function body: its automatic objects are the declarations
in it (`collectBody`), those whose address the source takes marked, and
each scope's list those of the scope (`Collected.lists`); `isMain` for the
body of `main` returning `int` (`bodyBlockAst`). -/
def FunctionBody.toAst (C : LowerCtx) (b : FunctionBody) (isMain : Bool := false) : Ast.FunctionBody :=
  let c := collectBody b.body
  let labels := if c.vla then c.labels else {}
  let (scopes, decls) := c.lists
  let taken : Std.HashSet String := b.addressTaken.foldl (·.insert ·) {}
  let mark (v : Ast.LocalVar) : Ast.LocalVar :=
    if !taken.isEmpty && taken.contains v.name then { v with notRegisterable := true } else v
  { params := b.params, locals := decls.map (mark ·.var), knr := b.knr,
    body := bodyBlockAst { C with scopeLocals := scopes, labels } isMain b.start b.body }

def FunctionDecl.toAst (C : LowerCtx) (f : FunctionDecl) : Ast.FunctionDecl :=
  { name := f.name, symbol := f.symbol, type := f.type, linkage := f.linkage,
    definition := f.definition, isInline := f.isInline, noreturn := f.noreturn,
    alwaysInline := f.alwaysInline, noinline := f.noinline, attrs := f.attrs,
    body := f.body.map (fun b => b.toAst C (f.name == "main" && b.ret.ty == .int .int)), align := f.align, loc := f.loc, outputLoc := f.outputLoc,
    declLocs := f.declLocs, ownAttrs := f.ownAttrs, typeQuals := f.typeQuals }


/-! The lowering that the constant evaluator sees (`Elab.evalIntConst`,
`Elab.namedConstant`), in time proportional to the part of the expression
that it inspects: a node it evaluates through (conversions of the kinds it
evaluates, operators, conditionals, member paths) is lowered with its
operands; a builtin call with its arguments, in full; any other node
(another conversion too) with its constructor and fields, but with default
operands, since the evaluator (and `Elab.checkIntConstForm`) rejects it by
its constructor (and kind) alone. -/

mutual
partial def Expr.toAstConst : Expr → Ast.Expr
  | .mk (.paren x _) _ _ _ _ => x.toAstConst
  | .mk (.sizeofExpr _ v) _ _ _ _ => v.toAstConst
  | .mk (.offsetof _ _ _ v) _ _ _ _ => v.toAstConst
  | .mk (.typesCompatible _ _ _ _ v) _ _ _ _ => v.toAstConst
  | .mk (.alignofExpr _ v) _ _ _ _ => v.toAstConst
  | .mk (.unevaluatedBounds _ v) _ _ _ _ => v.toAstConst
  | .mk (.folded _ v) _ _ _ _ => v.toAstConst
  | .mk (.foldedArgs _ v) _ _ _ _ => v.toAstConst
  | .mk (.extension v) _ _ _ _ | .mk (.plus v) _ _ _ _ | .mk (.calleeWrappers _ v) _ _ _ _
  | .mk (.staticCompoundLit v) _ _ _ _ | .mk (.realImag _ v) _ _ _ _ => v.toAstConst
  | .mk (.generic _ x _ _ _) _ _ _ _ => x.toAstConst
  | .mk (.builtinCall _ _ _ (.atomic a)) ty _ loc _ => a.lowerWith default Expr.toAstConst ty loc
  | .mk (.builtinCall _ as _ l) ty cat loc _ => lowerBuiltin l (as.map Expr.toAstConst) ty cat loc
  | .mk (.atomicCompound _ _ _ a) ty _ loc _ => a.lowerWith default Expr.toAstConst ty loc
  | .mk (.atomicOp a) ty _ loc _ => a.lowerWith default Expr.toAstConst ty loc
  | .mk (.vlaSizeofExpr x sz ev) ty _ loc _ => lowerVlaSizeof x.toAstConst sz.toAstConst ev ty loc
  | .mk (.vmTypeName pre x) _ _ loc _ => lowerBounds (pre.foldl (fun acc s => acc ++ s.toAsts {}) #[]) x.toAstConst loc
  | .mk n ty cat loc _ => .mk n.toAstConst ty cat loc

partial def ExprNode.toAstConst : ExprNode → Ast.ExprNode
  | .paren x _ => x.toAstConst.node
  | .sizeofExpr _ v => v.toAstConst.node
  | .offsetof _ _ _ v => v.toAstConst.node
  | .typesCompatible _ _ _ _ v => v.toAstConst.node
  | .alignofExpr _ v => v.toAstConst.node
  | .unevaluatedBounds _ v => v.toAstConst.node
  | .folded _ v => v.toAstConst.node
  | .foldedArgs _ v => v.toAstConst.node
  | .extension v | .plus v | .calleeWrappers _ v | .staticCompoundLit v | .realImag _ v => v.toAstConst.node
  | .generic _ x _ _ _ => x.toAstConst.node
  | .builtinCall _ _ _ (.atomic a) | .atomicCompound _ _ _ a | .atomicOp a =>
    (a.lowerWith default Expr.toAstConst default default).node
  | .builtinCall _ as _ l => (lowerBuiltin l (as.map Expr.toAstConst) default .rvalue default).node
  | .vlaSizeofExpr x sz ev => (lowerVlaSizeof x.toAstConst sz.toAstConst ev sz.ty sz.loc).node
  | .var v => .var v
  | .intConst value => .intConst value
  | .enumConst _ value => .intConst value
  | .floatConst v => .floatConst v
  | .complexConst re im => .complexConst re im
  | .stringLit symbol => .stringLit symbol
  | .sizeofType operand value m => .sizeofType operand value m
  | .alignofType operand value m => .alignofType operand value m
  | .vlaSizeof operand size => .vlaSizeof operand (size.toAstConst)
  | .vlaBoundExpr bound size rest => .vlaBoundExpr bound (size.toAstConst) (rest.toAstConst)
  | .vmTypeName pre x => (lowerBounds (pre.foldl (fun acc s => acc ++ s.toAsts {}) #[]) x.toAstConst x.loc).node
  -- A conversion the evaluator rejects by its kind (`pointerToInt`,
  -- `intToPointer`, ...), with a default operand: an address converted to
  -- an integer is not lowered with the pointer constant it converts, which
  -- may nest more of them (#406).
  | .conv kind e fromCast fenvAccess replaced =>
    if kind matches .lvalue | .intPromotion | .usualArith | .cast | .assign | .defaultArgPromotion | .toBool then
      .conv kind (e.toAstConst) fromCast fenvAccess replaced
    else .conv kind default fromCast fenvAccess replaced
  | .unary op kind e => .unary op kind (e.toAstConst)
  | .logNot e => .logNot (e.toAstConst)
  | .arith op kind lhs rhs fenvAccess => .arith op kind (lhs.toAstConst) (rhs.toAstConst) fenvAccess
  | .cmp op kind lhs rhs fenvAccess => .cmp op kind (lhs.toAstConst) (rhs.toAstConst) fenvAccess
  | .ptrAdd _ _ elemSize subtract => .ptrAdd (default) (default) elemSize subtract
  | .ptrDiff _ _ elemSize => .ptrDiff (default) (default) elemSize
  | .vmPtrAdd _ _ _ subtract => .vmPtrAdd (default) (default) (default) subtract
  | .vmPtrDiff _ _ _ => .vmPtrDiff (default) (default) (default)
  | .logAnd lhs rhs => .logAnd (lhs.toAstConst) (rhs.toAstConst)
  | .logOr lhs rhs => .logOr (lhs.toAstConst) (rhs.toAstConst)
  | .cond c t e => .cond (c.toAstConst) (t.toAstConst) (e.toAstConst)
  | .comma lhs rhs => .comma (lhs.toAstConst) (rhs.toAstConst)
  | .deref _ subscript => .deref (default) subscript
  | .addrOf _ => .addrOf (default)
  | .labelAddr f l => .labelAddr f l
  | .member e composite index => .member (e.toAstConst) composite index
  | .bitField e composite index => .bitField (e.toAstConst) composite index
  | .complexPart imag _ => .complexPart imag (default)
  | .assign _ _ => .assign (default) (default)
  | .compoundAssign op kind _ _ computeType toCompute fromCompute fenvAccess => .compoundAssign op kind (default) (default) computeType toCompute fromCompute fenvAccess
  | .ptrCompoundAssign _ _ elemSize subtract => .ptrCompoundAssign (default) (default) elemSize subtract
  | .intPtrAddAssign _ _ elemSize fromCompute => .intPtrAddAssign (default) (default) elemSize fromCompute
  | .incDec pre inc _ kind computeType fenvAccess => .incDec pre inc (default) kind computeType fenvAccess
  | .ptrIncDec pre inc _ elemSize => .ptrIncDec pre inc (default) elemSize
  | .vmPtrCompoundAssign _ _ _ subtract => .vmPtrCompoundAssign (default) (default) (default) subtract
  | .vmPtrIncDec pre inc _ _ => .vmPtrIncDec pre inc (default) (default)
  | .call _ _ fnType g => .call (default) #[] fnType g
  | .builtin b args name fenvAccess => .builtin b (args.map (·.toAst {})) name fenvAccess
  | .vaArg _ => .vaArg (default)
  | .compoundLit name _ _ => .compoundLit name #[]
  | .stmtExpr .. => .stmtExpr #[] #[] none
  | .stmtExprValue e _ _ => e.toAstConst.node
  | .vaListCopy _ d => .compoundLit d.name #[]
  | .atomicLoad _ order buffer => .atomicLoad (default) order buffer
  | .atomicStore _ _ order buffer => .atomicStore (default) (default) order buffer
  | .atomicExchange _ _ order buffer => .atomicExchange (default) (default) order buffer
  | .atomicRMW op _ _ fetchOld order => .atomicRMW op (default) (default) fetchOld order
  | .atomicCompareExchange _ _ _ weak success failure buffer writeBack => .atomicCompareExchange (default) (default) (default) weak success failure buffer writeBack
  | .atomicFence order => .atomicFence order
  | .atomicSignalFence order => .atomicSignalFence order
end

end LeanCFrontend.TypedSource
