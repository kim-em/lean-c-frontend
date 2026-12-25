/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Basic
import LeanCFrontend.Emit.TypeNames

/-!
# Text dumps of an elaborated program

`summary` is the human-readable `--emit=summary`, which prints a type of
more than `TypeNames.limit` nodes by generated names (`docs/AST.md`,
*Generated type names*). `layout` is the
line-oriented `--emit=layout` that the layout and enum cross-checks read
(`tests/layout/crosscheck.py`); its format is documented in `docs/AST.md`.
-/

namespace LeanCFrontend.Elab

open LeanCFrontend.Ast

/-- A state holding a program's tables, for laying out and evaluating
(`typeLayout`, `evalArithV`) but not for printing types: unlike
`tablesState` it takes constant time, not time linear in the typedefs. -/
def layoutState (opts : Options) (p : Program) : State :=
  { target := opts.target, dialect := opts.dialect, opts, composites := p.composites,
    enums := p.enums }

/-- A state holding a program's tables, for printing types. -/
def tablesState (opts : Options) (p : Program) : State :=
  { layoutState opts p with
    adjustedNames := Id.run do
      let mut m := if opts.target.vaList == .sysvX86_64 then
        withAdjusted {} "__builtin_va_list" (.ofType (.array (.ofType (.composite 0)) (.fixed 1))) else {}
      -- Only typedefs of array and function type have an `adjustedKey`.
      for (n, t) in p.typedefs do
        if t.ty matches .array .. | .function _ then m := withAdjusted m n t
      return m }

def intKindSpelling : IntKind → String
  | .bool => "_Bool" | .char => "char" | .schar => "signed char" | .uchar => "unsigned char"
  | .short => "short" | .ushort => "unsigned short" | .int => "int" | .uint => "unsigned int"
  | .long => "long" | .ulong => "unsigned long" | .llong => "long long"
  | .ullong => "unsigned long long"
  | .int128 => "__int128" | .uint128 => "unsigned __int128"
  | .bits s w => s!"{if s then "" else "unsigned "}{w}-bit integer"

def linkageName : Linkage → String
  | .external => "external" | .internal => "internal" | .none => "none"

def statusName : DefStatus → String
  | .definition => "definition" | .declaration => "declaration" | .tentative => "tentative definition"

def funDefName : Ast.FunctionDef → String
  | .none => "no definition" | .external => "external definition"
  | .inlineOnly => "inline definition only" | .internal => "internal definition"

def arithOpName : ArithOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
  | .shl => "shl" | .shr => "shr" | .bitAnd => "and" | .bitXor => "xor" | .bitOr => "or"

def tlsModelName : TlsModel → String
  | .globalDynamic => "global-dynamic" | .localDynamic => "local-dynamic"
  | .initialExec => "initial-exec" | .localExec => "local-exec"

/-- A short description of an atomic operation node, for the summary. -/
def atomicOpName : ExprNode → Option String
  | .atomicLoad _ o _ => some s!"load {o.name}"
  | .atomicStore _ _ o _ => some s!"store {o.name}"
  | .atomicExchange _ _ o _ => some s!"exchange {o.name}"
  | .atomicRMW op _ _ old o =>
    let n := match op with
      | .arith a .. => arithOpName a
      | .nand .. => "nand"
      | .ptrAdd sz sub addr => s!"{if sub then "ptr-sub" else "ptr-add"} {sz}{if addr then " address" else ""}"
      | .intPtrAdd sz _ => s!"int-ptr-add {sz}"
    some s!"{if old then "fetch-" else ""}{n} {o.name}"
  | .atomicCompareExchange _ _ _ w s f _ _ =>
    some s!"compare-exchange{if w then "-weak" else ""} {s.name} {f.name}"
  | .atomicFence o => some s!"fence {o.name}"
  | .atomicSignalFence o => some s!"signal-fence {o.name}"
  | _ => none

/-- A short description of an `asm` statement, for the summary; it starts
with `asm`, which no atomic operation's name does. -/
def asmSummary (a : AsmInfo) : String :=
  let nm (n : Option String) := match n with | some n => s!"[{n}]" | none => ""
  let outs := a.outputs.toList.map fun o => nm o.name ++ o.constraint.renderOutput o.mode
  let ins := a.inputs.toList.map fun i => nm i.name ++ i.constraint.renderInput
  let lst (xs : List String) := if xs.isEmpty then "none" else " ".intercalate xs
  "asm" ++ (if a.basic then " basic" else "") ++ (if a.volatile then " volatile" else "") ++
    s!" {String.quote a.template}" ++
    (if a.basic then "" else
      s!"; outputs {lst outs}; inputs {lst ins}; clobbers {lst a.clobbers.toList}")

mutual
/-- The atomic operations of an expression, in evaluation-tree order, and
the `asm` statements of the statement expressions in it
(`asmSummary`). -/
partial def exprAtomics (acc : Array String) (e : Expr) : Array String :=
  let acc := match atomicOpName e.node with
    | some n => acc.push n
    | none => acc
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .atomicFence _
  | .atomicSignalFence _ | .sizeofType .. | .alignofType .. | .labelAddr .. => acc
  | .vlaSizeof _ x | .conv _ x _ _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x _ _ | .bitField x _ _
  | .complexPart _ x | .vaArg x | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ | .atomicLoad x _ _ => exprAtomics acc x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b .. | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _
  | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    exprAtomics (exprAtomics acc a) b
  | .cond c a b | .atomicCompareExchange c a b .. | .vmPtrAdd c a b _ | .vmPtrDiff c a b
  | .vmPtrCompoundAssign c a b _ =>
    exprAtomics (exprAtomics (exprAtomics acc c) a) b
  | .call f args _ _ => args.foldl exprAtomics (exprAtomics acc f)
  | .builtin _ args _ _ => args.foldl exprAtomics acc
  | .compoundLit _ steps => steps.foldl stepAtomics acc
  | .stmtExpr _ body v =>
    let acc := body.foldl stmtAtomics acc
    match v with
    | some x => exprAtomics acc x
    | none => acc

partial def stepAtomics (acc : Array String) : InitStep → Array String
  | .store _ v => exprAtomics acc v
  | _ => acc

partial def stmtAtomics (acc : Array String) : Stmt → Array String
  | .expr e => exprAtomics acc e
  | .init _ steps => steps.foldl stepAtomics acc
  | .block _ body => body.foldl stmtAtomics acc
  | .ite c t e => stmtAtomics (stmtAtomics (exprAtomics acc c) t) e
  | .while c b => stmtAtomics (exprAtomics acc c) b
  | .doWhile b c => exprAtomics (stmtAtomics acc b) c
  | .for c st b _ =>
    let acc := match c with | some x => exprAtomics acc x | none => acc
    let acc := match st with | some x => exprAtomics acc x | none => acc
    stmtAtomics acc b
  | .switch e b => stmtAtomics (exprAtomics acc e) b
  | .case _ _ s | .default s | .label _ s => stmtAtomics acc s
  | .ret (some e) | .computedGoto e => exprAtomics acc e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprAtomics acc e
  | .vlaExit _ j => stmtAtomics acc j
  | .asm a outs ins => ins.foldl exprAtomics (outs.foldl exprAtomics (acc.push (asmSummary a)))
  | .pragma p => acc.push s!"pragma {String.quote p.text}"
  | _ => acc
end

/-- The size of a flattened item, with the target's pointer size. -/
def dataItemSize (t : Target) : DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ | .float128 _ => 16
  | .addr .. | .labelAddr .. => t.pointer.size

/-- The symbol attributes `--emit=summary` shows, each after `", "`
(none: `""`, as `" none"` after "own attributes"). -/
def attrsSummary (a : SymbolAttrs) : String :=
  let parts := (if a.weak then ["weak"] else []) ++
    (match a.sectionName with | some n => [s!"section {n}"] | none => []) ++
    (match a.visibility with
     | some .hidden => ["hidden"] | some .protectedVis => ["protected"]
     | some .internalVis => ["internal"] | some .default => ["default visibility"] | none => []) ++
    (if a.used then ["used"] else [])
  if parts.isEmpty then " none" else String.join (parts.map (" " ++ ·))

/-! ## Generated type names in the summary

`showQualType` prints a type from its structure, by the typedef names it
was written with where it has them. A type it would print with more than
`TypeNames.limit` nodes (a typedef name counting as one) is printed by
generated names instead (#526: a chain of `__typeof__` declarations, each
type twice the one before as a tree, printed in full, had output
exponential in its length): the type, and each of its components of more
than `TypeNames.limit` nodes as a tree, by a name `__lcf_tK` (the `K`-th
such type the summary reaches), defined by a line `type __lcf_tK: ...`
after the listing; what such a name stands for is printed from its
structure, without typedef names, with the qualifiers of an array on its
elements, and its components of more than `TypeNames.limit` nodes by
name. Two types get the same name exactly when they print the same
(`TypeNames.peC`, with variable length array bounds as `*`, as the summary
prints them: `TypeNames.Mode.decls`), as `--emit=decls` names them
(`docs/AST.md`, *Generated type names*). A type `showQualType` prints with
at most `TypeNames.limit` nodes is printed by it, as before.

Two kinds of large type are told apart by their text and its key
(`TextKey`: the composites and enums of its tags, its `may_alias`
qualifiers), not by their hashes (`TypeNames.query`, which records every
node of the type, and `TypeNames.samePrint`): a type of the listing whose
components each print with at most `TypeNames.limit` nodes (a typedef name
of an array type counting as its dimensions too), one of them by a
typedef name, each a file-scope typedef of its type not beginning with
`__lcf_t`, is defined as `showQualType` prints it (`flatParts`: the
typedef names of a definition's own components are kept, and nothing of
it is walked below them; #526's names had made a definition with
thousands of parameters of a deep typedef walk the typedef's type for
each); and a type whose components each have at most `TypeNames.limit`
nodes as a tree (`partsSmall`) is printed in full, and its text and key
are its class (a prototype of 256000 callbacks was hashed node by node).
Neither text has a generated name in it, and only the first has typedef
names, so the two kinds and the types classed by hash (which have a
component by name) never print the same. -/

/-- `n` minus the number of array dimensions of `t`, or none when that is
`n` or more (`showQualType` walks them, `showQualType.elemQuals`, to print
a typedef name of an array type). -/
partial def arrayDimsFuel (t : CType) (n : Nat) : Option Nat :=
  match t with
  | .array e _ => if n == 0 then none else arrayDimsFuel e.ty (n - 1)
  | _ => some n

/-- The number of pointers from `q` down, at most `n`, that `showQualType`
prints as a bare `*`: unqualified pointers without a typedef name (which
`showSmall` and `flatWalk` prepend at once, not one at a time: a long
chain of them is not copied at each level, #616). -/
def ptrRun : QualType → Nat → Nat → Nat
  | .mk (.pointer p) qs none, n + 1, c =>
    if qs.const || qs.volatile || qs.restrict then c else ptrRun p n (c + 1)
  | _, _, c => c

/-- `q` below `n` pointers. -/
def dropPtrs : QualType → Nat → QualType
  | .mk (.pointer p) _ _, n + 1 => dropPtrs p n
  | q, _ => q

/-- `n` minus the nodes `showQualType` prints for `q`, or 0 when that is
`n` or more, without printing them: a typedef name counting as one (as
`showSmall` counts it), and with `dims` its array type's dimensions too
(as `flatWalk` does). At most `n` steps. -/
partial def countFuel (s : State) (q : QualType) (n : Nat) (dims : Bool) : Nat :=
  if n == 0 then 0 else
  match showQualType.shownName s q with
  | some _ => if dims then (arrayDimsFuel q.ty (n - 1)).getD 0 else n - 1
  | none =>
    match q.ty with
    | .pointer p | .array p _ => countFuel s p (n - 1) dims
    | .function f => Id.run do
      let mut k := countFuel s f.ret (n - 1) dims
      for x in f.params do
        if k == 0 then break
        k := countFuel s x k dims
      return k
    | .atomic b _ _ => countFuel s (.ofType b) (n - 1) dims
    | _ => n - 1

mutual
/-- `n` minus the number of nodes of the tree of `q` above its nodes with
a typedef name, these counting as one each, or `0` when that is `n` or
more: fewer than `showQualType` prints (`countFuel`), found without a
typedef name looked up or anything printed (`TypeNames.fuelC`). A type
for which it is `0` from `TypeNames.limit + 1` is large, and neither
`showSmall` nor `flatWalk` walks it: they would print as much of it as
the fuel allows, to discard it (#616: 1.6 s for the 32000 chained
function pointers of `typeof-pointer-chain`, 0.40 without). -/
def fuelW : QualType → Nat → Nat
  | _, 0 => 0
  | .mk _ _ (some _), n + 1 => n
  | .mk (.pointer p) _ none, n + 1 | .mk (.array p _) _ none, n + 1 => fuelW p n
  | .mk (.atomic b _ _) _ none, n + 1 => fuelWC b n
  | .mk (.function (.mk r ps _ _)) _ none, n + 1 => fuelWL ps (fuelW r n)
  | _, n + 1 => n
termination_by structural q => q
/-- `fuelW` of the type `t` without a typedef name. -/
def fuelWC : CType → Nat → Nat
  | _, 0 => 0
  | .pointer p, n + 1 | .array p _, n + 1 => fuelW p n
  | .atomic b _ _, n + 1 => fuelWC b n
  | .function (.mk r ps _ _), n + 1 => fuelWL ps (fuelW r n)
  | _, n + 1 => n
termination_by structural t => t
/-- `fuelW` of each type in turn. -/
def fuelWL : List QualType → Nat → Nat
  | _, 0 => 0
  | [], n => n
  | p :: ps, n => fuelWL ps (fuelW p n)
termination_by structural l => l
end

mutual
/-- `n` minus the number of nodes of the tree of `q` above its nodes of
types not pointers with a typedef name, these counting as one each, or
`0` when that is `n` or more: as many as `showQualType` prints (`countFuel`)
or more, found without a typedef name looked up or anything printed
(`TypeNames.fuelC`). A pointer type with a typedef name counts as `n`:
its count would need its name looked up, and its pointee's tree walked,
which no other walk of the type touches (#616: a count of the trees of
32000 pointers to block-scope typedefs of pointer types,
`block-statics`, took longer than printing them); with `peek`, as two
nodes when its pointee has a typedef name of a type not a pointer (a
parameter adjusted from a function typedef, `void (F *)`, whose
pointee `showQualType` prints). A type for which it is not `0` from
`TypeNames.limit + 1` is small (`summaryTypeSlow`; `fuelL` for `surelySmall`). -/
def fuelU : QualType → Nat → Bool → Nat
  | _, 0, _ => 0
  | .mk (.pointer p) _ none, n + 1, k => fuelU p n k
  | .mk (.pointer _) _ (some _), _ + 1, false => 0
  | .mk (.pointer (.mk (.pointer _) _ _)) _ (some _), _ + 1, true => 0
  | .mk (.pointer (.mk _ _ (some _))) _ (some _), n + 1, true => n - 1
  | .mk (.pointer _) _ (some _), _ + 1, true => 0
  | .mk _ _ (some _), n + 1, _ => n
  | .mk (.array p _) _ none, n + 1, k => fuelU p n k
  | .mk (.atomic b _ _) _ none, n + 1, k => fuelUC b n k
  | .mk (.function (.mk r ps _ _)) _ none, n + 1, k => fuelUL ps (fuelU r n k) k
  | _, n + 1, _ => n
termination_by structural q => q
/-- `fuelU` of the type `t` without a typedef name. -/
def fuelUC : CType → Nat → Bool → Nat
  | _, 0, _ => 0
  | .pointer p, n + 1, k | .array p _, n + 1, k => fuelU p n k
  | .atomic b _ _, n + 1, k => fuelUC b n k
  | .function (.mk r ps _ _), n + 1, k => fuelUL ps (fuelU r n k) k
  | _, n + 1, _ => n
termination_by structural t => t
/-- `fuelU` of each type in turn. -/
def fuelUL : List QualType → Nat → Bool → Nat
  | _, 0, _ => 0
  | [], n, _ => n
  | p :: ps, n, k => fuelUL ps (fuelU p n k) k
termination_by structural l => l
end

/-- Whether `fuelW` finds `q` large: more than `TypeNames.limit` nodes. -/
@[inline] def surelyLarge (q : QualType) : Bool := fuelW q (Emit.TypeNames.limit + 1) == 0

/-- The fuel `showSmall` returns when it gives up: more than it starts
with. -/
def showSmall.gaveUp : Nat := Emit.TypeNames.limit + 2

/-- What `showQualType` prints for `q` when it prints it by the typedef
name `nm` (`shownName`): one node. -/
@[inline] def namedText (q : QualType) (nm : String) : String :=
  let qs := showQualType.quals (q.quals.union (showQualType.elemQuals q))
  if qs.isEmpty then nm else qs ++ " " ++ nm

/-- `showQualType s q inner` and the fuel left (`go`) when it prints at
most `TypeNames.limit` nodes (a typedef name it prints counting as one),
and otherwise no fuel, or `gaveUp` (the count is then `countFuel`'s): the
printer's own walk (`showQualType.go`, which it
follows step for step), counting the nodes as it prints them, so that a
summary of small types walks each type once, as before names were
generated (#616: a count before the print made a second walk, which
looked up each typedef name twice). It stops when the count reaches
`TypeNames.limit + 1`: a bounded amount of work. -/
partial def showSmall (s : State) (q : QualType) (inner : String := "") : String × Nat :=
  go q inner false (Emit.TypeNames.limit + 1)
where
  /-- The text and the fuel left: `n` minus the nodes printed, or 0 (and
  some prefix of the text) when that is `n` or more, or `gaveUp` at a
  typedef name of an array type of 16 dimensions or more, whose
  qualifiers `showQualType` collects from each (`elemQuals`): a type it
  prints in full is walked once, but one that turns out too large would
  have had them walked for nothing at each of its typedef names. -/
  go (q : QualType) (inner : String) (innerIsPtr : Bool) (n : Nat) : String × Nat :=
    if n == 0 then ("", 0) else
    match showQualType.shownName s q with
    | some nm =>
      if q.ty matches .array .. && (arrayDimsFuel q.ty 16).isNone then ("", showSmall.gaveUp) else
      let qs := showQualType.quals (q.quals.union (showQualType.elemQuals q))
      (showQualType.withInner (if qs.isEmpty then nm else qs ++ " " ++ nm) inner, n - 1)
    | none =>
      -- (`q` has a typedef name only if it is a pointer, whose `elemQuals`
      -- are none.)
      let qs := showQualType.quals q.quals
      match q.ty with
      | .pointer p =>
        let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
        let c := ptrRun p (n - 1) 0
        go (dropPtrs p c) ("".pushn '*' c ++ star ++ inner) true (n - 1 - c)
      | .array e len =>
        let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
        let l := match len with
          | .fixed k => toString k | .incomplete => "" | .variable _ | .unspecified => "*"
        go e (i ++ "[" ++ l ++ "]") false (n - 1)
      | .function f =>
        -- (`showQualType` prints a qualified function type's unqualified
        -- type, `q.unqual`, which has no typedef name, as this node.)
        if !qs.isEmpty then
          let (b, k) := fn f "" false (n - 1)
          (showQualType.withInner (qs ++ " __typeof__(" ++ b ++ ")") inner, k)
        else fn f inner innerIsPtr (n - 1)
      | .atomic b _ _ =>
        let (x, k) := go (.ofType b) "" false (n - 1)
        let base := "_Atomic(" ++ x ++ ")"
        (showQualType.withInner (if qs.isEmpty then base else qs ++ " " ++ base) inner, k)
      | t =>
        (showQualType.withInner (if qs.isEmpty then showQualType.baseName s t
          else qs ++ " " ++ showQualType.baseName s t) inner, n - 1)
  /-- An unqualified function type's text around `inner`, with `n` the
  fuel left after its own node. -/
  fn (f : FunType) (inner : String) (innerIsPtr : Bool) (n : Nat) : String × Nat := Id.run do
    let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
    let mut k := n
    let mut ps := ""
    if f.prototyped then
      if f.params.isEmpty && !f.variadic then ps := "void" else
        for x in f.params do
          -- (Stopping at no fuel: a wide parameter list is not walked for
          -- each declaration of its type.)
          if k == 0 || k == showSmall.gaveUp then break
          -- (A parameter printed by a typedef name, as `go` prints it,
          -- without a pair returned: #616. The text of a parameter is not
          -- empty.)
          let t ← match (if x.written.isSome && !(x.ty matches .array ..) then
              showQualType.shownName s x else none) with
            | some nm =>
              k := k - 1
              pure (namedText x nm)
            | none =>
              let (t, k') := go x "" false k
              k := k'
              pure t
          ps := if ps.isEmpty then t else ps ++ ", " ++ t
        if f.variadic then ps := if ps.isEmpty then "..." else ps ++ ", ..."
    if k == 0 || k == showSmall.gaveUp then return ("", k)
    go f.ret (i ++ "(" ++ ps ++ ")") false k

/-- What the text of a type classed by its text (`flatParts`,
`partsSmall`) leaves out: the composites and enums of its tags (`struct S`
may be one of several, `struct <anonymous>` any of them), as `3 * id` and
`3 * id + 1` in the order of the walk, and its `may_alias` qualifiers,
which are not printed, as `3 * node + 2`; with whether a typedef name was
met, and the fuel of the walk computing it (`flatWalk`). Its text and its
key determine the type. -/
structure TextKey where
  fuel : Nat := 0
  node : Nat := 0
  ids : Array Nat := #[]
  named : Bool := false
  /-- Whether an array met has qualifiers, which `showQualType` does not
  print and `plainType` prints on its elements (not part of the key). -/
  arrayQuals : Bool := false

/-- A node met with `may_alias` or not. -/
@[inline] def TextKey.visit (k : TextKey) (mayAlias : Bool) : TextKey :=
  { k with node := k.node + 1, ids := if mayAlias then k.ids.push (3 * k.node + 2) else k.ids }

/-- A leaf type. -/
@[inline] def TextKey.leaf (k : TextKey) : CType → TextKey
  | .composite i => { k with ids := k.ids.push (3 * i) }
  | .enum i => { k with ids := k.ids.push (3 * i + 1) }
  | _ => k

/-- `k` after the `n` pointers from `q` down (`ptrRun`), each one node. -/
def visitPtrs : QualType → Nat → TextKey → TextKey
  | .mk (.pointer p) qs _, n + 1, k => visitPtrs p n { k.visit qs.mayAlias with fuel := k.fuel - 1 }
  | _, _, k => k

mutual
/-- `showQualType` printing `q` around `inner` (`showSmall.go`, step for
step), with `k.fuel` minus the nodes `showSmall` counts (a typedef name of
an array type counting as one and its dimensions) and the key of `q`'s
text (`TextKey`) added to `k`'s, in one walk; no fuel left (and some
prefix of the text) when that is not positive, or when `showQualType`
would print a typedef name that is not one of the file's (`tdefs`,
`Program.typedefs`) for this type, or that begins with `__lcf_t`, as the
summary's generated names do: the text would not determine the type. The
key is in the order of the walk, a function's parameters before its return
type, as the text has them. With `extra`, `q` is the element of an array
met with `may_alias` (`TypeNames.qv`); without a typedef name, the key is
`plainKey`'s, and the text `plainType`'s unless an array is qualified
(`TextKey.arrayQuals`). (One structure, updated in place.) -/
partial def flatWalk (s : State) (tdefs : Std.HashMap String CType) (q : QualType)
    (inner : String) (innerIsPtr : Bool) (k : TextKey) (extra : Bool) : String × TextKey :=
  if k.fuel == 0 then ("", k) else
  let m := q.quals.mayAlias || extra
  let k := { k.visit m with fuel := k.fuel - 1 }
  match showQualType.shownName s q with
  | some nm =>
    let ok := !nm.startsWith "__lcf_t" && match tdefs[nm]? with
      | some t => sameCType t q.ty
      | none => false
    -- (Its dimensions counted before its qualifiers are collected from
    -- them: at most `TypeNames.limit` of them.)
    match (if ok then arrayDimsFuel q.ty k.fuel else none) with
    | none => ("", { k with fuel := 0 })
    | some fuel =>
      let qs := showQualType.quals (q.quals.union (showQualType.elemQuals q))
      (showQualType.withInner (if qs.isEmpty then nm else qs ++ " " ++ nm) inner,
        { k with fuel, named := true })
  | none =>
    -- (As in `showSmall.go`.)
    let qs := showQualType.quals q.quals
    match q.ty with
    | .pointer p =>
      let star := if qs.isEmpty then "*" else "*" ++ qs ++ (if inner.isEmpty then "" else " ")
      let c := ptrRun p k.fuel 0
      flatWalk s tdefs (dropPtrs p c) ("".pushn '*' c ++ star ++ inner) true (visitPtrs p c k) false
    | .array e len =>
      let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
      let l := match len with
        | .fixed n => toString n | .incomplete => "" | .variable _ | .unspecified => "*"
      let k := if (showQualType.quals q.quals).isEmpty then k else { k with arrayQuals := true }
      flatWalk s tdefs e (i ++ "[" ++ l ++ "]") false k m
    | .function f =>
      if !qs.isEmpty then
        let (b, k) := flatFun s tdefs f "" false k
        (showQualType.withInner (qs ++ " __typeof__(" ++ b ++ ")") inner, k)
      else flatFun s tdefs f inner innerIsPtr k
    | .atomic b _ _ =>
      let (x, k) := flatWalk s tdefs (.ofType b) "" false k false
      let base := "_Atomic(" ++ x ++ ")"
      (showQualType.withInner (if qs.isEmpty then base else qs ++ " " ++ base) inner, k)
    | t =>
      (showQualType.withInner (if qs.isEmpty then showQualType.baseName s t
        else qs ++ " " ++ showQualType.baseName s t) inner, k.leaf t)

/-- `flatWalk` of an unqualified function type's components (after its
own node): its parameters, then its return type. With `reset`, each
component from the fuel `TypeNames.limit + 1` (`flatParts`), the return
type counted first (`countFuel`); none when one runs out of fuel. -/
partial def flatFun (s : State) (tdefs : Std.HashMap String CType) (f : FunType)
    (inner : String) (innerIsPtr : Bool) (k : TextKey) (reset : Bool := false) :
    String × TextKey := Id.run do
  let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
  -- (A return type too large rejects the type before its parameters are
  -- walked, each from its own fuel.)
  if reset && (surelyLarge f.ret || countFuel s f.ret (Emit.TypeNames.limit + 1) true == 0) then
    return ("", { k with fuel := 0 })
  let mut k := k
  let mut ps := ""
  if f.prototyped then
    if f.params.isEmpty && !f.variadic then ps := "void" else
      let mut first := true
      for x in f.params do
        -- (Stopping at no fuel: a wide parameter list is not walked for
        -- each declaration of its type.)
        if k.fuel == 0 then break
        if reset && surelyLarge x then
          k := { k with fuel := 0 }
          break
        let (t, k') := flatWalk s tdefs x "" false
          (if reset then { k with fuel := Emit.TypeNames.limit + 1 } else k) false
        k := k'
        ps := if first then t else ps ++ ", " ++ t
        first := false
      if f.variadic then ps := if first then "..." else ps ++ ", ..."
  if k.fuel == 0 then return ("", k)
  flatWalk s tdefs f.ret (i ++ "(" ++ ps ++ ")") false
    (if reset then { k with fuel := Emit.TypeNames.limit + 1 } else k) false
end

/-- For a type `showQualType` prints from its structure: whether each of
its components (those `showQualType` prints it from: the pointee, the
element type, the parameter and return types, the atomic type) prints
with at most `TypeNames.limit` nodes (`flatWalk`: a typedef name counting
as one, and the dimensions of its array type), each typedef name the
file's for its type; and if so `showQualType s q` and the key of its text,
which records whether one of them is a typedef name. At most
`TypeNames.limit + 1` steps per component, in the walk that prints it
(#616: a walk to decide and another to print each took as long as the
printing). -/
def flatParts (s : State) (tdefs : Std.HashMap String CType) (q : QualType) :
    Option (String × TextKey) :=
  let k : TextKey := ({} : TextKey).visit q.quals.mayAlias
  let fuel := Emit.TypeNames.limit + 1
  let qs := showQualType.quals
    (if q.written.isSome then q.quals.union (showQualType.elemQuals q) else q.quals)
  let (t, k) := match q.ty with
    | .pointer p =>
      if surelyLarge p then ("", k) else
      flatWalk s tdefs p (if qs.isEmpty then "*" else "*" ++ qs) true { k with fuel } false
    | .array e len =>
      if surelyLarge e then ("", k) else
      let l := match len with
        | .fixed n => toString n | .incomplete => "" | .variable _ | .unspecified => "*"
      let k := if (showQualType.quals q.quals).isEmpty then k else { k with arrayQuals := true }
      flatWalk s tdefs e ("[" ++ l ++ "]") false { k with fuel } q.quals.mayAlias
    | .function f =>
      if !qs.isEmpty then
        let (b, k) := flatFun s tdefs f "" false { k with fuel } true
        (qs ++ " __typeof__(" ++ b ++ ")", k)
      else flatFun s tdefs f "" false { k with fuel } true
    | .atomic b _ _ =>
      if surelyLarge (.ofType b) then ("", k) else
      let (x, k) := flatWalk s tdefs (.ofType b) "" false { k with fuel } false
      let base := "_Atomic(" ++ x ++ ")"
      (if qs.isEmpty then base else qs ++ " " ++ base, k)
    -- (Not printed: `largeType` prints a type without components by
    -- `namedType`.)
    | _ => ("", { k with fuel })
  if k.fuel == 0 then none else some (t, k)

/-- The key (`TextKey`) of the text `plainType` prints for the type `t`
met with the qualifiers `qs`: a walk of its structure, in the order of
`flatWalk`'s (a function's parameters before its return type). -/
partial def plainKey (t : CType) (qs : Quals) (k : TextKey) : TextKey :=
  let k := k.visit qs.mayAlias
  match t with
  | .pointer p => plainKey p.ty (Emit.TypeNames.qv p.quals {}) k
  | .array e _ => plainKey e.ty (Emit.TypeNames.qv e.quals qs) k
  | .function f =>
    let k := f.params.foldl (fun k x => plainKey x.ty (Emit.TypeNames.qv x.quals {}) k) k
    plainKey f.ret.ty (Emit.TypeNames.qv f.ret.quals {}) k
  | .atomic b _ _ => plainKey b {} k
  | t => k.leaf t

/-- Whether each component of a type (`TypeNames.kids`) has at most
`TypeNames.limit` nodes as a tree (`TypeNames.big`): at most
`TypeNames.limit + 1` steps per component. -/
def partsSmall : CType → Bool
  | .pointer p | .array p _ => !Emit.TypeNames.big p.ty
  | .function f => !Emit.TypeNames.big f.ret.ty && f.params.all fun x => !Emit.TypeNames.big x.ty
  | .atomic b _ _ => !Emit.TypeNames.big b
  | _ => true

/-- A type the summary has named, by number: met with its qualifiers
(`TypeNames.kids`), defined from its structure (`namedType`); or the text
of its definition, for the types classed by their text. -/
inductive SumRep where
  | struct (t : CType) (qs : Quals)
  | text (d : String)

/-- The summary's generated type names: the memos of `TypeNames.query` and
`TypeNames.samePrint`, and the types named, by number (from 1), with
their numbers by hash (the class of `TypeNames.Info`, `h1` and `h2`; two
types with the same hash that print differently get different numbers),
or by the text of their definition and its key (`TextKey`: `printed`, of
those defined with their typedef names, by `flatParts`, and `plain`, of
those printed in full, by `partsSmall`); and the file's typedefs
(`Program.typedefs`), by name in `tdefs`, which the first large type
builds (`largeType`: a summary of small types does not, #616). -/
structure SumNames where
  tmemo : Squash (Emit.TypeNames.Memo .decls) := default
  pmemo : Squash (Emit.TypeNames.PMemo true) := default
  tnums : Std.HashMap (UInt64 × UInt64) (Array Nat) := {}
  printed : Std.HashMap (String × Array Nat) Nat := {}
  plain : Std.HashMap (String × Array Nat) Nat := {}
  treps : Array SumRep := #[]
  typedefs : Array (String × QualType) := #[]
  tdefs : Option (Std.HashMap String CType) := none

abbrev SumM := StateM SumNames

/-- The type `t` met with the qualifiers `qs` (`TypeNames.kids`) in C
syntax around `inner`, as `showQualType` prints it but without typedef
names and with the qualifiers of an array on its elements: in full. -/
partial def plainType (s : State) (t : CType) (qs : Quals) (inner : String) (innerIsPtr : Bool) :
    String :=
  let withInner (base : String) : String := if inner.isEmpty then base else base ++ " " ++ inner
  let q := showQualType.quals qs
  match t with
  | .pointer p =>
    let star := if q.isEmpty then "*" else "*" ++ q ++ (if inner.isEmpty then "" else " ")
    plainType s p.ty (Emit.TypeNames.qv p.quals {}) (star ++ inner) true
  | .array e n =>
    let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
    let len := match n with
      | .fixed k => toString k | .incomplete => "" | .variable _ | .unspecified => "*"
    plainType s e.ty (Emit.TypeNames.qv e.quals qs) (i ++ "[" ++ len ++ "]") false
  | .function f =>
    if !q.isEmpty then withInner (q ++ " __typeof__(" ++ plainType s t {} "" false ++ ")") else
    let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
    let ps := if !f.prototyped then "" else
      if f.params.isEmpty && !f.variadic then "void" else
        ", ".intercalate (f.params.map (fun x => plainType s x.ty (Emit.TypeNames.qv x.quals {}) "" false) ++
          (if f.variadic then ["..."] else []))
    plainType s f.ret.ty (Emit.TypeNames.qv f.ret.quals {}) (i ++ "(" ++ ps ++ ")") false
  | .atomic b _ _ =>
    let base := "_Atomic(" ++ plainType s b {} "" false ++ ")"
    withInner (if q.isEmpty then base else q ++ " " ++ base)
  | t => withInner (if q.isEmpty then showQualType.baseName s t else q ++ " " ++ showQualType.baseName s t)

/-- The name of the class whose definition is the text `d` with the key
`key` (`TextKey.ids`), in the table `printed` (`flatParts`) or `plain`
(`partsSmall`): a new number if none has it. -/
def SumNames.nameOfText (d : String) (key : Array Nat) (printed : Bool) : SumM String := do
  let tbl ← modifyGet fun s =>
    if printed then (s.printed, { s with printed := {} }) else (s.plain, { s with plain := {} })
  let (tbl, k) ← match tbl[(d, key)]? with
    | some k => pure (tbl, k)
    | none => do
      let reps ← modifyGet fun s => (s.treps, { s with treps := #[] })
      let k := reps.size + 1
      modify fun s => { s with treps := reps.push (.text d) }
      pure (tbl.insert (d, key) k, k)
  modify fun s => if printed then { s with printed := tbl } else { s with plain := tbl }
  return s!"__lcf_t{k}"

/-- The generated name of the type `t` met with the qualifiers `qs`
(`TypeNames.kids`), if it has more than `TypeNames.limit` nodes as a
tree: by its text if its components are small (`partsSmall`), and
otherwise by its hash. -/
def SumNames.nameOf (s : State) (t : CType) (qs : Quals) : SumM (Option String) := do
  if t matches .function _ && partsSmall t then
    if !Emit.TypeNames.big t then return none
    return some (← SumNames.nameOfText (plainType s t qs "" false) (plainKey t qs {}).ids false)
  let S ← modifyGet fun s => (s.tmemo, { s with tmemo := default })
  let (S, i) := Emit.TypeNames.query S t qs
  modify fun s => { s with tmemo := S }
  let i := i.1
  if !i.named true then return none
  let hex := (i.h1, i.h2)
  let ks ← modifyGet fun s => (s.tnums.getD hex #[], s)
  for k in ks do
    if let some (SumRep.struct t' qs') ← modifyGet (fun s => (s.treps[k - 1]?, s)) then
      let P ← modifyGet fun s => (s.pmemo, { s with pmemo := default })
      let (P, r) := Emit.TypeNames.samePrint P t' qs' t qs
      modify fun s => { s with pmemo := P }
      if r.1 then return some s!"__lcf_t{k}"
  -- (Each table is taken out of the state before it is extended, so that
  -- it is not shared, and copied.)
  let (nums, reps) ← modifyGet fun s => ((s.tnums, s.treps), { s with tnums := {}, treps := #[] })
  let k := reps.size + 1
  modify fun s => { s with tnums := nums.insert hex (ks.push k), treps := reps.push (.struct t qs) }
  return some s!"__lcf_t{k}"

/-- The type `t` met with the qualifiers `qs` (`TypeNames.kids`) in C
syntax around `inner`, as `showQualType` prints it but without typedef
names and with the qualifiers of an array on its elements, and with each
part of more than `TypeNames.limit` nodes as a tree printed by its
generated name (`SumNames.nameOf`); `t` itself from its structure when
`root` (the type a name stands for). Below a part of at most that many
nodes (`small`), nothing is named (`plainType`). -/
partial def namedType (s : State) (t : CType) (qs : Quals) (inner : String) (innerIsPtr : Bool)
    (root small : Bool) : SumM String := do
  let withInner (base : String) : String := if inner.isEmpty then base else base ++ " " ++ inner
  let small ← if root || small then pure small else do
    match ← SumNames.nameOf s t qs with
    | some n => return withInner n
    | none => pure true
  if small then return plainType s t qs inner innerIsPtr
  let q := showQualType.quals qs
  match t with
  | .pointer p =>
    let star := if q.isEmpty then "*" else "*" ++ q ++ (if inner.isEmpty then "" else " ")
    namedType s p.ty (Emit.TypeNames.qv p.quals {}) (star ++ inner) true false false
  | .array e n =>
    let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
    let len := match n with
      | .fixed k => toString k | .incomplete => "" | .variable _ | .unspecified => "*"
    namedType s e.ty (Emit.TypeNames.qv e.quals qs) (i ++ "[" ++ len ++ "]") false false false
  | .function f =>
    if !q.isEmpty then
      return withInner (q ++ " __typeof__(" ++ (← namedType s t {} "" false false false) ++ ")")
    let i := if innerIsPtr then "(" ++ inner ++ ")" else inner
    let ps ← if !f.prototyped then pure "" else
      if f.params.isEmpty && !f.variadic then pure "void" else do
        let ps ← f.params.mapM fun x => namedType s x.ty (Emit.TypeNames.qv x.quals {}) "" false false false
        pure (", ".intercalate (ps ++ (if f.variadic then ["..."] else [])))
    namedType s f.ret.ty (Emit.TypeNames.qv f.ret.quals {}) (i ++ "(" ++ ps ++ ")") false false false
  | .atomic b _ _ =>
    let base := "_Atomic(" ++ (← namedType s b {} "" false false false) ++ ")"
    return withInner (if q.isEmpty then base else q ++ " " ++ base)
  | t => return withInner (if q.isEmpty then showQualType.baseName s t else q ++ " " ++ showQualType.baseName s t)

/-- A type `showQualType` would print with more than `TypeNames.limit`
nodes, as the summary prints it: by its generated names, by its text with
its typedef names (`flatParts`), or by `namedType`. -/
def largeType (s : State) (q : QualType) : SumM String := do
    let tdefs ← modifyGet fun st => match st.tdefs with
      | some m => (m, st)
      | none =>
        let m := st.typedefs.foldl (fun m (n, t) => m.insert n t.ty) {}
        (m, { st with tdefs := some m })
    match flatParts s tdefs q with
    | some (t, k) =>
      if k.named then SumNames.nameOfText t k.ids true
      -- (Its parts print with their structure, so each has at most
      -- `TypeNames.limit` nodes as a tree: `partsSmall`.)
      -- (`k` is then `plainKey`'s, and `t` `plainType`'s unless an array
      -- is qualified.)
      else if q.ty matches .function _ then
        SumNames.nameOfText
          (if k.arrayQuals then plainType s q.ty (Emit.TypeNames.qv q.quals {}) "" false else t)
          k.ids false
      else namedType s q.ty (Emit.TypeNames.qv q.quals {}) "" false false false
    | none => namedType s q.ty (Emit.TypeNames.qv q.quals {}) "" false false false

mutual
/-- `fuelU q n false`, but, with `look`, a pointer type with a typedef
name that `showQualType` prints by that name (`shownName`) counting as
one node: `look` is set below a function type, at its return and
parameter types. -/
def fuelL (s : State) : QualType → Nat → Bool → Nat
  | _, 0, _ => 0
  | .mk (.pointer p) _ none, n + 1, k => fuelL s p n k
  | q@(.mk (.pointer p) _ (some nm)), n + 1, k =>
    -- (`shownName`, without its lookup of the typedef in scope when there
    -- is none, as in the summary's state.)
    if !k then 0
    else if s.ordinary.isEmpty then (if adjustedHas s.adjustedNames nm p.ty then 0 else n)
    else if (showQualType.shownName s q).isSome then n else 0
  | .mk _ _ (some _), n + 1, _ => n
  | .mk (.array p _) _ none, n + 1, k => fuelL s p n k
  | .mk (.atomic b _ _) _ none, n + 1, k => fuelLC s b n k
  | .mk (.function (.mk r ps _ _)) _ none, n + 1, _ => fuelLL s ps (fuelL s r n true)
  | _, n + 1, _ => n
termination_by structural q => q
/-- `fuelL` of the type `t` without a typedef name. -/
def fuelLC (s : State) : CType → Nat → Bool → Nat
  | _, 0, _ => 0
  | .pointer p, n + 1, k | .array p _, n + 1, k => fuelL s p n k
  | .atomic b _ _, n + 1, k => fuelLC s b n k
  | .function (.mk r ps _ _), n + 1, _ => fuelLL s ps (fuelL s r n true)
  | _, n + 1, _ => n
termination_by structural t => t
/-- `fuelL` of each parameter type in turn, with `look`. -/
def fuelLL (s : State) : List QualType → Nat → Nat
  | _, 0 => 0
  | [], n => n
  | p :: ps, n => fuelLL s ps (fuelL s p n true)
termination_by structural l => l
end

/-- Whether `showQualType` prints `q` with at most `TypeNames.limit`
nodes, decided in at most 17 steps: a type printed by a typedef name not
of a pointer type (`shownName`), or of at most 16 nodes by `fuelL`
(which, unlike a count of the tree, stops at typedef names, as
`showQualType` does, looking up only those of pointer types below a
function type: #616, the 256000 pointers to functions of a parameter of
a typedef of a pointer type of `callback-globals` took 110M more
instructions through `showSmall`). -/
@[inline] def surelySmall (s : State) (q : QualType) : Bool :=
  match q.ty with
  | .pointer _ => q.written.isNone && fuelL s q 17 false != 0
  | .array .. | .function _ | .atomic .. => q.written.isSome || fuelL s q 17 false != 0
  | _ => true

/-- What `showQualType` prints for `c` unqualified pointers without a
typedef name (`ptrRun`) down to `q`, printed by the typedef name `nm`:
`c + 1` nodes, at most `TypeNames.limit`. (#616: the 32000 pointers to
block-scope typedefs of pointer types of `block-statics` were not small
by `surelySmall`, and `showSmall`, which counts as it prints, took 13%
longer than `showQualType`.) -/
@[inline] def namedTextUnder (q : QualType) (c : Nat) (nm : String) : String :=
  if c == 0 then namedText q nm else namedText q nm ++ " " ++ "".pushn '*' c

/-- A type as the summary prints it: by `showQualType` (`showSmall`, in
the same walk that counts its nodes),
unless that would print more than `TypeNames.limit` nodes, and otherwise
by its generated names (`largeType`); with the summary's names. -/
def summaryTypeSlow (s : State) (q : QualType) (n : SumNames) : String × SumNames :=
  if surelyLarge q then (largeType s q).run n else
  -- (#616: the prototypes of `function-typedefs` and `wide-prototypes`,
  -- of parameters of function typedefs, are small by `fuelU`, and
  -- `showSmall` takes 9% longer than `showQualType`.)
  if fuelU q (Emit.TypeNames.limit + 1) true != 0 then (showQualType s q, n) else
  let (t, k) := showSmall s q
  if k == showSmall.gaveUp then
    if countFuel s q (Emit.TypeNames.limit + 1) false == 0 then (largeType s q).run n
    else (showQualType s q, n)
  else if k == 0 then (largeType s q).run n
  else (t, n)

/-- `sumtype t ← s q n` sets the variable `t` to the type `q` as the
summary prints it: by `showQualType` when it surely prints at most
`TypeNames.limit` nodes (`surelySmall`), or as unqualified pointers to a
typedef name of a pointer type (`namedTextUnder`), as before names were
generated, and otherwise by
`summaryTypeSlow`, which updates the summary's names `n`. (A `doElem`
that assigns `t` and `n`, without returning them, so that these types
take no more than `showQualType` does: #616, a pair of the text and the
names returned for each type, and a count of its nodes before it was
printed, took 17M more instructions for the 128000 members of
`shared-types`.) `summary` makes what comes before a type on its line
before it prints the type, then the rest of the line onto it, and
appends the line to its output after, as before the names: a line made
after its type was printed took 14% more time for the 160000 pointer
objects of `pointer-cond-inits`, one appended in parts 7% more for
`callback-globals`, and one made of a separate tail 7% more for the
128000 members of `shared-types`, in as many instructions. -/
syntax "sumtype " ident " ← " term:max term:max ident : doElem

macro_rules
  | `(doElem| sumtype $t:ident ← $s $q $n:ident) =>
    `(doElem| if surelySmall $s $q then $t:ident := showQualType $s $q else do
        let c := ptrRun $q (Emit.TypeNames.limit - 1) 0
        let r := dropPtrs $q c
        match (if r.written.isSome then showQualType.shownName $s r else none) with
        | some nm => $t:ident := namedTextUnder r c nm
        | none =>
          let (t', n') := summaryTypeSlow $s $q $n
          $t:ident := t'
          $n:ident := n')

/-- The definitions of the generated type names the summary used
(`sumtype`), `type __lcf_tK: ...` in the order of `K`, with those of
the names they use in turn. -/
partial def summaryTypeDefs (s : State) : SumM String := do
  let mut out := ""
  let mut k := 0
  while true do
    let some r ← modifyGet (fun st => (st.treps[k]?, st)) | break
    k := k + 1
    let d ← match r with
      | .struct t qs => namedType s t qs "" false true false
      | .text d => pure d
    out := out ++ s!"type __lcf_t{k}: {d}\n"
  return out

def summary (opts : Options) (file : String) (ndecls : Nat) (p : Program) : String := Id.run do
  let s := tablesState opts p
  -- (The generated names, through every type printed: `sumtype`.)
  let mut names : SumNames := { typedefs := p.typedefs }
  let mut out := s!"translation unit {file}: {ndecls} external declarations\n"
  -- Entry 0 is `__builtin_va_list`'s structure.
  for h : i in [1:p.composites.size] do
    let c := p.composites[i]
    let kw := if c.isUnion then "union" else "struct"
    if !c.complete then
      out := out ++ s!"composite #{i} {kw} {c.tag.getD "<anonymous>"}: incomplete\n"
      continue
    out := out ++ s!"composite #{i} {kw} {c.tag.getD "<anonymous>"}: size {c.size}, align {c.align}" ++
      (if c.packed then ", packed" else "") ++ (if c.transparentUnion then ", transparent" else "") ++
        (if c.mayAlias then ", may_alias" else "") ++ (if c.hasFlexibleArray then ", flexible array member" else "") ++ "\n"
    for m in c.members do
      let n := m.name.getD "<anonymous>"
      let pre := s!"  {n}: "
      let mut t := ""
      sumtype t ← s m.type names
      match m.bitField with
      | some b =>
        out := out ++ s!"{pre}{t} : {b.width} at byte {m.offset} (unit {b.unitOffset}+{b.unitSize}, bit {b.bitPos})\n"
      | none => out := out ++ s!"{pre}{t} at byte {m.offset}\n"
  for h : i in [0:p.enums.size] do
    let e := p.enums[i]
    out := out ++ s!"enum #{i} {e.tag.getD "<anonymous>"}: " ++
      (if e.complete then s!"compatible type {intKindSpelling e.compatible}" else "incomplete") ++
      (if e.fixedUnderlying then " (fixed)" else "") ++ "\n"
    for (n, v) in e.enumerators do out := out ++ s!"  {n} = {v}\n"
  let objectLine (head : String) (g : GlobalVar) : String :=
    s!"{head}, {linkageName g.linkage} linkage, {statusName g.status}, align {g.align}" ++
      (if g.symbol != g.name then s!", symbol {g.symbol}" else "") ++
      (if g.readOnly then ", read-only" else "") ++
      (if g.threadLocal then ", thread-local" else "") ++
      (if g.common then ", common" else "") ++
      (if g.nocommon then ", nocommon" else "") ++
      (match g.tlsModel with | some m => s!", tls model {tlsModelName m}" | none => "") ++
      (if g.attrs.weak then ", weak" else "") ++
      (match g.init with
       | some gi => if gi.flexCount == 0 then "" else
         s!", flexible array member of {gi.flexCount} element{if gi.flexCount == 1 then "" else "s"}, extent {gi.flat.foldl (fun n it => n + dataItemSize opts.target it) 0}"
       | none => "") ++
      (match g.ownAttrs with | some a => s!", own attributes{attrsSummary a}" | none => "") ++ "\n"
  for g in p.globals do
    let pre := s!"object {g.name}: "
    let mut t := ""
    sumtype t ← s g.type names
    out := out ++ objectLine (pre ++ t) g
    if let some gi := g.init then
      out := out ++ "  data:" ++ String.join (gi.flat.toList.map fun
        | .zeros n => s!" zeros {n}"
        | .int w v => s!" int{w} {v}"
        | .float32 b => s!" f32 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        | .float64 b => s!" f64 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        | .float80 b => s!" f80 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        | .float128 b => s!" f128 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
        | .addr sym o => s!" addr {sym}{if o < 0 then toString o else "+" ++ toString o}"
        | .labelAddr f l => s!" label {f}:&&{l}") ++ "\n"
  for st in p.strings do
    let q : QualType := .ofType (.int st.elem)
    let pre := s!"string {st.symbol}: {st.units.size} units of "
    let mut t := ""
    sumtype t ← s q names
    out := out ++ (pre ++ t ++ (if st.func then " (__func__)" else "") ++ "\n")
  let functionType (f : FunctionDecl) : QualType :=
    .mk (.function f.type) { const := f.typeQuals.const, volatile := f.typeQuals.volatile } none
  let functionLine (head : String) (f : FunctionDecl) : String :=
    s!"{head}, {linkageName f.linkage} linkage, {funDefName f.definition}" ++
      (if f.isInline then ", inline" else "") ++ (if f.noreturn then ", noreturn" else "") ++
      (if f.symbol != f.name then s!", symbol {f.symbol}" else "") ++
      (match f.align with | some a => s!", align {a}" | none => "") ++
      (if f.attrs.weak then ", weak" else "") ++
      (match f.ownAttrs with | some a => s!", own attributes{attrsSummary a}" | none => "") ++ "\n"
  for f in p.functions do
    let pre := s!"function {f.name}: "
    let q := functionType f
    let mut t := ""
    sumtype t ← s q names
    out := out ++ functionLine (pre ++ t) f
    if let some b := f.body then
      let all := stmtAtomics #[] b.body
      let ops := all.filter fun a => !a.startsWith "asm" && !a.startsWith "pragma "
      if !ops.isEmpty then out := out ++ "  atomic operations: " ++ ", ".intercalate ops.toList ++ "\n"
      -- (Through a memo of the types found not variably modified: the
      -- parameters may share a deep type, #206.)
      let (vmps, _) := b.params.foldl (fun (acc : Array Param × TypeMemo.Cache TypeMemo.vmDag) q =>
        let r := TypeMemo.ask TypeMemo.vmDag acc.2 q.var.type.ty
        ((if !r.1.1 && q.var.type.ty.isVM then acc.1.push q else acc.1), r.1.2))
        (#[], TypeMemo.Cache.empty _)
      if !vmps.isEmpty then
        let mut parts : Array String := #[]
        for q in vmps do
          -- (`t`, the function's type before.)
          sumtype t ← s q.var.type names
          parts := parts.push s!"{q.var.name}: {t}"
        out := out ++ "  variably modified parameters: " ++ ", ".intercalate parts.toList ++ "\n"
      let vlas := b.locals.filter (·.type.ty.isVLA)
      if !vlas.isEmpty then
        let mut parts : Array String := #[]
        for v in vlas do
          sumtype t ← s v.type names
          parts := parts.push s!"{v.name}: {t}"
        out := out ++ "  variable length arrays: " ++ ", ".intercalate parts.toList ++ "\n"
      let regs := b.locals.filterMap fun v => v.asmRegister.map (v, ·)
      if !regs.isEmpty then
        let mut parts : Array String := #[]
        for (v, r) in regs do
          sumtype t ← s v.type names
          parts := parts.push s!"{v.name}: {t} in {r}"
        out := out ++ "  register variables: " ++ ", ".intercalate parts.toList ++ "\n"
      for a in all.filter fun a => a.startsWith "asm" || a.startsWith "pragma " do
        out := out ++ "  " ++ a ++ "\n"
  for g in p.sharedGlobals do
    let pre := s!"shared object {g.name}: "
    let mut t := ""
    sumtype t ← s g.type names
    out := out ++ objectLine (pre ++ t) g
  for f in p.sharedFunctions do
    let pre := s!"shared function {f.name}: "
    let q := functionType f
    let mut t := ""
    sumtype t ← s q names
    out := out ++ functionLine (pre ++ t) f
  for a in p.fileAsms do out := out ++ s!"file-scope asm {String.quote a.template}\n"
  for pr in p.pragmas do out := out ++ s!"file-scope pragma {String.quote pr.text}\n"
  return out ++ Id.run ((summaryTypeDefs s).run' names)

/-- A member path of a composite, for `offsetof`. -/
inductive PathFact where
  /-- An ordinary member at a byte offset, with its size (none for a
  flexible array member). -/
  | ordinary (offset : Nat) (size : Option Nat)
  /-- A bit-field: its first bit, width and signedness, and its storage
  unit (byte offset and size), all from the start of the outer object;
  `inUnion` when some composite on the path is a union, where members
  share storage. -/
  | bitField (bit width : Nat) (signed : Bool) (unitOffset unitSize : Nat) (inUnion : Bool)

/-- Member paths of a composite for `offsetof`: named members, and the
members of anonymous members and of untagged nested composites. -/
partial def memberPaths (st : State) (p : Program) (id : CompositeId) (prefix_ : String) (base : Nat)
    (inUnion : Bool := false) : Array (String × PathFact) := Id.run do
  let c := p.composites[id]!
  let inUnion := inUnion || c.isUnion
  let mut out := #[]
  for m in c.members do
    match m.name, m.bitField with
    | some n, some b =>
      out := out.push (prefix_ ++ n, .bitField (8 * (base + b.unitOffset) + b.bitPos) b.width
        b.signed (base + b.unitOffset) b.unitSize inUnion)
    | some n, none =>
      out := out.push (prefix_ ++ n, .ordinary (base + m.offset) ((typeLayout st m.type.ty).map (·.size)))
      if let .composite cid := m.type.ty then
        if (p.composites[cid]!).tag.isNone then
          out := out ++ memberPaths st p cid (prefix_ ++ n ++ ".") (base + m.offset) inUnion
    | none, none =>
      if let .composite cid := m.type.ty then
        out := out ++ memberPaths st p cid prefix_ (base + m.offset) inUnion
    | none, some _ => pure ()
  return out

/-- The untagged composites that a file-scope typedef or object reaches
through pointers, arrays and atomic types, each with a GNU C type that denotes it
(`__typeof__(...)`, without spaces), and the alignment of an aligned
typedef (`Quals.align`) that the type has in GCC: 0 when it is reached
without one. A root without one is preferred: GCC's type of the comma
keeps an aligned typedef's alignment, and no expression drops it. -/
partial def untaggedRoots (p : Program) : Array (CompositeId × String × Nat) := Id.run do
  let mut out : Array (CompositeId × String × Nat) := #[]
  let mut seen : Std.HashSet CompositeId := {}
  let roots := p.typedefs.map (fun (n, t) => (t, s!"(*({n}*)0)")) ++
    p.globals.map (fun g => (g.type, g.name))
  for aligned in [false, true] do
    for (t, e) in roots do
      let mut t := t
      let mut e := e
      for _ in [0:8] do
        match t.ty with
        | .pointer q => t := q; e := s!"(*{e})"
        | .array q _ => t := q; e := s!"({e})[0]"
        -- An atomic structure (`atomic_flag`): the comma below gives the
        -- non-atomic version, of the same layout.
        | .atomic b _ _ => t := .ofType b
        | .composite id =>
          let c := p.composites[id]!
          if c.tag.isNone && c.complete && !seen.contains id && (t.quals.align != 0) == aligned then
            seen := seen.insert id
            -- The comma drops qualifiers, so the probes can assign members.
            out := out.push (id, s!"__typeof__((0,{e}))", t.quals.align)
          break
        | _ => break
  return out

def layout (opts : Options) (p : Program) : String := Id.run do
  let t := opts.target
  let st := tablesState opts p
  let mut out := ""
  let mut comps : Array (CompositeId × String × Nat) := #[]
  for h : i in [1:p.composites.size] do
    let c := p.composites[i]
    let some tag := c.tag | continue
    if !c.complete || !c.fileScope then continue
    comps := comps.push (i, s!"{if c.isUnion then "union" else "struct"} {tag}", 0)
  for (i, e, al) in untaggedRoots p do comps := comps.push (i, s!"type {e}", al)
  for (i, ty, al) in comps do
    let c := p.composites[i]!
    let alias := if al == 0 then "" else s!" alias {al}"
    out := out ++ s!"composite {ty} size {c.size} align {c.align}{alias}{if c.transparentUnion then " transparent" else ""}\n"
    for (path, fact) in memberPaths st p i "" 0 do
      match fact with
      | .ordinary off sz =>
        let size := match sz with | some n => toString n | none => "flexible"
        out := out ++ s!"member {ty} {path} offset {off} size {size}\n"
      | .bitField bit w sg uo us inUnion =>
        out := out ++ s!"bitfield {ty} {path} bit {bit} width {w} signed {if sg then 1 else 0}" ++
          s!" unit {uo} {us} inunion {if inUnion then 1 else 0}\n"
  for e in p.enums do
    let some tag := e.tag | continue
    if !e.complete || !e.fileScope then continue
    let size := (t.intLayout e.compatible).size
    out := out ++ s!"enum {tag} size {size} compatible {intKindSpelling e.compatible}\n"
  for e in p.enums do
    if !e.complete || !e.fileScope then continue
    let ct := if e.constantsHaveEnumType then intKindSpelling e.compatible else "int"
    for (n, v) in e.enumerators do
      out := out ++ s!"enumerator {n} value {v} type {ct}\n"
  -- Complete types declared outside file scope in a parameter list (not in
  -- a function body), which a program at file scope cannot name: listed
  -- for the inventory only.
  for h : i in [1:p.composites.size] do
    let c := p.composites[i]
    let some tag := c.tag | continue
    if c.complete && !c.fileScope && !c.inFunction then
      out := out ++ s!"scoped composite {if c.isUnion then "union" else "struct"} {tag}\n"
  for e in p.enums do
    if !e.complete || e.fileScope || e.inFunction then continue
    if let some tag := e.tag then out := out ++ s!"scoped enum {tag}\n"
    for (n, _) in e.enumerators do out := out ++ s!"scoped enumerator {n}\n"
  return out

/-- The bits of an explicitly initialised object of type `t` that C
specifies (one mask byte per object byte): those of its named members and
elements. Padding, unnamed bit-fields, the bits of a bit-field's storage
unit outside the field, and the bytes of a union outside its initialised
member are left out (C11 6.2.6.1p6–7, 6.7.9p9). -/
partial def definedMask (s : State) (t : QualType) (si : StaticInit) (size? : Option Nat := none) :
    Array Nat := Id.run do
  let size := size?.getD (((typeLayout s t.ty).map (·.size)).getD 0)
  return go t 0 si (Array.replicate size 0)
where
  setBits (m : Array Nat) (bit width : Nat) : Array Nat := Id.run do
    let mut m := m
    for b in [bit:bit + width] do
      m := m.modify (b / 8) (· ||| 2 ^ (b % 8))
    return m
  go (t : QualType) (off : Nat) (si : StaticInit) (m : Array Nat) : Array Nat := Id.run do
    match t.ty with
    | .array e (.fixed n) =>
      let es := ((typeLayout s e.ty).map (·.size)).getD 0
      let elems : Array StaticInit := match si with
        | .array xs => xs
        | _ => #[]
      let mut m := m
      for k in [0:n] do
        m := go e (off + k * es) (elems[k]?.getD .zero) m
      return m
    | .array e .incomplete =>
      -- An initialised flexible array member (#214): its elements.
      let n := match si with
        | .array xs => xs.size
        | .string us => us.size
        | _ => 0
      go (.mk (.array e (.fixed n)) t.quals none) off si m
    | .composite c =>
      let some comp := s.composites[c]? | return m
      let mut m := m
      if comp.isUnion then
        -- The initialised member, or the first named one (6.7.9p10).
        let (i, sub) := match si with
          | .union i x => (i, x)
          | _ => ((comp.members.findIdx? fun (x : Ast.Member) => x.name.isSome).getD 0, .zero)
        if let some mem := comp.members[i]? then
          m := member mem off sub m
        return m
      let subs : Array StaticInit := match si with
        | .struct xs => xs
        | _ => #[]
      for h : i in [0:comp.members.size] do
        let mem := comp.members[i]
        if mem.name.isNone && mem.bitField.isSome then continue
        m := member mem off (subs[i]?.getD .zero) m
      return m
    | _ =>
      let size := ((typeLayout s t.ty).map (·.size)).getD 0
      return setBits m (8 * off) (8 * size)
  member (mem : Ast.Member) (off : Nat) (sub : StaticInit) (m : Array Nat) : Array Nat :=
    match mem.bitField with
    | some bf => setBits m (8 * (off + bf.unitOffset) + bf.bitPos) bf.width
    | none => go mem.type (off + mem.offset) sub m

/-- The largest initialized object whose defined-bit mask `--emit=data`
prints (one mask byte per object byte, two hexadecimal digits each): 2^24
bytes, the bound on the elements of an initialized array
(`maxInitElements`). -/
def maxDataMaskBytes : Nat := 2 ^ 24

/-- The static data of every defined object, one block per object:
`object SYMBOL SIZE SECTION-KIND`, then one line per flattened item
(`zeros N`, `int W V`, `f32 BITS`, `f64 BITS`, `addr SYMBOL OFFSET`) and,
for an explicitly initialised object, `defined MASK` (`definedMask`, in
hexadecimal); and each string literal as `string SYMBOL ELEMSIZE` with its
code units. A tentative definition is zero (`zero`, with no items, when it
is writable); a common symbol is `common`, followed by its alignment. An
explicitly initialized object of more than `maxDataMaskBytes` bytes is an
error, at the object's position (#262). -/
def staticData (opts : Options) (p : Program) : Except (String × SrcPos) String := do
  let s := tablesState opts p
  let mut out := ""
  for g in p.globals do
    -- An object whose flexible array member is initialised extends past
    -- its type's size (#214): its flattened data's extent.
    let ext : Option Nat := g.init.bind fun gi =>
      if gi.flexCount == 0 then none else some (gi.flat.foldl (fun n it => n + dataItemSize opts.target it) 0)
    let size := ext.getD (((typeLayout s g.type.ty).map (·.size)).getD 0)
    let kind := if g.status == .declaration then "undefined"
      else if g.common then "common"
      else if g.threadLocal then (if g.init.isNone then "tls-zero" else "tls-data")
      else if g.readOnly then "rodata" else if g.init.isNone then "zero" else "data"
    -- A `const` object with a `volatile` part is kept in writable data,
    -- which GCC 15 (unlike GCC 11) does not do; the cross-check needs to know.
    let cv := (kind == "data" || kind == "zero") && isConstObject g.type && hasVolatilePart s g.type
    out := out ++ s!"object {g.symbol} {size} {kind}{if cv then " const-volatile" else ""}" ++
      (if g.common then s!" {g.align}" else "") ++ "\n"
    if let some gi := g.init then
      for it in gi.flat do
        out := out ++ (match it with
          | .zeros n => s!"  zeros {n}"
          | .int w v => s!"  int {w} {v}"
          | .float32 b => s!"  f32 {b.toNat}"
          | .float64 b => s!"  f64 {b.toNat}"
          | .float80 b => s!"  f80 {b.toNat}"
          | .float128 b => s!"  f128 {b.toNat}"
          | .addr sym o => s!"  addr {sym} {o}"
          | .labelAddr f l => s!"  label {f} {l}") ++ "\n"
      let hex (b : Nat) : String :=
        let d (k : Nat) := "0123456789abcdef".get ⟨k⟩
        String.mk [d (b / 16), d (b % 16)]
      -- The mask has one byte per byte of the object (#262): refused past
      -- `maxDataMaskBytes`, rather than built (2^62 bytes overflowed the
      -- runtime's allocation).
      if size > maxDataMaskBytes then
        throw (s!"object {g.symbol}: the defined-bit mask of an initialized object of more than {maxDataMaskBytes} bytes ({size}) is not supported", g.loc)
      out := out ++ "  defined " ++ String.join ((definedMask s g.type gi.typed ext).toList.map hex) ++ "\n"
    else if kind == "rodata" then
      out := out ++ s!"  zeros {size}\n"
  for st in p.strings do
    let es := (opts.target.intLayout st.elem).size
    out := out ++ s!"string {st.symbol} {es}" ++ String.join (st.units.toList.map (s!" {·}")) ++ "\n"
  return out

end LeanCFrontend.Elab
