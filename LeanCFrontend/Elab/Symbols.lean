/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Basic

/-!
# Final symbol names

During elaboration a reference to an object or function with a
declaration (`VarRef.global`) names it by a stable key, `linkKey`, rather
than by its symbol: a later declaration can still give it an assembler
name (`extern int g; int *p = &g; extern int g __asm__("h");` refers to
`h`, as in GCC). At the end of the translation unit every key is replaced
by the final symbol.

Generated symbols (string literals, compound literals and lifted block-scope
objects) contain a `.`, which no C identifier does, but an assembler name
can; one that collides with a user symbol is renamed then, in either source
order.
-/

namespace LeanCFrontend.Elab

open Ast

namespace Symbols

/-- How references are renamed: `sym` gives the final symbol of a symbol or
key, and `retarget` the replacement of a reference (of the given type) to a
key whose entity is not the symbol's owner: one that names the owner's
symbol and the entity's name. -/
structure Renaming where
  sym : String → String
  retarget : String → Option VarRef := fun _ => none

mutual
partial def expr (f : Renaming) : Expr → Expr
  -- (A constant is kept as it is, not rebuilt.)
  | e@(.mk (.intConst _) ..) | e@(.mk (.floatConst _) ..) => e
  | .mk n@(.var (.global s none)) ty cat loc =>
    match f.retarget s with
    | some v => .mk (.var v) ty .lvalue loc
    | none => .mk (node f n) ty cat loc
  | .mk n ty cat loc => .mk (node f n) ty cat loc

partial def node (f : Renaming) : ExprNode → ExprNode
  | .var (.global s n) => .var (.global (f.sym s) n)
  | .stringLit s => .stringLit (f.sym s)
  | .labelAddr fn l => .labelAddr (f.sym fn) l
  | n@(.var (.local _)) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) => n
  | .conv k e c fa rp => .conv k (expr f e) c fa rp
  | .vlaSizeof t e => .vlaSizeof t (expr f e)
  | .unary op k e => .unary op k (expr f e)
  | .logNot e => .logNot (expr f e)
  | .arith op k a b fa => .arith op k (expr f a) (expr f b) fa
  | .cmp op k a b fa => .cmp op k (expr f a) (expr f b) fa
  | .ptrAdd p i sz sub => .ptrAdd (expr f p) (expr f i) sz sub
  | .ptrDiff a b sz => .ptrDiff (expr f a) (expr f b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (expr f p) (expr f i) (expr f sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (expr f a) (expr f b) (expr f sz)
  | .logAnd a b => .logAnd (expr f a) (expr f b)
  | .logOr a b => .logOr (expr f a) (expr f b)
  | .cond c a b => .cond (expr f c) (expr f a) (expr f b)
  | .comma a b => .comma (expr f a) (expr f b)
  | .deref e sb => .deref (expr f e) sb
  | .addrOf e => .addrOf (expr f e)
  | .member e c i => .member (expr f e) c i
  | .bitField e c i => .bitField (expr f e) c i
  | .complexPart im e => .complexPart im (expr f e)
  | .assign a b => .assign (expr f a) (expr f b)
  | .compoundAssign op k a b ct ck bk fa => .compoundAssign op k (expr f a) (expr f b) ct ck bk fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (expr f a) (expr f i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (expr f a) (expr f p) sz fc
  | .incDec pre inc e k ct fa => .incDec pre inc (expr f e) k ct fa
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (expr f e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (expr f a) (expr f i) (expr f sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (expr f e) (expr f sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (expr f x) (expr f r)
  | .call fn args ft g => .call (expr f fn) (args.map (expr f)) ft g
  | .builtin b args n fa => .builtin b (args.map (expr f)) n fa
  | .vaArg e => .vaArg (expr f e)
  | .compoundLit n steps => .compoundLit n (steps.map (step f))
  | .stmtExpr ls body v => .stmtExpr ls (body.map (stmt f)) (v.map (expr f))
  | .atomicLoad o m bf => .atomicLoad (expr f o) m bf
  | .atomicStore o v m bf => .atomicStore (expr f o) (expr f v) m bf
  | .atomicExchange o v m bf => .atomicExchange (expr f o) (expr f v) m bf
  | .atomicRMW op o v old m => .atomicRMW op (expr f o) (expr f v) old m
  | .atomicCompareExchange o e d w s fl bf wb =>
    .atomicCompareExchange (expr f o) (expr f e) (expr f d) w s fl bf wb
  | n@(.atomicFence _) | n@(.atomicSignalFence _) => n

partial def step (f : Renaming) : InitStep → InitStep
  | .store p v => .store p (expr f v)
  | s => s

partial def stmt (f : Renaming) : Stmt → Stmt
  | .expr e => .expr (expr f e)
  | .init n steps => .init n (steps.map (step f))
  | .block ls body => .block ls (body.map (stmt f))
  | .ite c t e => .ite (expr f c) (stmt f t) (stmt f e)
  | .while c b => .while (expr f c) (stmt f b)
  | .doWhile b c => .doWhile (stmt f b) (expr f c)
  | .for c s b i => .for (c.map (expr f)) (s.map (expr f)) (stmt f b) i
  | .switch e b => .switch (expr f e) (stmt f b)
  | .case lo hi s => .case lo hi (stmt f s)
  | .default s => .default (stmt f s)
  | .label n s => .label n (stmt f s)
  | .ret e => .ret (e.map (expr f))
  | .computedGoto e => .computedGoto (expr f e)
  | .vlaBound b e => .vlaBound b (expr f e)
  | .vlaAlloc n e al => .vlaAlloc n (expr f e) al
  | .vlaExit ns j => .vlaExit ns (stmt f j)
  | .vmStatic x t => .vmStatic (f.sym x) t
  | .asm a outs ins => .asm a (outs.map (expr f)) (ins.map (expr f))
  | s => s
end

/-! The renaming of typed function bodies (`TypedSource`). -/
namespace Typed

/-- A function an atomic operation calls, renamed as a reference to it
(`expr`) is. -/
def libFn (f : Renaming) (l : TypedSource.LibFn) : TypedSource.LibFn :=
  match l.fn with
  | .global s none => { l with fn := (f.retarget s).getD (.global (f.sym s) none) }
  | .global s n => { l with fn := .global (f.sym s) n }
  | _ => l

/-- The symbol of a pointer constant renamed (`Symbols.dataItem`). -/
def ptrConst (f : Renaming) : TypedSource.PtrConst → TypedSource.PtrConst
  | .addr s o => .addr (f.sym s) o
  | .label fn l => .label (f.sym fn) l
  | x => x

mutual
partial def exprR (f : Renaming) (ru : TypedSource.Reuse) (e : TypedSource.Expr) : TypedSource.Expr :=
  -- The node is rebuilt in one place, from its fields, so that the
  -- compiler updates an unshared node in place rather than freeing it and
  -- making another (ledger 72). A reference retargeted (`node`) is an
  -- lvalue, from one lookup of its owner. In the lowering of an atomic
  -- compound assignment, its operands as written give the images made of
  -- them (`ru`, `TypedSource.Reuse`, #658).
  match ru.find? e with
  | some e' => e'
  | none =>
  match e with
  | .mk n ty cat loc sp =>
    match n with
    | .var (.global s none) => match f.retarget s with
      | some v => .mk (.var v) ty .lvalue loc sp
      | none => .mk (.var (.global (f.sym s) none)) ty cat loc sp
    | _ => .mk (node f ru n) ty cat loc sp

partial def node (f : Renaming) (ru : TypedSource.Reuse) : TypedSource.ExprNode → TypedSource.ExprNode
  | .paren e ls => .paren (exprR f ru e) ls
  | .sizeofExpr o v => .sizeofExpr (exprR f ru o) (exprR f ru v)
  | .offsetof t ds xs v => .offsetof t ds (xs.map (exprR f ru)) (exprR f ru v)
  | .typesCompatible a b ab bb v =>
    .typesCompatible a b (ab.map fun (n, x) => (n, exprR f ru x)) (bb.map fun (n, x) => (n, exprR f ru x)) (exprR f ru v)
  | .alignofExpr o v => .alignofExpr (exprR f ru o) (exprR f ru v)
  | .unevaluatedBounds bs x => .unevaluatedBounds (bs.map fun (n, y) => (n, exprR f ru y)) (exprR f ru x)
  | .folded w v => .folded (exprR f ru w) (exprR f ru v)
  | .foldedArgs as x => .foldedArgs (as.map (exprR f ru)) (exprR f ru x)
  | .extension x => .extension (exprR f ru x)
  | .plus x => .plus (exprR f ru x)
  | .calleeWrappers ws x => .calleeWrappers ws (exprR f ru x)
  | .staticCompoundLit x => .staticCompoundLit (exprR f ru x)
  | .realImag i x => .realImag i (exprR f ru x)
  | .generic c x ts os i => .generic (exprR f ru c) (exprR f ru x) ts (os.map (exprR f ru)) i
  | .builtinCall n as un l => .builtinCall n (as.map (exprR f ru)) (un.map (exprR f ru))
    (match l with
      -- The function called, as a reference to it (`expr`) is renamed.
      | .libCall (.global s none) d c => .libCall ((f.retarget s).getD (.global (f.sym s) none)) d c
      | .libCall (.global s n) d c => .libCall (.global (f.sym s) n) d c
      | .atomic a => .atomic (atomic f ru a)
      | l => l)
  -- (The operands, then the lowering, which holds them again: each once.)
  | .atomicCompound o l r a =>
    let l' := exprR f ru l
    let r' := r.map (exprR f ru)
    .atomicCompound o l' r' (atomic f (.ofCompound l l' r r') a)
  | .atomicOp a => .atomicOp (atomic f ru a)
  | .vlaSizeofExpr o sz ev => .vlaSizeofExpr (exprR f ru o) (exprR f ru sz) ev
  | .var (.global s none) =>
    match f.retarget s with
    | some v => .var v
    | none => .var (.global (f.sym s) none)
  | .var (.global s n) => .var (.global (f.sym s) n)
  | .stringLit s => .stringLit (f.sym s)
  | .labelAddr fn l => .labelAddr (f.sym fn) l
  | n@(.var (.local _)) | n@(.intConst _) | n@(.enumConst ..) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) => n
  | .conv k e c fa rp => .conv k (exprR f ru e) c fa rp
  | .vlaSizeof t e => .vlaSizeof t (exprR f ru e)
  | .unary op k e => .unary op k (exprR f ru e)
  | .logNot e => .logNot (exprR f ru e)
  | .arith op k a b fa => .arith op k (exprR f ru a) (exprR f ru b) fa
  | .cmp op k a b fa => .cmp op k (exprR f ru a) (exprR f ru b) fa
  | .ptrAdd p i sz sub => .ptrAdd (exprR f ru p) (exprR f ru i) sz sub
  | .ptrDiff a b sz => .ptrDiff (exprR f ru a) (exprR f ru b) sz
  | .vmPtrAdd p i sz sub => .vmPtrAdd (exprR f ru p) (exprR f ru i) (exprR f ru sz) sub
  | .vmPtrDiff a b sz => .vmPtrDiff (exprR f ru a) (exprR f ru b) (exprR f ru sz)
  | .logAnd a b => .logAnd (exprR f ru a) (exprR f ru b)
  | .logOr a b => .logOr (exprR f ru a) (exprR f ru b)
  | .cond c a b => .cond (exprR f ru c) (exprR f ru a) (exprR f ru b)
  | .comma a b => .comma (exprR f ru a) (exprR f ru b)
  | .deref e sb => .deref (exprR f ru e) sb
  | .addrOf e => .addrOf (exprR f ru e)
  | .member e c i => .member (exprR f ru e) c i
  | .bitField e c i => .bitField (exprR f ru e) c i
  | .complexPart im e => .complexPart im (exprR f ru e)
  | .assign a b => .assign (exprR f ru a) (exprR f ru b)
  | .compoundAssign op k a b ct ck bk fa => .compoundAssign op k (exprR f ru a) (exprR f ru b) ct ck bk fa
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (exprR f ru a) (exprR f ru i) sz sub
  | .intPtrAddAssign a p sz fc => .intPtrAddAssign (exprR f ru a) (exprR f ru p) sz fc
  | .incDec pre inc e k ct fa => .incDec pre inc (exprR f ru e) k ct fa
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (exprR f ru e) sz
  | .vmPtrCompoundAssign a i sz sub => .vmPtrCompoundAssign (exprR f ru a) (exprR f ru i) (exprR f ru sz) sub
  | .vmPtrIncDec pre inc e sz => .vmPtrIncDec pre inc (exprR f ru e) (exprR f ru sz)
  | .vlaBoundExpr b x r => .vlaBoundExpr b (exprR f ru x) (exprR f ru r)
  | .call fn args ft g => .call (exprR f ru fn) (args.map (exprR f ru)) ft g
  | .builtin b args n fa => .builtin b (args.map (exprR f ru)) n fa
  | .vaArg e => .vaArg (exprR f ru e)
  | .compoundLit n init d => .compoundLit n (initT f init) d
  | .stmtExpr sc body v => .stmtExpr sc (body.map (stmt f)) (v.map (exprR f ru))
  | .stmtExprValue e d after => .stmtExprValue (exprR f ru e) d (after.map (stmt f))
  | .vaListCopy e d => .vaListCopy (exprR f ru e) d
  | .vmTypeName pre x => .vmTypeName (pre.map (stmt f)) (exprR f ru x)
  | .atomicLoad o m bf => .atomicLoad (exprR f ru o) m bf
  | .atomicStore o v m bf => .atomicStore (exprR f ru o) (exprR f ru v) m bf
  | .atomicExchange o v m bf => .atomicExchange (exprR f ru o) (exprR f ru v) m bf
  | .atomicRMW op o v old m => .atomicRMW op (exprR f ru o) (exprR f ru v) old m
  | .atomicCompareExchange o e d w s fl bf wb =>
    .atomicCompareExchange (exprR f ru o) (exprR f ru e) (exprR f ru d) w s fl bf wb
  | n@(.atomicFence _) | n@(.atomicSignalFence _) => n

partial def atomic (f : Renaming) (ru : TypedSource.Reuse) (a : TypedSource.AtomicLowering) :
    TypedSource.AtomicLowering :=
  a.map (exprR f ru) (libFn f)

partial def step (f : Renaming) : TypedSource.InitStep → TypedSource.InitStep
  | .store p v => .store p (exprR f [] v)
  | s => s

partial def initT (f : Renaming) (i : TypedSource.Init) : TypedSource.Init :=
  i.map (exprR f []) (step f) (v := fun x p => (Symbols.expr f x, p.map (ptrConst f)))

partial def stmt (f : Renaming) : TypedSource.Stmt → TypedSource.Stmt
  | .expr e => .expr (exprR f [] e)
  | .init n steps => .init n (steps.map (step f))
  | .initObject n t i => .initObject n t (initT f i)
  | .block sc body => .block sc (body.map (stmt f))
  | .seq body => .seq (body.map (stmt f))
  | .ite c t e => .ite (exprR f [] c) (stmt f t) (e.map (stmt f))
  | .while c b => .while (exprR f [] c) (stmt f b)
  | .doWhile b c => .doWhile (stmt f b) (exprR f [] c)
  | .for c s b i => .for (c.map (exprR f [])) (s.map (exprR f [])) (stmt f b) i
  | .switch e b => .switch (exprR f [] e) (stmt f b)
  | .case lo hi s => .case lo hi (stmt f s)
  | .default s => .default (stmt f s)
  | .label n s => .label n (stmt f s)
  | .ret e => .ret (e.map (exprR f []))
  | .computedGoto e => .computedGoto (exprR f [] e)
  | .vlaBound b e d => .vlaBound b (exprR f [] e) d
  | .typeofOperand o v => .typeofOperand (exprR f [] o) (exprR f [] v)
  | .vlaAlloc n e al => .vlaAlloc n (exprR f [] e) al
  | .vmStatic x t => .vmStatic (f.sym x) t
  | .asm a outs ins => .asm a (outs.map (exprR f [])) (ins.map (exprR f []))
  | s => s
end

/-- `exprR` outside the lowering of an atomic compound assignment. -/
def expr (f : Renaming) (e : TypedSource.Expr) : TypedSource.Expr := exprR f [] e

end Typed


partial def staticInit (f : Renaming) : StaticInit → StaticInit
  | .scalar e => .scalar (expr f e)
  | .array es => .array (es.map (staticInit f))
  | .struct ms => .struct (ms.map (staticInit f))
  | .union i x => .union i (staticInit f x)
  | x => x

def dataItem (f : String → String) : DataItem → DataItem
  | .addr s o => .addr (f s) o
  | .labelAddr fn l => .labelAddr (f fn) l
  | x => x

end Symbols

/-- A symbol's user entities, functions or objects with linkage, by index:
the one the program keeps for the symbol (`owner`), and the others. -/
structure SymGroup where
  isFunction : Bool
  members : Array Nat := #[]

/-- The keys (`linkKey`) a program's references name, in its function
bodies and static initialisers, before `resolveSymbols` replaces them: the
C names that are referenced, for the symbol attributes (`symbolAttrsOf`).
The body of an inline definition (`inlineOnly`) does not count, as GCC (at
`-O0`) does not output it, unless it is `always_inline` and referenced from
code that counts: GCC inlines a call of it even at `-O0`. -/
def referencedKeys (inits : Std.HashMap Nat TypedSource.StaticObjInit)
    (functions : Array TypedSource.FunctionDecl) (free : Std.HashSet Nat := {}) : Std.HashSet String := Id.run do
  let onExpr (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
    match e.node with
    | .var (.global s _) => if s.startsWith "\x00" then acc.insert s else acc
    | _ => acc
  let onTExpr (acc : Std.HashSet String) (e : TypedSource.Expr) : Std.HashSet String :=
    match e.node with
    | .var (.global s _) => if s.startsWith "\x00" then acc.insert s else acc
    | _ => acc
  -- An initialiser's values, and the addresses its bytes hold.
  let si (acc : Std.HashSet String) (v : Expr) (p : Option TypedSource.PtrConst) : Std.HashSet String :=
    let acc := foldE onExpr (fun a _ => a) acc v
    -- (A pointer converted to `_Bool` stores its truth, not the address.)
    match v.node, p with
    | .conv .toBool .., _ => acc
    | _, some (.addr s _) => if s.startsWith "\x00" then acc.insert s else acc
    | _, _ => acc
  let mut acc := inits.fold (fun acc i oi => if free.contains i then acc else oi.init.foldScalars si acc) {}
  -- The inline definitions not counted (yet), by index.
  let mut pending : Array Nat := #[]
  for h : i in [0:functions.size] do
    let fd := functions[i]
    if let some b := fd.body then
      if fd.definition == .inlineOnly then
        if fd.alwaysInline then pending := pending.push i
      else acc := TypedSource.foldS onTExpr (fun a _ => a) acc b.body
  -- The referenced `always_inline` ones, until none is left to add.
  let mut changed := true
  while changed do
    changed := false
    let (now, later) := pending.partition fun i => acc.contains (linkKey true i)
    pending := later
    for i in now do
      if let some b := functions[i]!.body then
        acc := TypedSource.foldS onTExpr (fun a _ => a) acc b.body
        changed := true
  return acc

/-- The symbol attributes of a symbol that several C names share, from the
attributes of each (`own`), whether it defines the symbol, and whether it
is referenced (GCC 11, 13 and 15 as a black box). When one of them defines
the symbol (`owner`), they are its own, and `weak` also when another name
with `weak` is referenced: `extern int wx __asm__("x")
__attribute__((weak)); int x = 1;` is a strong definition of `x`, and
weak once `wx` is referenced (`sizeof wx` is not a reference); a
`section`, visibility or `used` of the other names has no effect. When
none defines it, they are those of the names that are referenced,
combined (`weak` and `used` when one has it, the first visibility and
section); when none is, those of the names that are used in the sense of
C11 6.9p5 (`usedName`: GCC outputs no reference then, but the link check
of the uses reads whether the symbol is weak, `Link.undefinedUses`), so
that a weak name nothing uses does not make the symbol weak; or the
owner's when none is used either. -/
def symbolAttrsOf (owner : Nat) (defined : Bool) (own : Nat → SymbolAttrs) (members : Array Nat)
    (referenced : Nat → Bool) (usedName : Nat → Bool := fun _ => false) : SymbolAttrs :=
  let used := members.filter referenced
  if defined then
    { own owner with weak := (own owner).weak || used.any (own · |>.weak) }
  else
  let used := if used.isEmpty then members.filter usedName else used
  if used.isEmpty then own owner
  else
    let as := used.map own
    { sectionName := as.findSome? (·.sectionName), aliasOf := (own owner).aliasOf,
      weak := as.any (·.weak), visibility := as.findSome? (·.visibility), used := as.any (·.used) }

/-- Replace every `linkKey` by the final symbol, after renaming each
generated symbol that an assembler name also uses.

Each C name with linkage is its own entity, with its own type, attributes
and declaration history, even when an assembler name makes several share a
symbol (as in GCC, where the assembler joins them; glibc's `__REDIRECT`
declares `signal` with the label `__sysv_signal`). Of the entities of each
symbol, the one that defines it (two definitions are an error), or else the
first declared, is the program's entry for it (`Program.globals`,
`Program.functions`), with the symbol's attributes (`symbolAttrsOf`, and
its own as `ownAttrs` when they differ); the others are in
`Program.sharedGlobals` and `Program.sharedFunctions`. A reference through
one of the others names the entry's symbol and that name
(`VarRef.global`), with the type it was made with. -/
def resolveSymbols : ElabM Unit := do
  -- The tables are taken out of the state, and nothing else refers to
  -- them, so that the rewrite below, which renames every reference of the
  -- program, updates them in place rather than copying (and then freeing)
  -- every function body and initialiser.
  let (globals, functions, strings, folds, constants) ← modifyGet fun st =>
    ((st.globals, st.functions, st.strings, st.folds, st.constants),
     { st with globals := #[], functions := #[], strings := #[], folds := #[], constants := {} })
  let st ← get
  -- The entities of each user symbol.
  let mut groups : Std.HashMap String SymGroup := {}
  let mut order : Array String := #[]
  for h : i in [0:globals.size] do
    let g := globals[i]
    if g.linkage != .none then
      match groups[g.symbol]? with
      | some grp =>
        if grp.isFunction then
          error g.loc "decl.redeclared" s!"'{g.name}' redeclared as a different kind of symbol: its assembler name '{g.symbol}' is that of a function"
        else groups := groups.insert g.symbol { grp with members := grp.members.push i }
      | none =>
        groups := groups.insert g.symbol { isFunction := false, members := #[i] }
        order := order.push g.symbol
  for h : i in [0:functions.size] do
    let fd := functions[i]
    match groups[fd.symbol]? with
    | some grp =>
      if !grp.isFunction then
        error fd.loc "decl.redeclared" s!"'{fd.name}' redeclared as a different kind of symbol: its assembler name '{fd.symbol}' is that of an object"
      else groups := groups.insert fd.symbol { grp with members := grp.members.push i }
    | none =>
      groups := groups.insert fd.symbol { isFunction := true, members := #[i] }
      order := order.push fd.symbol
  -- The owner of each symbol shared by several entities, and the others.
  let emits (fd : TypedSource.FunctionDecl) : Bool := fd.definition == .external || fd.definition == .internal
  let mut globals := globals
  let mut functions := functions
  -- The C names the program refers to, by key.
  -- The objects whose initialisers name no symbol (`symbolFreeInits`),
  -- which renaming leaves as they are.
  let freeKeys := (← get).symbolFreeInits
  let inits0 := (← get).typedInits
  let free := if freeKeys.isEmpty then {} else
    inits0.fold (init := ({} : Std.HashSet Nat)) fun acc i oi =>
      match oi.init.firstKey? with
      | some k => if freeKeys.contains k then acc.insert i else acc
      | Option.none => acc
  -- Only the symbols that several entities share read which are
  -- referenced (`symbolAttrsOf`, below): a program with none, almost
  -- every one, does not walk its bodies and initialisers for them.
  let shared := order.any fun sym => groups[sym]?.any fun g => g.members.size ≥ 2
  let refs ← if shared then pure (referencedKeys (← get).typedInits functions free) else pure {}
  -- The C names used in the sense of C11 6.9p5 (`State.extUses`), for the
  -- attributes of a symbol that none of its names refers to.
  let uses := (← get).extUses
  -- Non-owner entity (by key) ↦ its owner's index and type.
  let mut ownerOf : Std.HashMap String (Nat × String) := {}
  let mut dropG : Std.HashSet Nat := {}
  let mut dropF : Std.HashSet Nat := {}
  for sym in order do
    let some grp := groups[sym]? | continue
    if grp.members.size < 2 then continue
    let isF := grp.isFunction
    -- The objects of one symbol are one object, which has one storage
    -- duration (6.2.4p4): when a thread-local and a static object share
    -- the symbol, references through one of them would access the other's
    -- storage. GCC accepts the declarations and leaves the conflict to the
    -- assembler and linker; the frontend does not support them.
    if !isF then
      let tl := (globals[grp.members[0]!]?.map (·.threadLocal)).getD false
      for i in grp.members do
        if let some g := globals[i]? then
          if g.threadLocal != tl then
            error g.loc "unsupported.thread-local-symbol"
              s!"'{g.name}' and another declaration share the symbol '{sym}' (assembler names make them one symbol), but only one of them is thread-local"
            break
    let defs := grp.members.filter fun i =>
      if isF then (functions[i]?.map fun fd => fd.definition != .none).getD false
      else (globals[i]?.map (·.status != .declaration)).getD false
    -- A common symbol and another definition (tentative or not) of its
    -- symbol: GCC's result depends on their order (the assembler keeps a
    -- definition after `.comm`, and rejects one before it), and so does
    -- the size of several common symbols. Not supported.
    if !isF && defs.size > 1 then
      if let some i := defs.find? fun i => (globals[i]?.map (·.common)).getD false then
        let g := globals[i]!
        error g.loc "unsupported.common-symbol"
          s!"the common symbol '{g.name}' shares its symbol '{sym}' with another definition (assembler names make them one symbol); not supported"
        continue
    -- An inline definition emits no symbol: one that does is preferred.
    let emitting := if isF then defs.filter fun i => (functions[i]?.map emits).getD false else defs
    if emitting.size > 1 then
      let i := emitting[1]!
      let (n, loc) := if isF then (functions[i]!.name, functions[i]!.loc) else (globals[i]!.name, globals[i]!.loc)
      error loc "decl.redefinition" s!"redefinition of the symbol '{sym}' by '{n}' (assembler names make them one symbol)"
    let owner := (emitting[0]? <|> defs[0]?).getD grp.members[0]!
    for i in grp.members do
      if i == owner then continue
      let name := if isF then (functions[i]?.map (·.name)).getD "" else (globals[i]?.map (·.name)).getD ""
      ownerOf := ownerOf.insert (linkKey isF i) (owner, name)
      if isF then dropF := dropF.insert i else dropG := dropG.insert i
    -- The symbol's attributes, from the names that define or refer to it.
    let ownA (i : Nat) : SymbolAttrs :=
      if isF then (functions[i]?.map (·.attrs)).getD {} else (globals[i]?.map (·.attrs)).getD {}
    let attrs := symbolAttrsOf owner (!emitting.isEmpty || (!isF && !defs.isEmpty)) ownA grp.members
      (fun i => refs.contains (linkKey isF i)) (fun i => uses.contains (linkKey isF i))
    let mine := ownA owner
    let ownAttrs := if attrs == mine then none else some mine
    if isF then functions := functions.modify owner fun o => { o with attrs, ownAttrs }
    else
      -- A weak or sectioned symbol is not a common one (`GlobalVar.common`,
      -- `GlobalVar.nocommon`), whichever of its names made it so: a common
      -- symbol made weak by another name is rejected (GCC's assembler
      -- rejects it), and `nocommon` is dropped (the symbol is weak, or in
      -- its section, with or without `-fcommon`).
      let some o := globals[owner]? | continue
      if (attrs.weak || attrs.sectionName.isSome) && o.common then
        error o.loc "unsupported.common-symbol"
          s!"the common symbol '{o.name}' is made weak or given a section by another declaration of its symbol '{sym}' (assembler names make them one symbol); not supported"
        continue
      let nocommon := o.nocommon && !attrs.weak && attrs.sectionName.isNone
      globals := globals.set! owner { o with attrs, ownAttrs, nocommon }
  -- The symbols the program's own declarations define or refer to.
  let mut user : Std.HashSet String := {}
  for g in globals do
    if g.linkage != .none then user := user.insert g.symbol
  for fd in functions do user := user.insert fd.symbol
  let mut taken := user
  for g in globals do taken := taken.insert g.symbol
  for s in strings do taken := taken.insert s.symbol
  -- Generated symbols that collide get a suffix of their own, the first
  -- `.K` that no symbol has (numbered for the symbol, not the unit, so
  -- that it depends on no other generated name; issue #405).
  let mut renamed : Std.HashMap String String := {}
  let rename (sym : String) (taken : Std.HashSet String) : String := Id.run do
    let mut k := 0
    while taken.contains s!"{sym}.{k}" do k := k + 1
    return s!"{sym}.{k}"
  let mut strings := strings
  for i in [0:strings.size] do
    let s := strings[i]!
    if user.contains s.symbol then
      let n := rename s.symbol taken
      taken := taken.insert n
      renamed := renamed.insert s.symbol n
      strings := strings.set! i { s with symbol := n }
  for i in [0:globals.size] do
    let g := globals[i]!
    if g.linkage == .none && user.contains g.symbol then
      let n := rename g.symbol taken
      taken := taken.insert n
      renamed := renamed.insert g.symbol n
      globals := globals.set! i { g with symbol := n }
  let mut keys : Std.HashMap String String := {}
  for h : i in [0:globals.size] do keys := keys.insert (linkKey false i) globals[i].symbol
  for h : i in [0:functions.size] do keys := keys.insert (linkKey true i) functions[i].symbol
  let sym (s : String) : String :=
    if s.startsWith "\x00" then keys.getD s s else renamed.getD s s
  -- A reference through a non-owner names the owner's symbol and its own
  -- name, with the type it was made with (compatible with that name's).
  let retarget (s : String) : Option VarRef := do
    let (o, name) ← ownerOf[s]?
    let isF := s.startsWith "\x00f"
    some (.global (sym (linkKey isF o)) (some name))
  let f : Symbols.Renaming := { sym, retarget }
  -- The external symbols the identifiers used denote (`State.extUses`;
  -- `Ast.Program.usedExternals`), each once, sorted.
  let linked := (← get).linked
  let usedExternals : Array String :=
    let ofKey (k : String) : Option String :=
      let ext : Bool := match (k.drop 2).toNat? with
        | some i => if k.startsWith "\x00f" then (functions[i]?.map (·.linkage == .external)).getD false
                    else (globals[i]?.map (·.linkage == .external)).getD false
        | none => false
      if ext then some (sym k) else none
    let syms := (← get).extUses.fold (init := ({} : Std.HashSet String)) fun acc k =>
      if k.startsWith "\x00" then (ofKey k).elim acc acc.insert else
      -- A discarded entity's (`discardedUse`): the entity its name has
      -- linkage to at the end, if one does (C11 6.2.2p4); else its symbol.
      match (k.drop 1).toString.splitOn "\x00" with
      | [name, s] => match linked[name]? with
        | some (.global i) => if i < globals.size then (ofKey (linkKey false i)).elim acc acc.insert else acc.insert s
        | some (.function i) => if i < functions.size then (ofKey (linkKey true i)).elim acc acc.insert else acc.insert s
        | _ => acc.insert s
      | _ => acc.insert k
    syms.toArray.qsort (· < ·)
  -- Generated block-scope objects keep a `.var (.global symbol)` reference
  -- only through their key, so renaming the object is enough for them.
  -- An object whose initialiser takes the address of a label (a
  -- block-scope static of the function, `&&L` naming it by its key)
  -- records the C name of that definition (`GlobalVar.labelOwner`).
  let labelOwnerOf (i : Nat) (oi : TypedSource.StaticObjInit) : Option String := do
    guard (!free.contains i)
    let k ← (oi.init.labelFunctions #[])[0]?
    let i ← (k.drop 2).toNat?
    if k.startsWith "\x00f" then (functions[i]?.map (·.name)) else none
  let inits0 := (← get).typedInits
  globals := globals.mapIdx fun i g =>
    { g with labelOwner := ((inits0[i]?).bind (labelOwnerOf i)).orElse fun _ => g.labelOwner }
  let resolveBody (fd : TypedSource.FunctionDecl) : TypedSource.FunctionDecl :=
    { fd with body := fd.body.map fun b =>
        { b with body := Symbols.Typed.stmt f b.body,
                 typeofOperands := b.typeofOperands.map (Symbols.Typed.expr f),
                 constExprs := b.constExprs.map fun c => { c with expr := Symbols.Typed.expr f c.expr },
                 writtenParts := b.writtenParts.map (·.mapExpr (Symbols.Typed.expr f)) } }
  functions := functions.map resolveBody
  -- So do the `gnu_inline` definitions replaced (#514).
  modify fun st => { st with replacedFunctions := st.replacedFunctions.map fun (k, fd) => (k, resolveBody fd) }
  -- What `elaborateFull` reports (`FoldRecord`) refers to the final
  -- symbols too.
  let folds := folds.map fun (e, v) => (Symbols.expr f e, v)
  let constants := constants.fold (init := {}) fun m k v => m.insert (sym k) (Symbols.staticInit f v)
  -- The owner of each symbol is the program's entry for it; the other
  -- names that share it are kept apart.
  let mut sharedGlobals := #[]
  let mut sharedFunctions := #[]
  -- The typed initialisers follow their objects.
  let typedInits := inits0.fold (init := ({} : Std.HashMap Nat TypedSource.StaticObjInit))
    fun m i oi => m.insert i (if free.contains i then oi else { oi with init := Symbols.Typed.initT f oi.init })
  let mut sharedTypedInits : Std.HashMap Nat TypedSource.StaticObjInit := {}
  let mut keptTypedInits := typedInits
  if !dropG.isEmpty then
    keptTypedInits := {}
    let mut kept := 0
    let mut shared := 0
    for i in [0:globals.size] do
      if dropG.contains i then
        if let some ti := typedInits[i]? then sharedTypedInits := sharedTypedInits.insert shared ti
        shared := shared + 1
      else
        if let some ti := typedInits[i]? then keptTypedInits := keptTypedInits.insert kept ti
        kept := kept + 1
    sharedGlobals := (globals.zipIdx.filter fun (_, i) => dropG.contains i).map (·.1)
    globals := (globals.zipIdx.filter fun (_, i) => !dropG.contains i).map (·.1)
  if !dropF.isEmpty then
    sharedFunctions := (functions.zipIdx.filter fun (_, i) => dropF.contains i).map (·.1)
    functions := (functions.zipIdx.filter fun (_, i) => !dropF.contains i).map (·.1)
  let typeofOperands := (← get).typeofOperands.map (·.map (Symbols.Typed.expr f))
  let constExprs := (← get).constExprs.map fun c => { c with expr := Symbols.Typed.expr f c.expr }
  let writtenParts := (← get).writtenParts.map (·.mapExpr (Symbols.Typed.expr f))
  set { (← get) with globals, functions, strings, folds, constants, sharedGlobals, sharedFunctions,
                     typedInits := keptTypedInits, sharedTypedInits, typeofOperands, constExprs, writtenParts,
                     usedExternals }

end LeanCFrontend.Elab
