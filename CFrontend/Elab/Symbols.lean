/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Basic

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

namespace CFrontend.Elab

open Ast

/-- The key by which references name global `idx` (or function `idx`)
until the end of the translation unit. It starts with a NUL character,
which no symbol contains. -/
def linkKey (isFunction : Bool) (idx : Nat) : String :=
  s!"\x00{if isFunction then "f" else "g"}{idx}"

namespace Symbols

/-- How references are renamed: `sym` gives the final symbol of a symbol or
key, and `retarget` the replacement of a reference (of the given type) to a
key whose entity is not the symbol's owner, when its type needs one. -/
structure Renaming where
  sym : String → String
  retarget : String → QualType → SrcPos → Option Expr := fun _ _ _ => none

mutual
partial def expr (f : Renaming) : Expr → Expr
  | .mk n@(.var (.global s)) ty cat loc =>
    match f.retarget s ty loc with
    | some e => e
    | none => .mk (node f n) ty cat loc
  | .mk n ty cat loc => .mk (node f n) ty cat loc

partial def node (f : Renaming) : ExprNode → ExprNode
  | .var (.global s) => .var (.global (f.sym s))
  | .stringLit s => .stringLit (f.sym s)
  | n@(.var (.local _)) | n@(.intConst _) | n@(.floatConst _) | n@(.complexConst ..)
  | n@(.sizeofType ..) | n@(.alignofType ..) => n
  | .conv k e c fa => .conv k (expr f e) c fa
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
  | .call fn args ft => .call (expr f fn) (args.map (expr f)) ft
  | .builtin b args n fa => .builtin b (args.map (expr f)) n fa
  | .vaArg e => .vaArg (expr f e)
  | .compoundLit n steps => .compoundLit n (steps.map (step f))
  | .stmtExpr ls body v => .stmtExpr ls (body.map (stmt f)) (v.map (expr f))
  | .atomicLoad o m => .atomicLoad (expr f o) m
  | .atomicStore o v m => .atomicStore (expr f o) (expr f v) m
  | .atomicExchange o v m => .atomicExchange (expr f o) (expr f v) m
  | .atomicRMW op o v old m => .atomicRMW op (expr f o) (expr f v) old m
  | .atomicCompareExchange o e d w s fl =>
    .atomicCompareExchange (expr f o) (expr f e) (expr f d) w s fl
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
  | .vlaBound b e => .vlaBound b (expr f e)
  | .vlaAlloc n e al => .vlaAlloc n (expr f e) al
  | .vlaExit ns j => .vlaExit ns (stmt f j)
  | .vmStatic x t => .vmStatic (f.sym x) t
  | .asm a outs ins => .asm a (outs.map (expr f)) (ins.map (expr f))
  | s => s
end

partial def staticInit (f : Renaming) : StaticInit → StaticInit
  | .scalar e => .scalar (expr f e)
  | .array es => .array (es.map (staticInit f))
  | .struct ms => .struct (ms.map (staticInit f))
  | .union i x => .union i (staticInit f x)
  | x => x

def dataItem (f : String → String) : DataItem → DataItem
  | .addr s o => .addr (f s) o
  | x => x

end Symbols

/-- A symbol's user entities, functions or objects with linkage, by index:
the one the program keeps for the symbol (`owner`), and the others. -/
structure SymGroup where
  isFunction : Bool
  members : Array Nat := #[]

/-- The reference `*(T *)&x` to the owner `x` of a symbol, of type `own`,
for a reference of type `T` made through another entity of the symbol: the
owner's object or code, through the type the reference was made with. A
function designator is decayed rather than having its address taken. -/
def retargetRef (isFunction : Bool) (sym : String) (own T : QualType) (loc : SrcPos) : Expr :=
  let x : Expr := .mk (.var (.global sym)) own .lvalue loc
  let addr : Expr :=
    if isFunction then .mk (.conv .functionDecay x false false) (.ofType (.pointer own)) .rvalue loc
    else .mk (.addrOf x) (.ofType (.pointer own)) .rvalue loc
  .mk (.deref (.mk (.conv .pointerToPointer addr false false) (.ofType (.pointer T)) .rvalue loc) false) T .lvalue loc

/-- The keys (`linkKey`) a program's references name, in its function
bodies and static initialisers, before `resolveSymbols` replaces them: the
C names that are referenced, for the symbol attributes (`symbolAttrsOf`).
The body of an inline definition (`inlineOnly`) does not count: GCC (at
`-O0`) does not output it. -/
def referencedKeys (globals : Array GlobalVar) (functions : Array FunctionDecl) : Std.HashSet String :=
  let onExpr (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
    match e.node with
    | .var (.global s) => if s.startsWith "\x00" then acc.insert s else acc
    | _ => acc
  let rec si (acc : Std.HashSet String) : StaticInit → Std.HashSet String
    | .scalar e => foldE onExpr (fun a _ => a) acc e
    | .array es | .struct es => es.attach.foldl (fun a ⟨x, _⟩ => si a x) acc
    | .union _ v => si acc v
    | _ => acc
  let acc := globals.foldl (fun acc g => match g.init with
    | some gi => gi.flat.foldl (fun a it => match it with
        | .addr s _ => if s.startsWith "\x00" then a.insert s else a
        | _ => a) (si acc gi.typed)
    | none => acc) {}
  functions.foldl (fun acc fd => match fd.body with
    | some b => if fd.definition == .inlineOnly then acc else foldS onExpr (fun a _ => a) acc b.body
    | none => acc) acc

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
section), or the owner's when none is. -/
def symbolAttrsOf (owner : Nat) (defined : Bool) (own : Nat → SymbolAttrs) (members : Array Nat)
    (referenced : Nat → Bool) : SymbolAttrs :=
  let used := members.filter referenced
  if defined then
    { own owner with weak := (own owner).weak || used.any (own · |>.weak) }
  else if used.isEmpty then own owner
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
`Program.sharedGlobals` and `Program.sharedFunctions`. References through
the others name the entry, through their own type (`retargetRef`) when that
is not compatible with its type. -/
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
  let emits (fd : FunctionDecl) : Bool := fd.definition == .external || fd.definition == .internal
  let mut globals := globals
  let mut functions := functions
  -- The C names the program refers to, by key.
  let refs := referencedKeys globals functions
  -- Non-owner entity (by key) ↦ its owner's index and type.
  let mut ownerOf : Std.HashMap String (Nat × QualType) := {}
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
    let own : QualType :=
      if isF then (functions[owner]?.map fun fd => QualType.ofType (.function fd.type)).getD default
      else (globals[owner]?.map (·.type)).getD default
    for i in grp.members do
      if i == owner then continue
      ownerOf := ownerOf.insert (linkKey isF i) (owner, own)
      if isF then dropF := dropF.insert i else dropG := dropG.insert i
    -- The symbol's attributes, from the names that define or refer to it.
    let ownA (i : Nat) : SymbolAttrs :=
      if isF then (functions[i]?.map (·.attrs)).getD {} else (globals[i]?.map (·.attrs)).getD {}
    let attrs := symbolAttrsOf owner (!emitting.isEmpty || (!isF && !defs.isEmpty)) ownA grp.members
      (fun i => refs.contains (linkKey isF i))
    let mine := ownA owner
    let ownAttrs := if attrs == mine then none else some mine
    if isF then functions := functions.modify owner fun o => { o with attrs, ownAttrs }
    else globals := globals.modify owner fun o => { o with attrs, ownAttrs }
  -- The symbols the program's own declarations define or refer to.
  let mut user : Std.HashSet String := {}
  for g in globals do
    if g.linkage != .none then user := user.insert g.symbol
  for fd in functions do user := user.insert fd.symbol
  let mut taken := user
  for g in globals do taken := taken.insert g.symbol
  for s in strings do taken := taken.insert s.symbol
  -- Generated symbols that collide get a fresh suffix.
  let mut fresh := st.fresh
  let mut renamed : Std.HashMap String String := {}
  let rename (sym : String) (fresh : Nat) (taken : Std.HashSet String) : String × Nat := Id.run do
    let mut k := fresh
    while taken.contains s!"{sym}.{k}" do k := k + 1
    return (s!"{sym}.{k}", k + 1)
  let mut strings := strings
  for i in [0:strings.size] do
    let s := strings[i]!
    if user.contains s.symbol then
      let (n, k) := rename s.symbol fresh taken
      fresh := k
      taken := taken.insert n
      renamed := renamed.insert s.symbol n
      strings := strings.set! i { s with symbol := n }
  for i in [0:globals.size] do
    let g := globals[i]!
    if g.linkage == .none && user.contains g.symbol then
      let (n, k) := rename g.symbol fresh taken
      fresh := k
      taken := taken.insert n
      renamed := renamed.insert g.symbol n
      globals := globals.set! i { g with symbol := n }
  let mut keys : Std.HashMap String String := {}
  for h : i in [0:globals.size] do keys := keys.insert (linkKey false i) globals[i].symbol
  for h : i in [0:functions.size] do keys := keys.insert (linkKey true i) functions[i].symbol
  let sym (s : String) : String :=
    if s.startsWith "\x00" then keys.getD s s else renamed.getD s s
  -- A reference through a non-owner names the owner, through its own type
  -- when that is not compatible with the owner's.
  let retarget (s : String) (T : QualType) (loc : SrcPos) : Option Expr := do
    let (o, own) ← ownerOf[s]?
    let isF := s.startsWith "\x00f"
    let compatible := if isF then
        match T.ty, own.ty with
        | .function a, .function b => compatibleFun st a b
        | _, _ => false
      -- The reference keeps the object's exact qualifiers (an aligned
      -- typedef's alignment included).
      else compatibleQual st T own && T.quals == own.quals
    let osym := sym (linkKey isF o)
    if compatible then some (.mk (.var (.global osym)) T .lvalue loc)
    else some (retargetRef isF osym own T loc)
  let f : Symbols.Renaming := { sym, retarget }
  let fixInit (gi : GlobalInit) : GlobalInit :=
    { gi with typed := Symbols.staticInit f gi.typed, flat := gi.flat.map (Symbols.dataItem sym) }
  -- Generated block-scope objects keep a `.var (.global symbol)` reference
  -- only through their key, so renaming the object is enough for them.
  globals := globals.map fun g => { g with init := g.init.map fixInit }
  functions := functions.map fun fd =>
    { fd with body := fd.body.map fun b => { b with body := Symbols.stmt f b.body } }
  -- What `elaborateFull` reports (`FoldRecord`) refers to the final
  -- symbols too.
  let folds := folds.map fun (e, v) => (Symbols.expr f e, v)
  let constants := constants.fold (init := {}) fun m k v => m.insert (sym k) (Symbols.staticInit f v)
  -- The owner of each symbol is the program's entry for it; the other
  -- names that share it are kept apart.
  let mut sharedGlobals := #[]
  let mut sharedFunctions := #[]
  if !dropG.isEmpty then
    sharedGlobals := (globals.zipIdx.filter fun (_, i) => dropG.contains i).map (·.1)
    globals := (globals.zipIdx.filter fun (_, i) => !dropG.contains i).map (·.1)
  if !dropF.isEmpty then
    sharedFunctions := (functions.zipIdx.filter fun (_, i) => dropF.contains i).map (·.1)
    functions := (functions.zipIdx.filter fun (_, i) => !dropF.contains i).map (·.1)
  set { (← get) with globals, functions, strings, fresh, folds, constants, sharedGlobals, sharedFunctions }

end CFrontend.Elab
