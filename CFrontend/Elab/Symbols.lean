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

mutual
partial def expr (f : String → String) : Expr → Expr
  | .mk n ty cat loc => .mk (node f n) ty cat loc

partial def node (f : String → String) : ExprNode → ExprNode
  | .var (.global s) => .var (.global (f s))
  | .stringLit s => .stringLit (f s)
  | n@(.var (.local _)) | n@(.intConst _) | n@(.floatConst _) => n
  | .conv k e => .conv k (expr f e)
  | .unary op k e => .unary op k (expr f e)
  | .logNot e => .logNot (expr f e)
  | .arith op k a b => .arith op k (expr f a) (expr f b)
  | .cmp op k a b => .cmp op k (expr f a) (expr f b)
  | .ptrAdd p i sz sub => .ptrAdd (expr f p) (expr f i) sz sub
  | .ptrDiff a b sz => .ptrDiff (expr f a) (expr f b) sz
  | .logAnd a b => .logAnd (expr f a) (expr f b)
  | .logOr a b => .logOr (expr f a) (expr f b)
  | .cond c a b => .cond (expr f c) (expr f a) (expr f b)
  | .comma a b => .comma (expr f a) (expr f b)
  | .deref e => .deref (expr f e)
  | .addrOf e => .addrOf (expr f e)
  | .member e c i => .member (expr f e) c i
  | .bitField e c i => .bitField (expr f e) c i
  | .assign a b => .assign (expr f a) (expr f b)
  | .compoundAssign op k a b ct ck bk => .compoundAssign op k (expr f a) (expr f b) ct ck bk
  | .ptrCompoundAssign a i sz sub => .ptrCompoundAssign (expr f a) (expr f i) sz sub
  | .incDec pre inc e k ct => .incDec pre inc (expr f e) k ct
  | .ptrIncDec pre inc e sz => .ptrIncDec pre inc (expr f e) sz
  | .call fn args ft => .call (expr f fn) (args.map (expr f)) ft
  | .builtin b args => .builtin b (args.map (expr f))
  | .vaArg e => .vaArg (expr f e)
  | .compoundLit n steps => .compoundLit n (steps.map (step f))
  | .stmtExpr ls body v => .stmtExpr ls (body.map (stmt f)) (v.map (expr f))

partial def step (f : String → String) : InitStep → InitStep
  | .store p v => .store p (expr f v)
  | s => s

partial def stmt (f : String → String) : Stmt → Stmt
  | .expr e => .expr (expr f e)
  | .init n steps => .init n (steps.map (step f))
  | .block ls body => .block ls (body.map (stmt f))
  | .ite c t e => .ite (expr f c) (stmt f t) (stmt f e)
  | .while c b => .while (expr f c) (stmt f b)
  | .doWhile b c => .doWhile (stmt f b) (expr f c)
  | .for c s b => .for (c.map (expr f)) (s.map (expr f)) (stmt f b)
  | .switch e b => .switch (expr f e) (stmt f b)
  | .case lo hi s => .case lo hi (stmt f s)
  | .default s => .default (stmt f s)
  | .label n s => .label n (stmt f s)
  | .ret e => .ret (e.map (expr f))
  | s => s
end

partial def staticInit (f : String → String) : StaticInit → StaticInit
  | .scalar e => .scalar (expr f e)
  | .array es => .array (es.map (staticInit f))
  | .struct ms => .struct (ms.map (staticInit f))
  | .union i x => .union i (staticInit f x)
  | x => x

def dataItem (f : String → String) : DataItem → DataItem
  | .addr s o => .addr (f s) o
  | x => x

end Symbols

/-- Replace every `linkKey` by the final symbol, after renaming each
generated symbol that an assembler name also uses. -/
def resolveSymbols : ElabM Unit := do
  let st ← get
  -- The symbols the program's own declarations define or refer to.
  let mut user : Std.HashSet String := {}
  for g in st.globals do
    if g.linkage != .none then user := user.insert g.symbol
  for fd in st.functions do user := user.insert fd.symbol
  let mut taken := user
  for g in st.globals do taken := taken.insert g.symbol
  for s in st.strings do taken := taken.insert s.symbol
  -- Generated symbols that collide get a fresh suffix.
  let mut fresh := st.fresh
  let mut renamed : Std.HashMap String String := {}
  let rename (sym : String) (fresh : Nat) (taken : Std.HashSet String) : String × Nat := Id.run do
    let mut k := fresh
    while taken.contains s!"{sym}.{k}" do k := k + 1
    return (s!"{sym}.{k}", k + 1)
  let mut strings := st.strings
  for i in [0:strings.size] do
    let s := strings[i]!
    if user.contains s.symbol then
      let (n, k) := rename s.symbol fresh taken
      fresh := k
      taken := taken.insert n
      renamed := renamed.insert s.symbol n
      strings := strings.set! i { s with symbol := n }
  let mut globals := st.globals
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
  for h : i in [0:st.functions.size] do keys := keys.insert (linkKey true i) st.functions[i].symbol
  let f (s : String) : String :=
    if s.startsWith "\x00" then keys.getD s s else renamed.getD s s
  let fixInit (gi : GlobalInit) : GlobalInit :=
    { typed := Symbols.staticInit f gi.typed, flat := gi.flat.map (Symbols.dataItem f) }
  -- Generated block-scope objects keep a `.var (.global symbol)` reference
  -- only through their key, so renaming the object is enough for them.
  globals := globals.map fun g => { g with init := g.init.map fixInit }
  let functions := st.functions.map fun fd =>
    { fd with body := fd.body.map fun b => { b with body := Symbols.stmt f b.body } }
  -- What `elaborateFull` reports (`FoldRecord`) refers to the final
  -- symbols too.
  let folds := st.folds.map fun (e, v) => (Symbols.expr f e, v)
  let constants := st.constants.fold (init := {}) fun m k v => m.insert (f k) (Symbols.staticInit f v)
  set { (← get) with globals, functions, strings, fresh, folds, constants }

end CFrontend.Elab
