/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Ast.Program
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Linking translation units

`link` combines the elaborated translation units of one program into one
`Program`, as a static linker combines their objects, so that the
interpreter can run a multi-file program (`lean-cfront --run a.c b.c`,
`docs/INTERP.md`, *Several translation units*). It is a testing aid: the
compiler core links objects itself.

- Every identifier of internal linkage (or none: lifted block-scope statics,
  file-scope compound literals) and every string literal of the second and
  later units is renamed to `SYMBOL@N` for unit `N` (counting from 0), so
  that the units' own objects stay distinct.
- External symbols are shared. An object defined in one unit (by a
  definition or a tentative definition, which is an ordinary definition,
  never a common symbol) and declared in others is one object; its
  declarations elsewhere are dropped. Two definitions of the same external
  symbol are an error unless all but one are weak, in which case the weak
  ones are dropped. The same holds for functions; an inline definition
  (`inlineOnly`) is dropped when another unit has an external definition,
  so a call uses the external one (C11 6.7.4p7 lets a call use either).
- The composite and enum tables are concatenated, except that a structure,
  union or enumeration of a later unit that is compatible with one of an
  earlier unit (C11 6.2.7p1: the same tag, or both untagged, and the same
  members, or one of them incomplete) is identified with it, so that the
  same type is the same entry. Types, members and initialisation paths are
  renumbered accordingly.
-/

namespace CFrontend.Link

open Ast

structure Remap where
  comp : Array Nat
  enum : Array Nat
  sym : String → String

mutual
partial def mapCT (r : Remap) : CType → CType
  | .pointer q => .pointer (mapQT r q)
  | .array e n => .array (mapQT r e) n
  | .function f => .function (mapFT r f)
  | .composite id => .composite (r.comp[id]?.getD id)
  | .enum id => .enum (r.enum[id]?.getD id)
  | t => t

partial def mapQT (r : Remap) : QualType → QualType
  | .mk t q w => .mk (mapCT r t) q w

partial def mapFT (r : Remap) : FunType → FunType
  | .mk ret ps v p => .mk (mapQT r ret) (ps.map (mapQT r)) v p
end

def mapStep (r : Remap) : SubobjectStep → SubobjectStep
  | .member c i => .member (r.comp[c]?.getD c) i
  | s => s

def mapRMW (r : Remap) : AtomicRMWOp → AtomicRMWOp
  | .arith op k ct a b => .arith op k (mapQT r ct) a b
  | .nand k ct a b => .nand k (mapQT r ct) a b
  | op => op

mutual
partial def mapE (r : Remap) : Expr → Expr
  | .mk n t c l => .mk (mapN r n) (mapQT r t) c l

partial def mapN (r : Remap) (n : ExprNode) : ExprNode :=
  let e := mapE r
  match n with
  | .var (.global s) => .var (.global (r.sym s))
  | .stringLit s => .stringLit (r.sym s)
  | .conv k x => .conv k (e x)
  | .unary op k x => .unary op k (e x)
  | .logNot x => .logNot (e x)
  | .arith op k a b => .arith op k (e a) (e b)
  | .cmp op k a b => .cmp op k (e a) (e b)
  | .ptrAdd a i n s => .ptrAdd (e a) (e i) n s
  | .ptrDiff a b n => .ptrDiff (e a) (e b) n
  | .vmPtrAdd a i n s => .vmPtrAdd (e a) (e i) (e n) s
  | .vmPtrDiff a b n => .vmPtrDiff (e a) (e b) (e n)
  | .logAnd a b => .logAnd (e a) (e b)
  | .logOr a b => .logOr (e a) (e b)
  | .cond x a b => .cond (e x) (e a) (e b)
  | .comma a b => .comma (e a) (e b)
  | .deref x => .deref (e x)
  | .addrOf x => .addrOf (e x)
  | .member x c i => .member (e x) (r.comp[c]?.getD c) i
  | .bitField x c i => .bitField (e x) (r.comp[c]?.getD c) i
  | .complexPart im x => .complexPart im (e x)
  | .assign a b => .assign (e a) (e b)
  | .compoundAssign op k a b ct tc fc => .compoundAssign op k (e a) (e b) (mapQT r ct) tc fc
  | .ptrCompoundAssign a i n s => .ptrCompoundAssign (e a) (e i) n s
  | .incDec pre inc a k ct => .incDec pre inc (e a) k (mapQT r ct)
  | .ptrIncDec pre inc a n => .ptrIncDec pre inc (e a) n
  | .call f args ft => .call (e f) (args.map e) (mapFT r ft)
  | .builtin b args => .builtin b (args.map e)
  | .vaArg ap => .vaArg (e ap)
  | .compoundLit n steps => .compoundLit n (steps.map (mapI r))
  | .stmtExpr ls body v => .stmtExpr ls (body.map (mapS r)) (v.map e)
  | .atomicLoad x o => .atomicLoad (e x) o
  | .atomicStore x v o => .atomicStore (e x) (e v) o
  | .atomicExchange x v o => .atomicExchange (e x) (e v) o
  | .atomicRMW op x v old o => .atomicRMW (mapRMW r op) (e x) (e v) old o
  | .atomicCompareExchange x ex d w s f => .atomicCompareExchange (e x) (e ex) (e d) w s f
  | n => n

partial def mapI (r : Remap) : InitStep → InitStep
  | .store p v => .store (p.map (mapStep r)) (mapE r v)
  | .zero p => .zero (p.map (mapStep r))
  | .string p us n => .string (p.map (mapStep r)) us n

partial def mapS (r : Remap) (s : Stmt) : Stmt :=
  let e := mapE r
  let st := mapS r
  match s with
  | .expr x => .expr (e x)
  | .init n steps => .init n (steps.map (mapI r))
  | .block ls body => .block ls (body.map st)
  | .ite c t el => .ite (e c) (st t) (st el)
  | .while c b => .while (e c) (st b)
  | .doWhile b c => .doWhile (st b) (e c)
  | .for c step b => .for (c.map e) (step.map e) (st b)
  | .switch x b => .switch (e x) (st b)
  | .case lo hi b => .case lo hi (st b)
  | .default b => .default (st b)
  | .label n b => .label n (st b)
  | .ret x => .ret (x.map e)
  | .vlaBound b x => .vlaBound b (e x)
  | .vlaAlloc n x al => .vlaAlloc n (e x) al
  | .vlaExit ns j => .vlaExit ns (st j)
  | .asm info outs ins => .asm info (outs.map e) (ins.map e)
  | s => s
end

partial def mapSI (r : Remap) : StaticInit → StaticInit
  | .scalar e => .scalar (mapE r e)
  | .array es => .array (es.map (mapSI r))
  | .struct ms => .struct (ms.map (mapSI r))
  | .union i v => .union i (mapSI r v)
  | si => si

def mapItem (r : Remap) : DataItem → DataItem
  | .addr s o => .addr (r.sym s) o
  | it => it

def mapAttrs (r : Remap) (a : SymbolAttrs) : SymbolAttrs :=
  { a with aliasOf := a.aliasOf.map r.sym }

def mapLocal (r : Remap) (v : LocalVar) : LocalVar := { v with type := mapQT r v.type }

def mapGlobal (r : Remap) (g : GlobalVar) : GlobalVar :=
  { g with symbol := r.sym g.symbol, type := mapQT r g.type, attrs := mapAttrs r g.attrs,
           init := g.init.map fun gi => { typed := mapSI r gi.typed, flat := gi.flat.map (mapItem r) } }

def mapFunction (r : Remap) (f : FunctionDecl) : FunctionDecl :=
  { f with symbol := r.sym f.symbol, type := mapFT r f.type, attrs := mapAttrs r f.attrs,
           body := f.body.map fun b =>
             { b with params := b.params.map fun p => { var := mapLocal r p.var, incoming := mapQT r p.incoming },
                      locals := b.locals.map (mapLocal r), body := mapS r b.body } }

/-- A key for the compatibility of types across units: composites and
enums by their tags (or, untagged, by their contents), not their entries. -/
partial def typeKey (p : Program) (depth : Nat) : CType → String
  | .pointer q => s!"*{quals q}{typeKey p depth q.ty}"
  | .array e n => s!"[{reprStr n}]{quals e}{typeKey p depth e.ty}"
  | .function (.mk ret ps v pr) =>
    s!"fn({",".intercalate (ps.map fun q => typeKey p depth q.ty)}{if v then ",..." else ""}{if pr then "" else "?"})" ++
      typeKey p depth ret.ty
  | .composite id => match p.composites[id]? with
    | some c => match c.tag with
      | some t => s!"{if c.isUnion then "union" else "struct"} {t}"
      | none => if depth > 8 then "anon" else compKey p (depth + 1) c
    | none => "?"
  | .enum id => match p.enums[id]? with
    | some e => s!"enum {e.tag.getD (reprStr e.enumerators)}"
    | none => "?"
  | t => reprStr t
where
  quals (q : QualType) : String := s!"{q.quals.const}{q.quals.volatile}{q.quals.restrict}"
  compKey (p : Program) (depth : Nat) (c : Composite) : String :=
    s!"{if c.isUnion then "union" else "struct"} \{" ++
      ";".intercalate (c.members.toList.map fun m =>
        s!"{m.name.getD ""}:{quals m.type}{typeKey p depth m.type.ty}:{m.offset}:{m.bitField.map (·.width)}") ++ "}"

/-- The key of a composite: its kind, tag and (when complete) members. -/
def compositeKey (p : Program) (c : Composite) : String :=
  s!"{c.tag.getD ""}|{c.complete}|{c.size}|{c.align}|" ++ typeKey.compKey p 0 c

def enumKey (e : EnumInfo) : String :=
  s!"{e.tag.getD ""}|{e.complete}|{reprStr e.compatible}|{reprStr e.enumerators}"

/-- Whether a function provides a definition that a linker sees. -/
def strongFunction (f : FunctionDecl) : Bool :=
  f.definition == .external && f.linkage == .external

/-- Link the elaborated units of one program (see the module documentation). -/
def link (units : Array Program) : Except String Program := do
  let some first := units[0]? | throw "no translation units"
  let mut comps : Array Composite := first.composites
  let mut enums : Array EnumInfo := first.enums
  -- The composites and enums of the units so far, by key and by tag.
  let mut compByKey : Std.HashMap String Nat := {}
  let mut compByTag : Std.HashMap String Nat := {}
  let mut enumByKey : Std.HashMap String Nat := {}
  let mut globals : Array GlobalVar := #[]
  let mut functions : Array FunctionDecl := #[]
  let mut strings : Array StringData := #[]
  let mut typedefs : Array (String × QualType) := #[]
  let mut fileAsms : Array FileAsm := #[]
  for h : u in [0:units.size] do
    let p := units[u]
    if p.target != first.target then throw s!"unit {u} is for target {p.target}, unit 0 for {first.target}"
    -- The units' own names.
    let own : Std.HashSet String :=
      (p.globals.filter (·.linkage != .external)).foldl (fun s g => s.insert g.symbol)
        ((p.functions.filter (·.linkage == .internal)).foldl (fun s f => s.insert f.symbol)
          (p.strings.foldl (fun s sd => s.insert sd.symbol) {}))
    let sym (s : String) : String := if u > 0 && own.contains s then s!"{s}@{u}" else s
    -- The composite and enum tables: the first unit's entries are kept;
    -- a later unit's are identified with a compatible earlier one.
    let mut cmap : Array Nat := #[]
    let mut emap : Array Nat := #[]
    let mut newComps : Array Nat := #[]
    if u == 0 then
      cmap := (List.range p.composites.size).toArray
      emap := (List.range p.enums.size).toArray
    else
      for h : i in [0:p.composites.size] do
        let c := p.composites[i]
        if i == 0 then cmap := cmap.push 0; continue
        let key := compositeKey p c
        let tagKey := c.tag.map fun t => s!"{c.isUnion} {t}"
        let found := if c.inFunction then none
          else match compByKey[key]? with
            | some j => some j
            | none => match tagKey with
              | some tk =>
                match compByTag[tk]? with
                | some j => if !c.complete || !(comps[j]?.map (·.complete)).getD true then some j else none
                | none => none
              | none => none
        match found with
        | some j =>
          cmap := cmap.push j
          -- An incomplete entry takes the members of a complete one.
          if c.complete && !(comps[j]?.map (·.complete)).getD true then newComps := newComps.push i
        | none =>
          cmap := cmap.push (comps.size + newComps.size)
          newComps := newComps.push i
      for h : i in [0:p.enums.size] do
        let e := p.enums[i]
        match enumByKey[enumKey e]? with
        | some j => emap := emap.push j
        | none => emap := emap.push enums.size; enums := enums.push e
    let r : Remap := { comp := cmap, enum := emap, sym }
    if u > 0 then
      for i in newComps do
        let c := p.composites[i]!
        let c' := { c with members := c.members.map fun m => { m with type := mapQT r m.type } }
        let j := cmap[i]!
        if j < comps.size then comps := comps.set! j c' else comps := comps.push c'
    for h : i in [0:p.composites.size] do
      let c := p.composites[i]
      if i == 0 || c.inFunction then continue
      let j := cmap[i]!
      let c' := comps[j]!
      compByKey := compByKey.insert (compositeKey p c) j
      if let some t := c.tag then
        if c'.complete || !compByTag.contains s!"{c.isUnion} {t}" then
          compByTag := compByTag.insert s!"{c.isUnion} {t}" j
    for h : i in [0:p.enums.size] do
      enumByKey := enumByKey.insert (enumKey p.enums[i]) emap[i]!
    globals := globals ++ p.globals.map (mapGlobal r)
    functions := functions ++ p.functions.map (mapFunction r)
    strings := strings ++ p.strings.map fun sd => { sd with symbol := sym sd.symbol }
    typedefs := typedefs ++ p.typedefs.map fun (n, q) => (n, mapQT r q)
    fileAsms := fileAsms ++ p.fileAsms
  -- External objects: one definition each, declarations elsewhere dropped.
  let mut defined : Std.HashMap String Bool := {}
  for g in globals do
    if g.linkage == .external && g.status != .declaration then
      let strong := !g.attrs.weak
      match defined[g.symbol]? with
      | some true => if strong then throw s!"multiple definition of '{g.symbol}'"
      | _ => if strong || !defined.contains g.symbol then defined := defined.insert g.symbol strong
  let mut keptWeak : Std.HashSet String := {}
  let mut gs : Array GlobalVar := #[]
  for g in globals do
    if g.linkage != .external then gs := gs.push g; continue
    match defined[g.symbol]? with
    | none => if !gs.any (fun x => x.linkage == .external && x.symbol == g.symbol) then gs := gs.push g
    | some strong =>
      if g.status == .declaration then continue
      if g.attrs.weak && (strong || keptWeak.contains g.symbol) then continue
      if g.attrs.weak then keptWeak := keptWeak.insert g.symbol
      gs := gs.push g
  -- Functions: an external definition is kept, inline definitions and
  -- declarations of its symbol are dropped.
  let mut fdefined : Std.HashMap String Bool := {}
  for f in functions do
    if strongFunction f then
      let strong := !f.attrs.weak
      match fdefined[f.symbol]? with
      | some true => if strong then throw s!"multiple definition of '{f.symbol}'"
      | _ => if strong || !fdefined.contains f.symbol then fdefined := fdefined.insert f.symbol strong
  let mut fs : Array FunctionDecl := #[]
  let mut fkeptWeak : Std.HashSet String := {}
  for f in functions do
    if f.linkage == .internal then fs := fs.push f; continue
    match fdefined[f.symbol]? with
    | none =>
      -- Declarations and inline definitions only: one entry per symbol,
      -- an inline definition first.
      if f.body.isSome then
        if !fs.any (fun x => x.linkage == .external && x.symbol == f.symbol && x.body.isSome) then
          fs := (fs.filter fun x => !(x.linkage == .external && x.symbol == f.symbol)).push f
      else if !fs.any (fun x => x.linkage == .external && x.symbol == f.symbol) then fs := fs.push f
    | some strong =>
      if !strongFunction f then continue
      if f.attrs.weak && (strong || fkeptWeak.contains f.symbol) then continue
      if f.attrs.weak then fkeptWeak := fkeptWeak.insert f.symbol
      fs := fs.push f
  return { target := first.target, composites := comps, enums, globals := gs, functions := fs,
           strings, typedefs, fileAsms }

end CFrontend.Link
