/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Basic

/-!
# Text dumps of an elaborated program

`summary` is the human-readable `--emit=summary`. `layout` is the
line-oriented `--emit=layout` that the layout and enum cross-checks read
(`tests/layout/crosscheck.py`); its format is documented in `docs/AST.md`.
-/

namespace LeanCFrontend.Elab

open LeanCFrontend.Ast

/-- A state holding a program's tables, for printing types. -/
def tablesState (opts : Options) (p : Program) : State :=
  { target := opts.target, dialect := opts.dialect, opts, composites := p.composites,
    enums := p.enums }

def intKindSpelling : IntKind → String
  | .bool => "_Bool" | .char => "char" | .schar => "signed char" | .uchar => "unsigned char"
  | .short => "short" | .ushort => "unsigned short" | .int => "int" | .uint => "unsigned int"
  | .long => "long" | .ulong => "unsigned long" | .llong => "long long"
  | .ullong => "unsigned long long"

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
  | .atomicLoad _ o => some s!"load {o.name}"
  | .atomicStore _ _ o => some s!"store {o.name}"
  | .atomicExchange _ _ o => some s!"exchange {o.name}"
  | .atomicRMW op _ _ old o =>
    let n := match op with
      | .arith a .. => arithOpName a
      | .nand .. => "nand"
      | .ptrAdd sz sub => s!"{if sub then "ptr-sub" else "ptr-add"} {sz}"
    some s!"{if old then "fetch-" else ""}{n} {o.name}"
  | .atomicCompareExchange _ _ _ w s f =>
    some s!"compare-exchange{if w then "-weak" else ""} {s.name} {f.name}"
  | .atomicFence o => some s!"fence {o.name}"
  | .atomicSignalFence o => some s!"signal-fence {o.name}"
  | _ => none

mutual
/-- The atomic operations of an expression, in evaluation-tree order. -/
partial def exprAtomics (acc : Array String) (e : Expr) : Array String :=
  let acc := match atomicOpName e.node with
    | some n => acc.push n
    | none => acc
  match e.node with
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ | .atomicFence _ | .atomicSignalFence _ => acc
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x _ _ | .bitField x _ _
  | .vaArg x | .incDec _ _ x _ _ | .ptrIncDec _ _ x _ | .atomicLoad x _ => exprAtomics acc x
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b .. | .ptrCompoundAssign a b _ _
  | .atomicStore a b _ | .atomicExchange a b _ | .atomicRMW _ a b _ _ =>
    exprAtomics (exprAtomics acc a) b
  | .cond c a b | .atomicCompareExchange c a b .. => exprAtomics (exprAtomics (exprAtomics acc c) a) b
  | .call f args _ => args.foldl exprAtomics (exprAtomics acc f)
  | .builtin _ args => args.foldl exprAtomics acc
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
  | .for c st b =>
    let acc := match c with | some x => exprAtomics acc x | none => acc
    let acc := match st with | some x => exprAtomics acc x | none => acc
    stmtAtomics acc b
  | .switch e b => stmtAtomics (exprAtomics acc e) b
  | .case _ _ s | .default s | .label _ s => stmtAtomics acc s
  | .ret (some e) => exprAtomics acc e
  | _ => acc
end

def summary (opts : Options) (file : String) (ndecls : Nat) (p : Program) : String := Id.run do
  let s := tablesState opts p
  let ty (q : QualType) := showQualType s q
  let mut out := s!"translation unit {file}: {ndecls} external declarations\n"
  -- Entry 0 is `__builtin_va_list`'s structure.
  for h : i in [1:p.composites.size] do
    let c := p.composites[i]
    let kw := if c.isUnion then "union" else "struct"
    if !c.complete then
      out := out ++ s!"composite #{i} {kw} {c.tag.getD "<anonymous>"}: incomplete\n"
      continue
    out := out ++ s!"composite #{i} {kw} {c.tag.getD "<anonymous>"}: size {c.size}, align {c.align}" ++
      (if c.packed then ", packed" else "") ++ (if c.hasFlexibleArray then ", flexible array member" else "") ++ "\n"
    for m in c.members do
      let n := m.name.getD "<anonymous>"
      match m.bitField with
      | some b =>
        out := out ++ s!"  {n}: {ty m.type} : {b.width} at byte {m.offset} (unit {b.unitOffset}+{b.unitSize}, bit {b.bitPos})\n"
      | none => out := out ++ s!"  {n}: {ty m.type} at byte {m.offset}\n"
  for h : i in [0:p.enums.size] do
    let e := p.enums[i]
    out := out ++ s!"enum #{i} {e.tag.getD "<anonymous>"}: " ++
      (if e.complete then s!"compatible type {intKindSpelling e.compatible}" else "incomplete") ++
      (if e.fixedUnderlying then " (fixed)" else "") ++ "\n"
    for (n, v) in e.enumerators do out := out ++ s!"  {n} = {v}\n"
  for g in p.globals do
    out := out ++ s!"object {g.name}: {ty g.type}, {linkageName g.linkage} linkage, {statusName g.status}, align {g.align}" ++
      (if g.symbol != g.name then s!", symbol {g.symbol}" else "") ++
      (if g.readOnly then ", read-only" else "") ++
      (if g.threadLocal then ", thread-local" else "") ++
      (match g.tlsModel with | some m => s!", tls model {tlsModelName m}" | none => "") ++ "\n"
    if let some gi := g.init then
      out := out ++ "  data:" ++ String.join (gi.flat.toList.map fun
        | .zeros n => s!" zeros {n}"
        | .int w v => s!" int{w} {v}"
        | .float32 b => s!" f32 0x{String.ofList (Nat.toDigits 16 b)}"
        | .float64 b => s!" f64 0x{String.ofList (Nat.toDigits 16 b)}"
        | .addr sym o => s!" addr {sym}{if o < 0 then toString o else "+" ++ toString o}") ++ "\n"
  for st in p.strings do
    out := out ++ s!"string {st.symbol}: {st.units.size} units of {ty (.ofType (.int st.elem))}\n"
  for f in p.functions do
    out := out ++ s!"function {f.name}: {ty (.ofType (.function f.type))}, {linkageName f.linkage} linkage, {funDefName f.definition}" ++
      (if f.isInline then ", inline" else "") ++ (if f.noreturn then ", noreturn" else "") ++
      (if f.symbol != f.name then s!", symbol {f.symbol}" else "") ++ "\n"
    if let some b := f.body then
      let ops := stmtAtomics #[] b.body
      if !ops.isEmpty then out := out ++ "  atomic operations: " ++ ", ".intercalate ops.toList ++ "\n"
  return out

/-- Member paths of a composite for `offsetof`: named members, and the
members of anonymous members and of untagged nested composites. Ordinary
members give `(path, offset, none)`; bit-fields give their first bit and
their width and signedness. -/
partial def memberPaths (p : Program) (id : CompositeId) (prefix_ : String) (base : Nat) :
    Array (String × Nat × Option (Nat × Bool)) := Id.run do
  let c := p.composites[id]!
  let mut out := #[]
  for m in c.members do
    match m.name, m.bitField with
    | some n, some b =>
      out := out.push (prefix_ ++ n, 8 * (base + b.unitOffset) + b.bitPos, some (b.width, b.signed))
    | some n, none =>
      out := out.push (prefix_ ++ n, base + m.offset, none)
      if let .composite cid := m.type.ty then
        if (p.composites[cid]!).tag.isNone then
          out := out ++ memberPaths p cid (prefix_ ++ n ++ ".") (base + m.offset)
    | none, none =>
      if let .composite cid := m.type.ty then
        out := out ++ memberPaths p cid prefix_ (base + m.offset)
    | none, some _ => pure ()
  return out

def layout (opts : Options) (p : Program) : String := Id.run do
  let t := opts.target
  let mut out := ""
  for h : i in [1:p.composites.size] do
    let c := p.composites[i]
    let some tag := c.tag | continue
    if !c.complete then continue
    let kw := if c.isUnion then "union" else "struct"
    out := out ++ s!"composite {kw} {tag} size {c.size} align {c.align}\n"
    for (path, off, bf) in memberPaths p i "" 0 do
      match bf with
      | none => out := out ++ s!"member {kw} {tag} {path} offset {off}\n"
      | some (w, sg) =>
        out := out ++ s!"bitfield {kw} {tag} {path} bit {off} width {w} signed {if sg then 1 else 0}\n"
  for e in p.enums do
    let some tag := e.tag | continue
    if !e.complete then continue
    let size := (t.intLayout e.compatible).size
    out := out ++ s!"enum {tag} size {size} compatible {intKindSpelling e.compatible}\n"
  for e in p.enums do
    if !e.complete then continue
    let ct := if e.constantsHaveEnumType then intKindSpelling e.compatible else "int"
    for (n, v) in e.enumerators do
      out := out ++ s!"enumerator {n} value {v} type {ct}\n"
  return out

/-- The static data of every defined object, one block per object:
`object SYMBOL SIZE SECTION-KIND`, then one line per flattened item
(`zeros N`, `int W V`, `f32 BITS`, `f64 BITS`, `addr SYMBOL OFFSET`); and
each string literal as `string SYMBOL ELEMSIZE` with its code units. -/
def staticData (opts : Options) (p : Program) : String := Id.run do
  let s := tablesState opts p
  let mut out := ""
  for g in p.globals do
    let size := ((typeLayout s g.type.ty).map (·.size)).getD 0
    let kind := if g.status == .declaration then "undefined"
      else if g.threadLocal then (if g.init.isNone then "tls-zero" else "tls-data")
      else if g.init.isNone then "zero" else if g.readOnly then "rodata" else "data"
    out := out ++ s!"object {g.symbol} {size} {kind}\n"
    if let some gi := g.init then
      for it in gi.flat do
        out := out ++ (match it with
          | .zeros n => s!"  zeros {n}"
          | .int w v => s!"  int {w} {v}"
          | .float32 b => s!"  f32 {b}"
          | .float64 b => s!"  f64 {b}"
          | .addr sym o => s!"  addr {sym} {o}") ++ "\n"
  for st in p.strings do
    let es := (opts.target.intLayout st.elem).size
    out := out ++ s!"string {st.symbol} {es}" ++ String.join (st.units.toList.map (s!" {·}")) ++ "\n"
  return out

end LeanCFrontend.Elab
