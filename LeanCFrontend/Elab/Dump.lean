/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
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
      (if c.packed then ", packed" else "") ++ (if c.transparentUnion then ", transparent" else "") ++
        (if c.mayAlias then ", may_alias" else "") ++ (if c.hasFlexibleArray then ", flexible array member" else "") ++ "\n"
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
  let objectLine (kw : String) (g : GlobalVar) : String :=
    s!"{kw} {g.name}: {ty g.type}, {linkageName g.linkage} linkage, {statusName g.status}, align {g.align}" ++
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
    out := out ++ objectLine "object" g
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
    out := out ++ s!"string {st.symbol}: {st.units.size} units of {ty (.ofType (.int st.elem))}" ++
      (if st.func then " (__func__)" else "") ++ "\n"
  let functionLine (kw : String) (f : FunctionDecl) : String :=
    s!"{kw} {f.name}: {ty (.mk (.function f.type) { const := f.typeQuals.const, volatile := f.typeQuals.volatile } none)}, {linkageName f.linkage} linkage, {funDefName f.definition}" ++
      (if f.isInline then ", inline" else "") ++ (if f.noreturn then ", noreturn" else "") ++
      (if f.symbol != f.name then s!", symbol {f.symbol}" else "") ++
      (match f.align with | some a => s!", align {a}" | none => "") ++
      (if f.attrs.weak then ", weak" else "") ++
      (match f.ownAttrs with | some a => s!", own attributes{attrsSummary a}" | none => "") ++ "\n"
  for f in p.functions do
    out := out ++ functionLine "function" f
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
        out := out ++ "  variably modified parameters: " ++
          ", ".intercalate (vmps.toList.map fun q => s!"{q.var.name}: {ty q.var.type}") ++ "\n"
      let vlas := b.locals.filter (·.type.ty.isVLA)
      if !vlas.isEmpty then
        out := out ++ "  variable length arrays: " ++
          ", ".intercalate (vlas.toList.map fun v => s!"{v.name}: {ty v.type}") ++ "\n"
      let regs := b.locals.filterMap fun v => v.asmRegister.map (v, ·)
      if !regs.isEmpty then
        out := out ++ "  register variables: " ++
          ", ".intercalate (regs.toList.map fun (v, r) => s!"{v.name}: {ty v.type} in {r}") ++ "\n"
      for a in all.filter fun a => a.startsWith "asm" || a.startsWith "pragma " do
        out := out ++ "  " ++ a ++ "\n"
  for g in p.sharedGlobals do out := out ++ objectLine "shared object" g
  for f in p.sharedFunctions do out := out ++ functionLine "shared function" f
  for a in p.fileAsms do out := out ++ s!"file-scope asm {String.quote a.template}\n"
  for pr in p.pragmas do out := out ++ s!"file-scope pragma {String.quote pr.text}\n"
  return out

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
