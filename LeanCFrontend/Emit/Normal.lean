/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Dump
import LeanCFrontend.Elab.StaticInit
import LeanCFrontend.Elab.Fenv
import LeanCFrontend.Float.CView
import LeanCFrontend.Interp.Eval
import LeanCFrontend.Emit.Elementwise
import LeanCFrontend.Emit.TypeNames
import LeanCFrontend.Util.Sort

/-!
# `--emit=decls`: the program's declarations, normalised

A testing aid for the `--emit=c` round trip (PLAN.md, Testing 6): the
objects, functions, composite and enum tables and static data of a program,
printed under the normalisation of `docs/AST.md` (*Idempotence*), so that
the output for a program and for the elaboration of its `--emit=c` output
can be compared line by line. It does not use the `--emit=c` printer.

The normalisation:

- objects and functions are listed in the order of their names: the symbol
  of an external one, and otherwise its symbol mangled as `--emit=c`
  mangles generated names (`x.3` is `x_3`), for an object without numeric
  suffixes (a generated symbol by its base, `x.f.3` is `x`; an `asm` label whole) and numbered among those with the same name (`listedNames`). An object of no linkage (a
  lifted block-scope static, a file-scope compound literal) is listed as
  internal; a tentative definition as a definition, and static data that
  is all zeros (without union selections) as no static data, which is what
  a definition without an initialiser has;
- the string literals, and the objects `--emit=c` generates for them and
  for automatic initialisers (`__str_*`, `__lcf_init*`, `__lcf_zeros*`),
  and the `static const volatile` objects holding constants in the scope of
  `#pragma STDC FENV_ACCESS ON` (`__lcf_fenv*`, `Emit.fenvConst?`), and
  the `volatile` objects that operations in parameter declarators are
  stored to (`Emit.fenvDeclSink`), are not listed; a read of one of the
  constants is printed as its constant, and a store to one of the others as
  the operation stored. An address of a string literal in static data is printed
  as the literal's element type and code units;
- types are printed structurally, without typedef names, with qualifiers
  of an array on its elements, except that a type of more than
  `TypeNames.limit` nodes as a tree is printed by a generated name, `Tk`
  (in the order the listing first reaches them), and defined by a line
  `type Tk = ...` after the bodies (`docs/AST.md`, *Generated type names*);
  as the names follow from what the types print, the listing is the same
  for a program and for the elaboration of its output. Composites and enums are numbered in the
  order the listing first reaches them (`C1`, `E1`): from the objects and
  functions, the composites reached, then the bodies; the others follow,
  sorted by their contents (those with the same contents in their order in
  the table). Tags and enumerator names are not printed. The structure
  `--emit=c` defines to spell GCC's integer types of bit-field widths
  (`__lcf_bits`, `Emit.bitsTypeName`) is not listed;
- an alloca builtin is listed with the builtin's own spelling
  (`Builtin.defaultName`), so the `alloca` spelling, which `--emit=c`
  prints as `__builtin_alloca`, is `__builtin_alloca`;
- the helpers `--emit=c` defines for Clang's elementwise builtins are not
  listed, and a call of one is listed as the builtin, with the
  `fenvAccess` flag for a `_fenv` helper (`Emit.Elementwise.raise`);
- a function with a body has the prototype its body gives (for a K&R or
  `()` definition, of the incoming parameter types);
- a member name `__lcf_kw_x` is `x` (`--emit=c` renames the strict-C
  identifiers that are GNU keywords with macros);
- an object of internal or no linkage named `__lcf__builtin_x` (and so on)
  is listed as `__builtin_x` (`unBuiltinSafe`: `--emit=c` renames objects
  named like builtins, #477);
- static data is the flattened initialiser (`GlobalInit.flat`), with the
  union members the typed initialiser selects;
- an object's explicit alignment (`explicitAlign`) is not printed, only its
  alignment: `--emit=c` declares every object with an explicit alignment,
  and one whose alignment an aligned typedef it does not spell gives, with
  an `aligned` attribute of the object's alignment, so the output's
  objects have explicit alignments equal to their alignments.
-/

namespace LeanCFrontend.Emit.Normal

open LeanCFrontend.Ast

/-- The mangling of generated names (`docs/AST.md`, *Names*). -/
def mangle (s : String) : String :=
  let r := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  let r := if s.startsWith "." then "_" ++ r else r
  match r.toList with
  | c :: _ => if c.isDigit then "_" ++ r else r
  | [] => "_"

structure St where
  comps : Std.HashMap Nat Nat := {}
  compOrder : Array Nat := #[]
  enums : Std.HashMap Nat Nat := {}
  enumOrder : Array Nat := #[]
  /-- The memo of the types printed by name (`TypeNames.query`). -/
  tmemo : Squash (TypeNames.Memo .decls) := default
  /-- The memo of the sorting keys' classes (`shallowKey`). -/
  kmemo : Squash (TypeNames.Memo .key) := default
  /-- The memo of the pairs of types compared (`TypeNames.samePrint`). -/
  pmemo : Squash (TypeNames.PMemo true) := default
  /-- The numbers of the types printed by name (`T1`, `T2`, ..., in the
  order the listing first reaches them), by hash (`Info.classHex`): two
  types with the same hash that print differently get different numbers. -/
  tnums : Std.HashMap String (Array Nat) := {}
  /-- Their definitions, `type Tk = ...`, by number (from 1): empty until
printed (`decls`), and each type's representative, for printing it. -/
  tdefs : Array String := #[]
  treps : Array (CType × Quals) := #[]
  /-- Printing a sorting key (`shallowKey`): a type printed by name is
  printed as its hash without the numbers of the composites and enums in it
  (`TypeNames.Mode.key`), and not numbered. -/
  keyMode : Bool := false

abbrev N := StateM St

def compRef (id : Nat) : N String := do
  if id == 0 then return "va_list"
  let s ← get
  match s.comps[id]? with
  | some k => return s!"C{k}"
  | none =>
    let k := s.compOrder.size + 1
    set { s with comps := s.comps.insert id k, compOrder := s.compOrder.push id }
    return s!"C{k}"

def enumRef (id : Nat) : N String := do
  let s ← get
  match s.enums[id]? with
  | some k => return s!"E{k}"
  | none =>
    let k := s.enumOrder.size + 1
    set { s with enums := s.enums.insert id k, enumOrder := s.enumOrder.push id }
    return s!"E{k}"

def qualStr (q : Quals) : String :=
  (if q.const then "const " else "") ++ (if q.volatile then "volatile " else "") ++
    (if q.restrict then "restrict " else "") ++ (if q.mayAlias then "may_alias " else "")

/-- The `TypeNames.Info` of `t` met with the qualifiers `qs`, through the
memo `St.tmemo`. -/
def typeInfo (t : CType) (qs : Quals) : N TypeNames.Info := do
  let S ← modifyGet fun s => (s.tmemo, { s with tmemo := default })
  let (S, i) := TypeNames.query S t qs
  modify fun s => { s with tmemo := S }
  return i.1

/-- `typeInfo` for a sorting key (`St.keyMode`), through `St.kmemo`. -/
def keyInfo (t : CType) (qs : Quals) : N TypeNames.Info := do
  let S ← modifyGet fun s => (s.kmemo, { s with kmemo := default })
  let (S, i) := TypeNames.query S t qs
  modify fun s => { s with kmemo := S }
  return i.1

/-- Whether `a` met with `qa` prints as `b` met with `qb`, through the memo
`St.pmemo`. -/
def samePrint (a : CType) (qa : Quals) (b : CType) (qb : Quals) : N Bool := do
  let S ← modifyGet fun s => (s.pmemo, { s with pmemo := default })
  let (S, r) := TypeNames.samePrint S a qa b qb
  modify fun s => { s with pmemo := S }
  return r.1

mutual
/-- A type, structurally (`tyS`), except that a type whose tree has more
than `TypeNames.limit` nodes that is named (`TypeNames.Info.named`) is printed by name, `Tk`, the `k`-th such type
the listing reaches, defined by a line `type Tk = ...` after the listing
(`docs/AST.md`, *Generated type names*). A type of at most
`TypeNames.limit` nodes as a tree is printed by `tyS` alone. -/
partial def ty (q : QualType) (extra : Quals := {}) : N String :=
  if TypeNames.big q.ty then tyBig q extra false else tyS q extra

/-- A type of more than `TypeNames.limit` nodes as a tree, by name if it
is named (and not `root`, the type being defined). -/
partial def tyBig (q : QualType) (extra : Quals) (root : Bool) : N String := do
  let qs := q.quals.union extra
  if !root then
    let keyMode ← modifyGet fun s => (s.keyMode, s)
    let i ← if keyMode then keyInfo q.ty qs.printed else typeInfo q.ty qs.printed
    if i.tree ≤ TypeNames.limit then return ← tyS q extra
    if i.named true then
      let hex := i.classHex
      if keyMode then return s!"T#{hex}"
      let ks ← modifyGet fun s => (s.tnums.getD hex #[], s)
      for k in ks do
        if let some (t', qs') ← modifyGet (fun s => (s.treps[k - 1]?, s)) then
          if ← samePrint t' qs' q.ty qs.printed then return s!"T{k}"
      -- (Its definition is printed later, `decls`: a chain of such types
      -- may be as deep as the program's types.)
      -- (Each table is taken out of the state before it is extended, so
      -- that it is not shared, and copied.)
      let (nums, defs, reps) ← modifyGet fun s =>
        ((s.tnums, s.tdefs, s.treps), { s with tnums := {}, tdefs := #[], treps := #[] })
      let k := defs.size + 1
      modify fun s => { s with tnums := nums.insert hex (ks.push k), tdefs := defs.push "", treps := reps.push (q.ty, qs.printed) }
      return s!"T{k}"
  match q.ty with
  | .array e n =>
    let len := match n with
      | .fixed k => toString k
      | .incomplete => ""
      | .variable _ | .unspecified => "*"
    return s!"[{len}]" ++ (← tyBig e qs false)
  | .pointer p => return qualStr qs ++ "*" ++ (← tyBig p {} false)
  | .function f =>
    let ps ← f.params.mapM (tyBig · {} false)
    let ps := ps ++ (if f.variadic then ["..."] else [])
    let proto := if f.prototyped then "" else "unprototyped "
    return qualStr qs ++ s!"{proto}fn({", ".intercalate ps}) -> {← tyBig f.ret {} false}"
  | .atomic b _ _ => return qualStr qs ++ "_Atomic(" ++ (← tyBig (.ofType b) {} false) ++ ")"
  | _ => tyS q extra

/-- A type, structurally. -/
partial def tyS (q : QualType) (extra : Quals := {}) : N String := do
  let qs := q.quals.union extra
  match q.ty with
  | .array e n =>
    let len := match n with
      | .fixed k => toString k
      | .incomplete => ""
      | .variable _ | .unspecified => "*"
    return s!"[{len}]" ++ (← tyS e qs)
  | .pointer p => return qualStr qs ++ "*" ++ (← tyS p)
  | .function f => return qualStr qs ++ (← funTyS f)
  | .void => return qualStr qs ++ "void"
  | .int k => return qualStr qs ++ Elab.intKindSpelling k
  | .enum id => return qualStr qs ++ (← enumRef id)
  | .float .float => return qualStr qs ++ "float"
  | .float .double => return qualStr qs ++ "double"
  | .float .longDouble => return qualStr qs ++ "long double"
  | .complex .float => return qualStr qs ++ "float _Complex"
  | .complex .double => return qualStr qs ++ "double _Complex"
  | .complex .longDouble => return qualStr qs ++ "long double _Complex"
  | .composite id => return qualStr qs ++ (← compRef id)
  | .nullptr => return qualStr qs ++ "nullptr_t"
  | .atomic b _ _ => return qualStr qs ++ "_Atomic(" ++ (← tyS (.ofType b)) ++ ")"

partial def funTyS (f : FunType) : N String := do
  let ps ← f.params.mapM (tyS ·)
  let ps := ps ++ (if f.variadic then ["..."] else [])
  let proto := if f.prototyped then "" else "unprototyped "
  return s!"{proto}fn({", ".intercalate ps}) -> {← tyS f.ret}"

/-- A function type (`ty`). -/
partial def funTy (f : FunType) : N String :=
  ty (.ofType (.function f))
end

def symAttrs (a : SymbolAttrs) : String :=
  (match a.sectionName with
   | some s => s!" section={s.quote}"
   | none => "") ++
  (match a.aliasOf with
   | some s => s!" alias={s.quote}"
   | none => "") ++
  (if a.weak then " weak" else "") ++
  (match a.visibility with
   | some v => s!" visibility={reprStr v}"
   | none => "") ++
  (if a.used then " used" else "")

/-- What a program is normalised with: the names of its string literals
(the program's own, or the `__str_*` objects of an `--emit=c` output), with
their element types and code units. -/
structure Strings where
  map : Std.HashMap String (IntKind × Array Nat) := {}

def isGenerated (g : GlobalVar) : Bool :=
  g.linkage != .external &&
  (g.name.startsWith "__str_" || g.name.startsWith "__lcf_init" || g.name.startsWith "__lcf_zeros" ||
    g.name.startsWith "__lcf_fenv")

/-- The constant of a `__lcf_fenv` object (`Emit.fenvConst?`). -/
def fenvConstOf (p : Program) (sym : String) : Option Expr :=
  if !sym.startsWith "__lcf_fenv" then none else
  match p.globals.find? (·.symbol == sym) with
  | some g =>
    if g.linkage == .external || !g.type.quals.volatile || !g.type.quals.const then none else
    match g.init with
    | some { typed := .scalar e, .. } => if Elab.Fenv.pureConst e then some e else none
    | _ => none
  | none => none

/-- An operand of an operation with the `fenvAccess` flag: a constant
expression (`Elab.Fenv.pureConst`), or a read of the `__lcf_fenv` object
`--emit=c` prints for one, is its value. -/
def fenvOperand (p : Program) (t : Target) (x : Expr) : Expr :=
  let y := match x.node with
    | .conv .lvalue (.mk (.var (.global s _)) _ _ _) _ _ _ => (fenvConstOf p s).getD x
    | _ => x
  if !Elab.Fenv.pureConst y then x else
  let ty := x.ty.unqual
  match (Elab.evalArithV (Elab.layoutState { target := t } p) (.ofAst y)).run false with
  | .ok (.int v, _) => .mk (.intConst v) ty .rvalue x.loc
  | .ok (.flt b, _) => .mk (.floatConst b) ty .rvalue x.loc
  | .ok (.cpx re im, _) => .mk (.complexConst re im) ty .rvalue x.loc
  | .error _ => x

/-- The `fenvAccess` flag, printed. -/
def fenvStr (fe : Bool) : String := if fe then ".fenv" else ""
/-- The `buffer` flag of an atomic node on the object `obj`, compared only
for an object of integer or pointer type: of another type (`_Atomic
float`, a structure), the output spells any of these operations with an
order as a generic builtin, which is a buffer form (docs/AST.md, *Round
trips*). -/
def bufStr (b : Bool) (obj : Expr) : String :=
  let t := obj.ty.ty.nonAtomic
  if b && (t.isInteger || t.isPointer) then ".buffer" else ""

def strings (p : Program) : Strings := Id.run do
  let mut m : Std.HashMap String (IntKind × Array Nat) := {}
  for s in p.strings do m := m.insert s.symbol (s.elem, s.units)
  for g in p.globals do
    if g.linkage != .external && (g.name.startsWith "__str_" || g.name.startsWith "__lcf_init") then
      if let .array e (.fixed n) := g.type.ty then
        if let .int k := e.ty then
          -- The code units, from the flattened initialiser.
          let items := (g.init.map (·.flat)).getD #[]
          let bytes := items.foldl (fun a it => a + match it with
            | .zeros z => z
            | .int w _ => w
            | _ => 0) 0
          let es := max 1 (bytes / max n 1)
          let mut us : Array Nat := #[]
          for it in items do
            match it with
            | .zeros z => us := us ++ Array.replicate (z / es) 0
            | .int _ v => us := us.push v
            | _ => pure ()
          m := m.insert g.symbol (k, (us.extract 0 n) ++ Array.replicate (n - min n us.size) 0)
  return { map := m }

/-- `s` without trailing `_N` suffixes. -/
def stripSuffixes (s : String) : String := Id.run do
  let mut parts := s.splitOn "_"
  while parts.length > 1 && (parts.getLast?.map fun t => !t.isEmpty && t.all Char.isDigit).getD false do
    parts := parts.dropLast
  return "_".intercalate parts

/-- A name without the `__lcf` prefix that `--emit=c` gives a declaration
named like a builtin (`__lcf__builtin_x` is `__builtin_x`;
`Emit.builtinSafe`, #477). -/
def unBuiltinSafe (n : String) : String :=
  let m := (n.drop 5).toString
  if n.startsWith "__lcf" && (["__builtin_", "__sync_", "__atomic_", "__c11_atomic_"].any fun p => m.startsWith p) then m
  else n

/-- The names objects and functions are listed by: an external one's
symbol; an internal function's symbol, mangled; and for an object of
internal or no linkage, its symbol mangled without numeric suffixes, and
a generated one (of no linkage) by its base (`x.f.3`, `x_3` and the `x_3_1` that
elaborating the output's `x_3` again in a block gives are all `x`), numbered among the objects with that name in the order
of the program (`x#0`, `x#1`); lifted statics of variably modified type are
numbered separately (`x#v0`). -/
def listedNames (p : Program) : Std.HashMap String String := Id.run do
  let mut m : Std.HashMap String String := {}
  for f in p.functions do
    m := m.insert f.symbol (if f.linkage == .external then f.symbol else mangle f.symbol)
  let mut count : Std.HashMap String Nat := {}
  for g in p.globals do
    if g.linkage == .external then m := m.insert g.symbol g.symbol
    else if !m.contains g.symbol then
      -- A lifted block-scope static of variably modified type is declared
      -- in its function by the output (`vmStatic`), so it comes after the
      -- others there: such objects are numbered among themselves (`x#v0`).
      -- A generated symbol by its base, as `--emit=c` names it (a lifted
      -- `x.f.3` is `x`, qualified by its owner, `docs/AST.md`, *What typing
      -- makes*; the output's file-scope `x` is `x`): an object of no
      -- linkage, which has no `asm` label (refused on a block-scope
      -- object, `unsupported.asm-label`), not one of internal linkage,
      -- whose label is kept whole (`lab.first` is `lab_first`).
      let generated := g.linkage == .none
      let base := match g.symbol.splitOn "." with
        | b :: _ :: _ => if b.isEmpty || !generated then g.symbol else b
        | _ => g.symbol
      let b := unBuiltinSafe (stripSuffixes (mangle base))
      let b := if g.type.ty.isVM then b ++ "#v" else b
      let k := count.getD b 0
      count := count.insert b (k + 1)
      m := m.insert g.symbol (if g.type.ty.isVM then s!"{b}{k}" else s!"{b}#{k}")
  return m

def symName (ext : Std.HashMap String String) (sym : String) : String :=
  ext.getD sym (mangle sym)

def target (ext : Std.HashMap String String) (strs : Strings) (sym : String) : String :=
  match strs.map[sym]? with
  | some (k, us) => s!"string {Elab.intKindSpelling k} {us.toList}"
  | none => symName ext sym

def dataItem (ext : Std.HashMap String String) (strs : Strings) : DataItem → String
  | .zeros n => s!"zeros {n}"
  | .int w v => s!"int {w} {v}"
  | .float32 b => s!"float32 {b.toNat}"
  | .float64 b => s!"float64 {b.toNat}"
  | .float80 b => s!"float80 {b.toNat}"
  | .float128 b => s!"float128 {b.toNat}"
  | .addr s o => s!"addr {target ext strs s} {o}"
  | .labelAddr f l => s!"label {symName ext f} {l}"

def tlsName : TlsModel → String
  | .globalDynamic => "global-dynamic" | .localDynamic => "local-dynamic"
  | .initialExec => "initial-exec" | .localExec => "local-exec"

/-- The prototype a function is listed with. -/
def listedType (f : FunctionDecl) : FunType :=
  match f.body with
  | some b =>
    if f.type.prototyped && !b.knr || Elab.knrKeepsPrototype f.type b then f.type
    else
      let kf := Elab.knrForm b
      .mk f.type.ret (b.params.toList.map fun p => (Elab.knrPrototypeParam kf p).withQuals {}) f.type.variadic true
  | none => f.type

/-- The union members a static initialiser selects, by path (member and
element indices), which the flattened data does not show. -/
partial def unionSels (path : String) : StaticInit → List String
  | .union i v => s!"{path}:{i}" :: unionSels s!"{path}.{i}" v
  | .struct ms | .array ms =>
    (List.range ms.size).flatMap fun j => unionSels s!"{path}.{j}" ms[j]!
  | _ => []

def objectLines (ext : Std.HashMap String String) (strs : Strings) (g : GlobalVar) : N (Array String) := do
  let link := if g.linkage == .external then "external" else "internal"
  let status := match g.status with
    | .declaration => "declaration"
    | _ => "definition"
  let tls := if g.threadLocal then " thread-local" else ""
  let model := match g.tlsModel with
    | some m => s!" tls-model={tlsName m}"
    | none => ""
  let ro := if g.readOnly then " read-only" else ""
  let mut out := #[s!"object {symName ext g.symbol} {link} {status} align {g.align}{tls}{model}{ro}{symAttrs g.attrs} : {← ty g.type}"]
  if let some gi := g.init then
    let us := unionSels "" gi.typed
    -- All zeros, as a definition without an initialiser (tentative, or a
    -- block-scope static) is.
    unless us.isEmpty && gi.flat.all (· matches .zeros _) do
      for it in gi.flat do out := out.push ("  " ++ dataItem ext strs it)
    if !us.isEmpty then out := out.push s!"  unions {us}"
  return out

/-- A name (an `asm` operand's, or a C name of a symbol) without
`--emit=c`'s `__lcf_kw_` prefix, or its `__lcf` prefix before a builtin's
spelling (`unBuiltinSafe`). -/
def unKw (n : String) : String :=
  if n.startsWith "__lcf_kw_" then (n.drop 9).toString else unBuiltinSafe n

def functionLine (ext : Std.HashMap String String) (f : FunctionDecl) : N String := do
  let link := match f.linkage with
    | .external => "external"
    | _ => "internal"
  let defn := Elab.funDefName f.definition
  let flags := (if f.isInline then " inline" else "") ++ (if f.noreturn then " noreturn" else "") ++
    (if f.alwaysInline then " always_inline" else "") ++
    (if f.noinline then " noinline" else "") ++
    (match f.align with
     | some a => s!" align {a}"
     | none => "") ++
    -- The qualifiers of the function type it is declared with (#384).
    (if f.typeQuals.const then " type-const" else "") ++
    (if f.typeQuals.volatile then " type-volatile" else "")
  return s!"function {symName ext f.symbol} {link} {defn}{flags}{symAttrs f.attrs} : {← funTy (listedType f)}"

def compLines (c : Composite) : N (Array String) := do
  let kw := if c.isUnion then "union" else "struct"
  let mut out := #[s!"{kw} size {c.size} align {c.align}{if c.packed then " packed" else ""}{if c.transparentUnion then " transparent" else ""}{if c.mayAlias then " may_alias" else ""}{if c.complete then "" else " incomplete"}"]
  for m in c.members do
    let bf := match m.bitField with
      | some b => s!" bit-field unit {b.unitOffset} {b.unitSize} bit {b.bitPos} width {b.width} signed {b.signed}"
      | none => ""
    -- `--emit=c` renames a member named like a GNU keyword by a macro.
    let n := (m.name.getD "-").replace "__lcf_kw_" ""
    out := out.push s!"  member {n} offset {m.offset} align {m.align}{bf} : {← ty m.type}"
  return out

def enumLines (e : EnumInfo) : Array String :=
  #[s!"enum {Elab.intKindSpelling e.compatible}{if e.fixedUnderlying then " fixed" else ""}{if e.constantsHaveEnumType then " typed-constants" else ""}{if e.complete then "" else " incomplete"} values {(e.enumerators.map (·.2)).toList}"]

/-- A key for sorting the composites the listing does not reach: their
contents, with the composites they refer to left unnamed (numbered in the
key's own order, and not by their numbers in the table, which elaborating
`--emit=c`'s output may change; as are those in a type printed by name,
`TypeNames.Mode.key`). With the memo of the keys' classes, which the keys
share. -/
def shallowKey (c : Composite) (K : Squash (TypeNames.Memo .key)) : String × Squash (TypeNames.Memo .key) :=
  Id.run do
    let mut K := K
    let mut ms : Array String := #[]
    for m in c.members do
      let (t, st) := (ty m.type).run { keyMode := true, kmemo := K }
      K := st.kmemo
      ms := ms.push s!"{m.name} {m.offset} {m.bitField.map (·.bitPos)} {t}"
    return (s!"{c.isUnion} {c.size} {c.align} {c.packed} {c.transparentUnion} {c.mayAlias} " ++ " ".intercalate ms.toList, K)

/-! ## Function bodies

The bodies of the functions a program defines, under the normalisation of
`docs/AST.md` (*Idempotence*), printed one statement per line:

- locals and parameters are named by their order of first use (`v1`, `v2`,
  ...; parameters first, in order), and the locals of a block are listed
  after its statements, sorted by these names (declarations move to the
  start of their block in the output);
- blocks without locals are spliced into the enclosing sequence, so a
  sub-statement printed as a block is the statement; null statements are
  dropped;
- an initialisation (`Stmt.init`, and the initialisation steps of a
  compound literal) is printed as the assignments the output performs
  (a declaration without an initialiser, an `init` with no steps, is
  `uninit v` where it is, unless only entering its block reaches it,
  `dropLeadingUninit`): a
  store as an assignment to the subobject, a zero step as an assignment of
  zero (a scalar) or as a zeroing of the subobject (an aggregate; the
  output's `__builtin_memcpy` from a zero object is the same), a string as
  the copy of its code units, without trailing zeros (the output's
  `__builtin_memcpy` from its `__lcf_init` object is the same). A compound
  literal is the comma expression of these steps, then its object;
- a constant `sizeof` or `_Alignof` is printed with its operand type and
  value, unless `--emit=c` prints it as its value
  (`Elab.typeQuerySpelled`: a `[*]` bound, or for `_Alignof` an
  alignment of an aligned type), and then as that integer constant; a
  `sizeof` of a variable length array type with its operand type and size
  expression;
- a null pointer constant's implicit conversion to the type of the other
  operand of a comparison or arm of a conditional is dropped, as
  `--emit=c` prints the bare constant (whose type may be completed
  earlier in the output: `(void *)0 == &a` before `int a[2];`);
- conversions are printed as casts to their type, without their kind, and
  a conversion to the operand's own type (ignoring qualifiers, alignments
  of aligned types and whether a function type has a prototype) is dropped,
  and so is the promotion of a bit-field's value to GCC's type of its width
  (`IntKind.bits`) under a conversion to another type; an integer conversion or
  negation of an integer constant, a negation of a floating constant, and a
  shift, `|` or `-` of integer constants whose result is in the range of
  its type (the 128-bit constants `--emit=c` builds from halves, and the
  most negative ones it prints as `(-M) - 1`), are folded;
- a K&R parameter whose type changes is an incoming parameter of the
  promoted type and a local initialised from it on entry, and a call
  without a prototype to a function the output declares with one converts
  each argument whose type differs to its parameter's type
  (`Emit.callArgs`); `main`'s implicit `return 0` is dropped when it ends
  the body;
- objects and functions are named as in the declaration listing, string
  literals by their contents; composites by their numbers there.
-/


/-- An extended `asm` template with `__lcf_kw_` dropped from its operand
references `%[NAME]` (with modifiers, `%x[NAME]`), and nowhere else. -/
def unKwRefs (t : String) : String := Id.run do
  let cs := t.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let ch := cs[i]!
    out := out.push ch
    i := i + 1
    if ch != '%' then continue
    if cs[i]? == some '%' then out := out.push '%'; i := i + 1; continue
    while (cs[i]?.any Char.isAlpha) do out := out.push cs[i]!; i := i + 1
    if cs[i]? == some '[' then
      out := out.push '['; i := i + 1
      if String.ofList (cs.extract i (i + 9)).toList == "__lcf_kw_" then i := i + 9
  return out

/-- The type of the function the callee `fn` designates or points to,
as listed (`Emit.printedCalleeFun?`, with `listedType`). -/
partial def listedCalleeFun? (p : Program) (fn : Expr) : Option FunType :=
  match fn.node with
  | .conv .functionDecay g _ _ _ | .addrOf g => designated g
  | .conv .lvalue (.mk (.var (.global sym n)) _ _ _) _ _ _ =>
    let g? : Option GlobalVar := match n with
      | some nm => p.sharedGlobals.find? (·.name == nm)
      | none => p.globals.find? (·.symbol == sym)
    match (g?.map (·.type.ty) : Option CType) with
    | some (.pointer (.mk (.function pt) _ _)) => some pt
    | _ => none
  | .conv .pointerToPointer d false _ _ => listedCalleeFun? p d
  | _ => none
where
  designated (g : Expr) : Option FunType :=
    match g.node with
    | .var (.global sym n) =>
      let fd? : Option FunctionDecl := match n with
        | some n => p.sharedFunctions.find? (·.name == n)
        | none => p.functions.find? (·.symbol == sym)
      fd?.map listedType
    | .deref x _ => listedCalleeFun? p x
    | _ => none

/-- The prototype a call without one is checked against in the output
(`Emit.printedFunType`): a function's listed type, when it has a prototype
there. -/
def callArgs (p : Program) (fn : Expr) (args : Array Expr) (ft : FunType) : Array Expr := Id.run do
  if ft.prototyped then return args
  let some pt := listedCalleeFun? p fn | return args
  if !pt.prototyped || pt.variadic || pt.params.length != args.size then return args
  -- (Not when the output calls it through a cast, `printerCallee`.)
  if TypeNames.calleeCast ft pt (args.map (·.ty.ty)) then return args
  return (args.zip pt.params.toArray).map fun (a, q) =>
    let q := q.valueType
    if a.ty.ty.same q.ty then a else .mk (.conv .cast a true false []) q .rvalue a.loc

/-- The callee of a call (of type `ft`) as listed: the function a direct
call names, or the callee that the output calls through a cast to the
pointer to `ft` because it declares it with another type, a compatible
one (`TypeNames.calleeCast`, `Emit.castCallee?`, #398): `((int (*)())f)(1,
2)` is listed as the call `f(1, 2)` is. A cast to an incompatible type
(`((void (*)(int))f)(n)` of `int f(int)`), which the output does not
add, stays. -/
def printerCallee (t : Target) (p : Program) (fn : Expr) (args : Array Expr) (ft : FunType) : Expr :=
  let direct (d : Expr) : Expr := match d.node with
    | .conv .functionDecay g _ _ _ => g
    | .conv .pointerToPointer (.mk (.conv .functionDecay g _ _ _) _ _ _) false _ _ => g
    | _ => d
  match fn.node, fn.ty.ty with
  | .conv .functionDecay g _ _ _, _ => g
  | .conv .pointerToPointer d true _ _, .pointer (.mk (.function cft) _ _) =>
    match listedCalleeFun? p d with
    | some lt =>
      let st := Elab.layoutState { target := t } p
      if (CType.function cft).same (.function ft) && Elab.compatibleFun st lt cft &&
          TypeNames.calleeCast ft lt (args.map (·.ty.ty)) then direct d else fn
    | none => fn
  | _, _ => fn

def isMainRet (f : FunctionDecl) (s : Stmt) : Bool :=
  f.name == "main" && f.type.ret.ty == .int .int &&
    (match s with
     | .ret (some e) | .vlaExit _ (.ret (some e)) => (match e.node with
       | .intConst 0 => true
       | _ => false)
     | _ => false)

def sameLoose (a b : CType) : Bool :=
  -- (`TypeNames.sameNoAlign`: the types without their alignments, compared
  -- without building them, `CType.dropAlign`, which is exponential on
  -- shared types.)
  match a, b with
  | .pointer (.mk (.function (.mk r ps v p)) q _), .pointer (.mk (.function (.mk r' ps' v' p')) q' _) =>
    q.printed == q'.printed && TypeNames.sameNoAlignQ r r' && (!p || !p' ||
      (ps.length == ps'.length && (ps.zip ps').all (fun (x, y) => TypeNames.sameNoAlignQ x y) && v == v'))
  | a, b => TypeNames.sameNoAlign a b

structure BCtx where
  p : Program
  t : Target
  ext : Std.HashMap String String
  strs : Strings
  vars : Std.HashMap String LocalVar
  /-- Locals named as others (`splitParams`). -/
  alias : Std.HashMap String String := {}
  /-- The split parameters that stand for a volatile one, whose volatile
  views (`volatileView?`) are read back as the parameter. -/
  volatileViews : Std.HashSet String := {}

structure BSt where
  n : St
  names : Std.HashMap String String := {}
  next : Nat := 1

abbrev B := ReaderT BCtx (StateM BSt)

def liftN {α : Type} (x : N α) : B α := do
  -- (Taken out of the state, so that its memo is not shared and copied.)
  let n ← modifyGet fun s => (s.n, { s with n := {} })
  let (a, n) := x.run n
  modify fun s => { s with n }
  return a

/-- Whether a statement holds a label, a `case` or a `default` label: a
place a jump may enter. -/
partial def holdsLabel : Stmt → Bool
  | .label .. | .case .. | .default _ => true
  | .block _ ss => ss.any holdsLabel
  | .ite _ t e => holdsLabel t || holdsLabel e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => holdsLabel b
  | _ => false

/-- A body with the declarations without initialisers (`init x #[]`) that
only entering the block reaches dropped: those with no label before them
in the body (in the statements before them, at any depth), and those
directly after the `vmDecl` of their object (null statements and pragmas
aside), whose scope begins there. Reaching one of them is entering the
block (or the object's scope), which makes the object's value
indeterminate anyway: `--emit=c` declares objects at the start of their
block, the objects it adds after the bounds of the parameters' types, and
a variably modified object at its `vmDecl`, with its initialiser assigned
after. Every other one is listed where it is (`uninit v`): a jump back to
a label before it reaches it again. -/
def dropLeadingUninit (ss : Array Stmt) : Array Stmt := Id.run do
  let mut out := #[]
  let mut leading := true
  let mut vm : Option String := none
  for s in ss do
    match s with
    | .init n steps =>
      if steps.isEmpty && (leading || vm == some n) then continue
      vm := none
    | .null | .pragma _ => pure ()
    | .vmDecl n => vm := some n
    | s => vm := none; if holdsLabel s then leading := false
    out := out.push s
  return out

def localName (n : String) : B String := do
  let n := ((← read).alias[n]?).getD n
  let s ← get
  match s.names[n]? with
  | some k => return k
  | none =>
    let k := s!"v{s.next}"
    set { s with names := s.names.insert n k, next := s.next + 1 }
    return k

def tyB (q : QualType) : B String := liftN (ty q.unqual)

def trimZeros (us : Array Nat) : Array Nat := Id.run do
  let mut n := us.size
  while n > 0 && us[n - 1]! == 0 do n := n - 1
  return us.extract 0 n

/-- The type of the subobject at `path` of an object of type `t`. -/
def pathType (p : Program) (t : QualType) (path : Array SubobjectStep) : QualType := Id.run do
  let mut q := t
  for st in path do
    match st, q.ty with
    | .member cid i, _ =>
      match p.composites[cid]? >>= (·.members[i]?) with
      | some m => q := m.type
      | none => pure ()
    | .element _, .array e _ => q := e
    | _, _ => pure ()
  return q

/-- Whether `x` is a string literal's array: the literal, or the
`__str_*` object an output holds it in. -/
def isStringArray (c : BCtx) (x : Expr) : Bool :=
  match x.node with
  | .stringLit _ => true
  | .var (.global g _) => (c.p.globals.find? (·.symbol == g)).any (·.name.startsWith "__str_")
  | _ => false

/-- `*(volatile T *)&v` for a local `v` of variably modified type `T`, a
volatile access to `v`: how `--emit=c` reads a split volatile parameter in
the declarators of later parameters. -/
def volatileView? (e : Expr) : Option String :=
  match e.node with
  | .deref (.mk (.conv _ (.mk (.addrOf (.mk (.var (.local n)) vt _ _)) _ _ _) _ _ _) _ _ _) _ =>
    if e.ty.quals.volatile && !vt.quals.volatile && e.ty.ty == vt.ty then some n else none
  | _ => none

/-- `(long double)__builtin_round((double)x)` for a binary64 `long double`
(`Target.longDouble64`), `x` a `long double`: how `--emit=c` prints
`__builtin_roundl(x)` and the other roundings (`Builtin.toIntegral`) there,
where both conversions are exact. Given the outer conversion's operand `x`
and type `ty`, the rounding of the `long double` operand. -/
def ldbl64Rounding? (c : BCtx) (x : Expr) (ty : QualType) : Option Expr :=
  if !c.t.longDouble64 || ty.ty != .float .longDouble || x.ty.ty != .float .double then none else
  match x.node with
  | .builtin (.toIntegral op) #[a] _ fe =>
    match a.node with
    | .conv _ y _ _ _ =>
      if y.ty.ty == .float .longDouble then
        some (.mk (.builtin (.toIntegral op) #[y] ((Builtin.toIntegral op).defaultName ++ "l") fe) ty.unqual .rvalue x.loc)
      else none
    | _ => none
  | _ => none

/-- Whether `x` is the decay or the address of a designator of a function
(`.var` of a global) and `t` the pointer to a function type compatible with
the designator's that adds nothing to it: their composite (C11 6.2.7p3) is
the designator's type, so the conversion changes no size the program may
use (a cast of `int (*f(void))[]` to `int (*(*)(void))[3]` is kept: it
sets the stride of the pointer `f` returns). -/
def retypedFnConv (c : BCtx) (x : Expr) (t : CType) : Bool :=
  let g? := match x.node with
    | .conv .functionDecay g _ _ _ | .addrOf g => some g
    | _ => none
  match g?, t with
  | some g, .pointer (.mk (.function cft) _ _) =>
    match g.node, g.ty.ty with
    | .var (.global ..), .function gft =>
      let st := Elab.layoutState { target := c.t } c.p
      Elab.compatibleFun st gft cft &&
        (CType.function (Elab.compositeFun st gft cft)).same (.function gft)
    | _, _ => false
  | _, _ => false

/-- The expression with conversions simplified (see above). -/
partial def simp (c : BCtx) (e : Expr) : Expr :=
  match e with
  -- A constant `sizeof` or `_Alignof` that `--emit=c` prints as its value.
  | .mk (.sizeofType t v _) ty cat loc | .mk (.alignofType t v _) ty cat loc =>
    if Elab.typeQuerySpelled (e.node matches .alignofType ..) t then e
    else .mk (.intConst v) ty cat loc
  -- `--emit=c` prints a `vlaSizeof` as its size expression.
  | .mk (.vlaSizeof _ sz) _ _ _ => simp c sz
  | .mk (.conv k x fc fa rp) ty cat loc =>
    let x := simp c x
    -- A bit-field's value promoted to GCC's type of its width
    -- (`IntKind.bits`), then converted to another type: `--emit=c` prints
    -- the promotion implicitly, so the cast applies to the value itself.
    let x := match x.node, x.ty.ty, ty.ty with
      | .conv .intPromotion y _ _ _, .int (.bits ..), t => if sameLoose x.ty.ty t then x else y
      | _, _, _ => x
    if k != .toVoid && sameLoose x.ty.ty ty.ty then x
    -- The decay or the address of a function converted to the pointer to a
    -- type compatible with the function's: `--emit=c` prints a reference
    -- whose type is not the one the output declares the function with
    -- through such a cast (`Emit.retypedFn`: `int f(int (*)[]);` before
    -- `int f(int (*a)[3]) {}`, #438), where the program has none.
    else if k != .toVoid && retypedFnConv c x ty.ty then x
    else if let some r := ldbl64Rounding? c x ty then r
    else match x.node, ty.ty, x.ty.ty with
      | .intConst v, .int kk, .int _ | .intConst v, .int kk, .enum _ =>
        .mk (.intConst (Elab.wrapTo c.t kk v)) ty.unqual .rvalue loc
      | .intConst v, .enum id, .int _ | .intConst v, .enum id, .enum _ =>
        let kk := (c.p.enums[id]?.map (·.compatible)).getD .int
        .mk (.intConst (Elab.wrapTo c.t kk v)) ty.unqual .rvalue loc
      -- A string literal's array, decayed and converted to a pointer to
      -- its element type with added qualifiers (`__func__` is `const`).
      | .conv .arrayDecay a _ _ _, .pointer q, .pointer q' =>
        if isStringArray c a && q.ty.same q'.ty then x else .mk (.conv k x fc fa rp) ty cat loc
      | _, _, _ => .mk (.conv k x fc fa rp) ty cat loc
  | .mk (.unary .neg kind x) ty cat loc =>
    let x := simp c x
    match x.node, ty.ty with
    | .intConst v, .int kk => .mk (.intConst (Elab.wrapTo c.t kk (-v))) ty .rvalue loc
    | .floatConst b, .float _ => .mk (.floatConst b.neg) ty .rvalue loc
    | _, _ => .mk (.unary .neg kind x) ty cat loc
  -- The infinities `--emit=c` printed as `1.0 / 0.0` (not an operation
  -- with the `fenvAccess` flag, which raises an exception).
  | .mk (.arith .div kind a b false) ty cat loc =>
    let a := simp c a
    let b := simp c b
    match a.node, b.node, ty.ty with
    | .floatConst x, .floatConst y, .float fk =>
      -- Bit patterns compared exactly: `+1.0 / +0.0` in the type's format.
      if (fk == .float || fk == .double || fk == .longDouble) && x == FloatBits.ofInt x.format 1 &&
          y == FloatBits.zero x.format then
        .mk (.floatConst (FloatBits.inf x.format false)) ty .rvalue loc
      else .mk (.arith .div kind a b false) ty cat loc
    | _, _, _ => .mk (.arith .div kind a b false) ty cat loc
  -- The 128-bit constants `--emit=c` builds from two halves
  -- (`Emit.lit128`), and the most negative constants it prints as
  -- `(-M) - 1`: shifts, `|` and `-` of integer constants are folded when
  -- the result is in the range of the type.
  | .mk (.arith op kind a b fa) ty cat loc =>
    let a := simp c a
    let b := simp c b
    let folded : Option Int := match a.node, b.node, ty.ty with
      | .intConst x, .intConst y, .int kk =>
        let v? : Option Int := match op with
          | .shl => if 0 ≤ x && 0 ≤ y && y < 128 then some (x * 2 ^ y.toNat) else none
          | .bitOr => if 0 ≤ x && 0 ≤ y then some (Int.ofNat (x.toNat ||| y.toNat)) else none
          | .sub => some (x - y)
          | _ => none
        v?.filter fun v => c.t.intMin kk ≤ v && v ≤ c.t.intMax kk
      | _, _, _ => none
    match folded with
    | some v => .mk (.intConst v) ty.unqual .rvalue loc
    | none => .mk (.arith op kind a b fa) ty cat loc
  -- `*&x` is `x`; a volatile view of a split parameter is the parameter.
  | .mk (.deref x sb) ty cat loc =>
    if let some n := volatileView? e then
      if c.volatileViews.contains n then .mk (.var (.local n)) ty cat loc else e
    else
    match (simp c x).node with
    | .addrOf y => y
    | _ => .mk (.deref x sb) ty cat loc
  -- A null pointer constant's implicit conversion to the type of the other
  -- operand of a comparison or arm of a conditional, which `--emit=c`
  -- prints as the bare constant (`Emit.implicitNull`): the type is the
  -- other operand's, which the output may complete earlier.
  | .mk (.cmp op k a b fa) ty cat loc =>
    .mk (.cmp op k (Emit.implicitNull a b.ty.ty) (Emit.implicitNull b a.ty.ty) fa) ty cat loc
  | .mk (.cond x a b) ty cat loc =>
    let a' := if b.ty.ty.same ty.ty then Emit.implicitNull a b.ty.ty else a
    let b' := if a'.ty.ty.same ty.ty then Emit.implicitNull b a'.ty.ty else b
    .mk (.cond x a' b') ty cat loc
  | e => e

def arithKindStr : ArithKind → String
  | .signed w => s!"s{w}" | .unsigned w => s!"u{w}" | .float => "f" | .double => "d"
  | .longDouble => "ld" | .complexFloat => "cf" | .complexDouble => "cd"

def cmpKindStr : CmpKind → String
  | .signed w => s!"s{w}" | .unsigned w => s!"u{w}" | .float => "f" | .double => "d"
  | .longDouble => "ld" | .complexFloat => "cf" | .complexDouble => "cd" | .pointer => "p"

def arithOpName : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%" | .shl => "<<"
  | .shr => ">>" | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"

def cmpOpName : CmpOp → String
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="

/-- The lvalue at `path` from `root`, as `Emit.pathExpr` builds it. -/
def pathLv (p : Program) (root : Expr) (path : Array SubobjectStep) : Expr := Id.run do
  let mut e := root
  for st in path do
    match st with
    | .member cid i =>
      let ty := (p.composites[cid]? >>= (·.members[i]?)).map (·.type) |>.getD default
      let bf := ((p.composites[cid]? >>= (·.members[i]?)).bind (·.bitField)).isSome
      e := .mk (if bf then .bitField e cid i else .member e cid i) ty .lvalue default
    | .element i =>
      let el := match e.ty.ty with
        | .array el _ => el
        | _ => default
      let ptr := Expr.mk (.conv .arrayDecay e false false []) (.ofType (.pointer el)) .rvalue default
      e := .mk (.deref (.mk (.ptrAdd ptr (.mk (.intConst i) (.ofType (.int .int)) .rvalue default) 0 false)
        (.ofType (.pointer el)) .rvalue default) false) el .lvalue default
  return e

/-- The object a pointer designates, through conversions: `&x` or the
decayed array `x`. -/
partial def stripConvs (e : Expr) : Expr :=
  match e.node with
  | .conv _ x _ _ _ => stripConvs x
  | _ => e

partial def pointee? (e : Expr) : Option Expr :=
  match e.node with
  | .conv .arrayDecay x _ _ _ => some x
  | .conv _ x _ _ _ => pointee? x
  | .addrOf x => some x
  | _ => none

def isScalarTy : CType → Bool
  | .array .. | .composite _ => false
  | _ => true

mutual
partial def px (e : Expr) : B String := do
  let c ← read
  let e := simp c e
  -- The operation `--emit=c` stores to a `volatile` object.
  if let some x := Elab.Fenv.sinkOf? e.node then return ← px x
  if let some x := Elab.Fenv.declSinkOf? (Elab.Fenv.declSlot c.p.globals) e.node then return ← px x
  let pf (fe : Bool) (x : Expr) : B String := if fe then px (fenvOperand c.p c.t x) else px x
  match e.node with
  | .var (.local n) => localName n
  | .var (.global s (some n)) => return "@" ++ target c.ext c.strs s ++ "/" ++ unKw n
  | .var (.global s none) =>
    match fenvConstOf c.p s with
    | some k => px k
    | none => return "@" ++ target c.ext c.strs s
  | .intConst v => return s!"{v}:{← tyB e.ty}"
  | .sizeofType t v _ => return s!"(sizeof {← liftN (ty t)} {v})"
  | .alignofType t v _ => return s!"(alignof {← liftN (ty t)} {v})"
  | .vlaSizeof t sz => return s!"(vla-sizeof {← liftN (ty t)} {← px sz})"
  | .floatConst b => return s!"f{b.toNat}:{← tyB e.ty}"
  | .complexConst re im => return s!"c{re.toNat},{im.toNat}:{← tyB e.ty}"
  | .stringLit s => return "@" ++ target c.ext c.strs s
  | .conv .lvalue x _ _ _ | .conv .arrayDecay x _ _ _ | .conv .functionDecay x _ _ _ => px x
  | .conv .toTransparentUnion x _ _ _ => return s!"((transparent {← tyB e.ty}) {← px x})"
  | .conv _ x _ fe _ => return s!"(({← tyB e.ty}){fenvStr fe} {← pf fe x})"
  | .unary op k x => return s!"({if op == .neg then "neg" else "~"}.{arithKindStr k} {← px x})"
  | .logNot x => return s!"(! {← px x})"
  | .arith op k a b fe => return s!"({arithOpName op}.{arithKindStr k}{fenvStr fe} {← pf fe a} {← pf fe b})"
  | .cmp op k a b fe => return s!"({cmpOpName op}.{cmpKindStr k}{fenvStr fe} {← pf fe a} {← pf fe b})"
  | .ptrAdd a i _ sub => return s!"(ptr{if sub then "-" else "+"} {← px a} {← px i})"
  | .ptrDiff a b n => return s!"(ptrdiff.{n} {← px a} {← px b})"
  | .vmPtrAdd a i n sub => return s!"(vmptr{if sub then "-" else "+"} {← px a} {← px i} {← px n})"
  | .vmPtrDiff a b n => return s!"(vmptrdiff {← px a} {← px b} {← px n})"
  | .logAnd a b => return s!"(&& {← px a} {← px b})"
  | .logOr a b => return s!"(|| {← px a} {← px b})"
  | .cond x a b => return s!"(? {← px x} {← px a} {← px b})"
  | .comma a b => return s!"(, {← px a} {← px b})"
  -- A subscript is listed as `*`: the output's subscripts are not all the
  -- program's.
  | .deref x _ => return s!"(* {← px x})"
  | .addrOf x => return s!"(& {← px x})"
  | .labelAddr f l => return s!"(&& @{symName c.ext f} {l})"
  | .member x cid i => return s!"(. {← px x} {← liftN (compRef cid)}#{i})"
  | .bitField x cid i => return s!"(.bf {← px x} {← liftN (compRef cid)}#{i})"
  | .complexPart im x => return s!"({if im then "imag" else "real"} {← px x})"
  | .assign l r => return s!"(= {← px l} {← px r})"
  | .compoundAssign op k l r ct _ _ fe =>
    return s!"({arithOpName op}=.{arithKindStr k}{fenvStr fe} {← tyB ct} {← px l} {← pf fe r})"
  | .ptrCompoundAssign l i _ sub => return s!"(ptr{if sub then "-=" else "+="} {← px l} {← px i})"
  | .intPtrAddAssign l q _ _ => return s!"(int+=ptr {← px l} {← px q})"
  | .incDec pre inc l k ct fe => return s!"({if pre then "pre" else "post"}{if inc then "++" else "--"}.{arithKindStr k}{fenvStr fe} {← tyB ct} {← px l})"
  | .ptrIncDec pre inc l _ => return s!"(ptr{if pre then "pre" else "post"}{if inc then "++" else "--"} {← px l})"
  | .vmPtrCompoundAssign l i n sub =>
    return s!"(vmptr{if sub then "-=" else "+="} {← px l} {← px i} {← px n})"
  | .vmPtrIncDec pre inc l n =>
    return s!"(vmptr{if pre then "pre" else "post"}{if inc then "++" else "--"} {← px l} {← px n})"
  | .vlaBoundExpr b x r => return s!"(vla-bound {← localName b} {← px x} {← px r})"
  -- `generated` is erased, as `--emit=c` does not write it (docs/AST.md,
  -- *Calls the lowering generates*).
  | .call f args ft _ =>
    let args := callArgs c.p f args ft
    let f' := printerCallee c.t c.p f args ft
    return s!"(call {← px f'}{String.join ((← args.toList.mapM px).map (" " ++ ·))})"
  | .builtin .memcpy #[dst, src, n] _ _ =>
    -- The output's zeroing and string copies: of the whole destination,
    -- from a zero object (all zero, and as large) or from the string's
    -- `__lcf_init` object (of the destination's size).
    let plain := do return s!"(builtin memcpy {← px dst} {← px src} {← px n})"
    let st := Elab.layoutState { target := c.t } c.p
    let size (t : CType) : Option Nat := (Elab.typeLayout st t).map (·.size)
    match pointee? dst, pointee? src, (stripConvs n).node with
    | some d, some (.mk (.var (.global g _)) _ _ _), .intConst k =>
      let some gv := c.p.globals.find? (·.symbol == g) | plain
      if k < 0 || size d.ty.ty != some k.toNat then return ← plain
      let gsize := size gv.type.ty
      if gv.name.startsWith "__lcf_zeros" && gsize.any (k.toNat ≤ ·) &&
          gv.init.all (·.flat.all fun | .zeros _ => true | _ => false) then
        return s!"(zero {← px d})"
      if gv.name.startsWith "__lcf_init" && gsize == some k.toNat then
        if let some (_, us) := c.strs.map[g]? then return s!"(string {← px d} {(trimZeros us).toList})"
      plain
    | _, _, _ => plain
  | .builtin b args n fe =>
    -- `--emit=c` prints the `alloca` spelling as `__builtin_alloca` (#365).
    let n := if b matches .alloca .. then b.defaultName else n
    return s!"(builtin {reprStr b}{fenvStr fe} {n}{String.join ((← args.toList.mapM (pf fe)).map (" " ++ ·))})"
  | .vaArg ap => return s!"(va_arg {← tyB e.ty} {← px ap})"
  | .compoundLit name steps =>
    let root : Expr := .mk (.var (.local name)) e.ty .lvalue default
    let mut acc : Option String := none
    for st in steps do
      for x in ← stepStrs root st do
        acc := some (match acc with
          | some a => s!"(, {a} {x})"
          | none => x)
    let addr := s!"(& {← px root})"
    match acc with
      | some a => return s!"(* (, {a} {addr}))"
      | none => px root
  | .stmtExpr locals body v =>
    let ls ← seqLines (dropLeadingUninit body)
    let vs ← match v with
      | some v => pure #[← px v]
      | none => pure #[]
    let lc ← localsLine locals
    return "({ " ++ "; ".intercalate (ls ++ vs ++ lc).toList ++ " })"
  | .atomicLoad x o bf => return s!"(atomic-load.{o.name}{bufStr bf x} {← px x})"
  | .atomicStore x v o bf => return s!"(atomic-store.{o.name}{bufStr bf x} {← px x} {← px v})"
  | .atomicExchange x v o bf => return s!"(atomic-xchg.{o.name}{bufStr bf x} {← px x} {← px v})"
  | .atomicRMW op x v old o =>
    let ops ← match op with
      | .arith a k ct _ _ fe => pure s!"{arithOpName a}.{arithKindStr k}{fenvStr fe} {← tyB ct}"
      | .nand k ct _ _ => pure s!"nand.{arithKindStr k} {← tyB ct}"
      | .ptrAdd n sub addr => pure s!"ptr{if sub then "-" else "+"}.{n}{if addr then ".address" else ""}"
      | .intPtrAdd n _ => pure s!"int+ptr.{n}"
    return s!"(atomic-rmw {ops}{if old then " fetch-old" else ""}.{o.name} {← px x} {← px v})"
  | .atomicCompareExchange x ex d w s f bf wb =>
    return s!"(atomic-cas{if w then "-weak" else ""}.{s.name}.{f.name}{bufStr bf x}{if wb then ".write-back" else ""} {← px x} {← px ex} {← px d})"
  | .atomicFence o => return s!"(fence.{o.name})"
  | .atomicSignalFence o => return s!"(signal-fence.{o.name})"

/-- The expressions an initialisation step performs, printed. -/
partial def stepStrs (root : Expr) (st : InitStep) : B (Array String) := do
  let c ← read
  match st with
  | .store path v => return #[s!"(= {← px (pathLv c.p root path)} {← px v})"]
  | .zero path =>
    let lv := pathLv c.p root path
    let t := pathType c.p root.ty path
    if isScalarTy t.ty || (lv.node matches .bitField ..) then
      let z : Expr := match t.ty with
        | .float fk => .mk (.floatConst (FloatBits.zero (c.t.floatFormat fk))) t.unqual .rvalue default
        | .pointer _ => .mk (.conv .nullToPointer (.mk (.intConst 0) (.ofType (.int .int)) .rvalue default) false false []) t.unqual .rvalue default
        | _ => .mk (.intConst 0) t.unqual .rvalue default
      return #[s!"(= {← px lv} {← px z})"]
    -- With a volatile part, as the output's byte stores (`volatileByteStores`).
    if volatileAtPath c.p.composites root.ty path then
      let size := ((Elab.typeLayout (Elab.layoutState { target := c.t } c.p) t.ty).map (·.size)).getD 0
      return ← (volatileByteStores lv (Array.replicate size 0)).mapM px
    return #[s!"(zero {← px lv})"]
  | .string path units count =>
    let lv := pathLv c.p root path
    if volatileAtPath c.p.composites root.ty path then
      let st := Elab.layoutState { target := c.t } c.p
      if let .array el (.fixed n) := (pathType c.p root.ty path).ty then
        let es := ((Elab.typeLayout st el.ty).map (·.size)).getD 0
        return ← (volatileByteStores lv (stringStepBytes units count n es)).mapM px
    return #[s!"(string {← px lv} {(trimZeros (units.extract 0 count)).toList})"]

partial def localsLine (locals : Array String) : B (Array String) := do
  if locals.isEmpty then return #[]
  let c ← read
  let mut items : Array String := #[]
  for n in locals do
    let k ← localName n
    let t ← match c.vars[n]? with
      | some v => pure s!"{← liftN (ty v.type)} align {v.align}{match v.asmRegister with | some r => s!" register {r}" | none => ""}"
      | none => pure "?"
    items := items.push s!"{k} : {t}"
  return #["locals " ++ ", ".intercalate (ArraySort.mergeSortBy (· < ·) items).toList]

/-- The lines of a sequence of statements. -/
partial def seqLines (ss : Array Stmt) : B (Array String) := do
  -- A loop pragma before the block of a `for` statement is listed in the
  -- block, before the loop, where `--emit=c` may print it.
  let mut ss' : Array Stmt := #[]
  let mut i := 0
  while h : i < ss.size do
    match ss[i], ss[i + 1]? with
    | .pragma p, some (.block ls inner) =>
      if Pragma.emitKind p.text == .loop && inner.back? matches some (.for ..) then
        ss' := ss'.push (.block ls ((inner.pop.push (.pragma p)).push inner.back!))
        i := i + 2
      else
        ss' := ss'.push ss[i]
        i := i + 1
    | s, _ =>
      ss' := ss'.push s
      i := i + 1
  let mut out := #[]
  for s in ss' do out := out ++ (← stmtLines s)
  return out

partial def subLines (s : Stmt) : B (Array String) := do
  return (← stmtLines s).map ("  " ++ ·)

partial def stmtLines (s : Stmt) : B (Array String) := do
  let c ← read
  match s with
  | .expr e => return #[← px e]
  | .init name steps =>
    let some v := c.vars[name]? | return #[s!"init ? {name}"]
    if steps.isEmpty then return #[s!"uninit {← localName name}"]
    let root : Expr := .mk (.var (.local name)) v.type .lvalue default
    let mut out := #[]
    for st in steps do out := out ++ (← stepStrs root st)
    return out
  | .block locals body =>
    let ls ← seqLines (dropLeadingUninit body)
    if locals.isEmpty then return ls
    return #["{"] ++ ls.map ("  " ++ ·) ++ (← localsLine locals).map ("  " ++ ·) ++ #["}"]
  | .ite x t e =>
    let el ← subLines e
    return #[s!"if {← px x}"] ++ (← subLines t) ++ (if el.isEmpty then #[] else #["else"] ++ el) ++ #["end"]
  | .while x b => return #[s!"while {← px x}"] ++ (← subLines b) ++ #["end"]
  | .doWhile b x =>
    let bl ← subLines b
    return #["do"] ++ bl ++ #[s!"while {← px x}"]
  -- The first clause is in the enclosing block (`ForInit`), as the
  -- statements before the loop.
  | .for x st b _ =>
    let xs ← match x with
      | some x => px x
      | none => pure "-"
    let ss ← match st with
      | some x => px x
      | none => pure "-"
    return #[s!"for {xs} ; {ss}"] ++ (← subLines b) ++ #["end"]
  | .switch x b => return #[s!"switch {← px x}"] ++ (← subLines b) ++ #["end"]
  | .case lo hi s => return #[if lo == hi then s!"case {lo}:" else s!"case {lo} ... {hi}:"] ++ (← stmtLines s)
  | .default s => return #["default:"] ++ (← stmtLines s)
  | .label n s => return #[s!"label {n}:"] ++ (← stmtLines s)
  | .goto n => return #[s!"goto {n}"]
  | .computedGoto e => return #[s!"goto* {← px e}"]
  | .break => return #["break"]
  | .continue => return #["continue"]
  | .ret none => return #["return"]
  | .ret (some e) => return #[s!"return {← px e}"]
  | .null => return #[]
  | .pragma p =>
    -- `FENV_ACCESS` is listed by the flags it gives (`fenvStr`), not where
    -- it was written, as `--emit=c` prints it.
    if Pragma.emitKind p.text == .fromFlags then return #[]
    -- An inert pragma (`--emit=c`'s) is listed as the pragma it keeps.
    let t := if p.text.startsWith Pragma.inertPrefix then
      String.ofList (p.text.toList.drop Pragma.inertPrefix.length) else p.text
    return #[s!"pragma {String.quote t}"]
  | .vlaBound b x => return #[s!"vla-bound {← localName b} {← px x}"]
  | .vlaAlloc n x al => return #[s!"vla-alloc {← localName n} {← px x} align {al}"]
  | .vlaFree ns => return #[s!"vla-free {← ns.toList.mapM localName}"]
  | .vlaExit ns j => return #[s!"vla-exit {← ns.toList.mapM localName}"] ++ (← stmtLines j)
  -- Where a declaration is: the output moves declarations.
  | .vmDecl _ | .vmStatic .. => return #[]
  | .asm info outs ins =>
    -- `--emit=c` spells operand names like keywords as `__lcf_kw_*`, in
    -- their declarations and in the template's references to them, and
    -- each constraint as resolved (`AsmOutput.written` is not kept).
    let info := { info with
      loc := default, template := if info.basic then info.template else unKwRefs info.template
      bytes := if info.basic then info.bytes else info.bytes.map fun (bs : Array UInt8) =>
        ((unKwRefs (String.ofList (bs.toList.map fun (b : UInt8) => Char.ofNat b.toNat))).toList.map
          fun (c : Char) => c.toNat.toUInt8).toArray
      -- The output spells the resolved constraint, not the one written.
      outputs := info.outputs.map fun (o : AsmOutput) => { o with name := o.name.map unKw, written := none }
      inputs := info.inputs.map fun (o : AsmInput) => { o with name := o.name.map unKw, written := none } }
    return #[s!"asm {reprStr info} outputs {← outs.toList.mapM px} inputs {← ins.toList.mapM px}"]
end

/-- The pairs of bounds at the same positions of two variably modified
types (through pointers, arrays, atomic pointers and function return
types, where `--emit=c` recomputes a split parameter's bounds, #217). -/
partial def matchBounds : CType → CType → List (String × String)
  | .pointer x, .pointer y => matchBounds x.ty y.ty
  | .atomic x _ _, .atomic y _ _ => matchBounds x y
  | .function (.mk x _ _ _), .function (.mk y _ _ _) => matchBounds x.ty y.ty
  | .array x n, .array y m =>
    (match n, m with
     | .variable u, .variable v => if u == v then [] else [(u, v)]
     | _, _ => []) ++ matchBounds x.ty y.ty
  | _, _ => []

/-- Two expressions made only of constants, variables, conversions and
arithmetic (so without side effects), the same up to locations. -/
partial def pureSame (a b : Expr) : Bool :=
  a.ty == b.ty && match a.node, b.node with
  | .vlaSizeof _ x, _ => pureSame x b
  | _, .vlaSizeof _ y => pureSame a y
  | .intConst x, .intConst y => x == y
  | .sizeofType t x _, .sizeofType t' y _ | .alignofType t x _, .alignofType t' y _ => t == t' && x == y
  | .var x, .var y => x == y
  | .conv k x _ _ _, .conv k' y _ _ _ => k == k' && pureSame x y
  | .arith op k x y _, .arith op' k' x' y' _ => op == op' && k == k' && pureSame x x' && pureSame y y'
  | _, _ => false

/-- Whether `e` is the bound the output recomputes from a split parameter
whose bound at the same position is `w`: `sizeof (*P) / sizeof (*P)[0]`,
elaborated as `(w * B) / B` (the size a `vlaSizeof`, and the element's
size, when constant, a `sizeofType`). -/
def recomputedBound (w : String) (e : Expr) : Bool :=
  let size (x : Expr) : Expr := match x.node with
    | .vlaSizeof _ s => s
    | _ => x
  let constant (x : Expr) : Option Int := match (stripConvs x).node with
    | .intConst v => some v
    | .sizeofType _ v _ => some v
    | _ => none
  match (stripConvs e).node with
  | .arith .div _ n b' _ =>
    match (size n).node with
    | .arith .mul _ x b _ =>
      (match (stripConvs x).node with
       | .var (.local v) => v == w
       | _ => false) && (pureSame b b' || ((constant b).isSome && constant b == constant b'))
    | _ => false
  | _ => false

/-- A variably modified parameter that `--emit=c` splits (`docs/AST.md`,
*Variably modified types*): a local `L` of variably modified type,
declared on entry (`vmDecl L`) and initialised from parameter `P`, is `P`,
and the bounds of its type, which the output recomputes on entry from the
parameter's type, are those of `P`'s type at the same positions. Only
the output's pattern is collapsed: each such bound is set, before the
initialisation, to exactly the recomputation (`recomputedBound`). The
aliases, and the statements and locals to drop. -/
def splitParams (vars : Std.HashMap String LocalVar) (params : Std.HashSet String) (ss : Array Stmt) :
    Std.HashMap String String × Array Stmt := Id.run do
  -- Every reference to `prm` in the statements that `skip` does not skip
  -- is in a volatile view of it.
  let onlyViews (prm : String) (skip : Nat → Stmt → Bool) : Bool := Id.run do
    let mut refs := 0
    let mut views := 0
    for h : j in [0:ss.size] do
      if skip j ss[j] then continue
      for e in Interp.exprsOfStmt ss[j] #[] do
        if e.node == .var (.local prm) then refs := refs + 1
        if volatileView? e == some prm then views := views + 1
    return refs == views
  -- Per local, the last statement that refers to it, other than one
  -- setting a bound without an effect (the output recomputes later
  -- parameters' bounds from the incoming ones): the output does not refer
  -- to the incoming parameter after the initialisation, so that a local
  -- initialised from a parameter the body refers to later, and which may
  -- differ from it, is not the parameter (#217 review).
  let mut lastRef : Std.HashMap String Nat := {}
  for h : j in [0:ss.size] do
    match ss[j] with
    | .vlaBound _ e => if !Interp.hasEffect {} e then continue
    | _ => pure ()
    for e in Interp.exprsOfStmt ss[j] #[] do
      if let .var (.local n) := e.node then lastRef := lastRef.insert n j
  let mut alias : Std.HashMap String String := {}
  let mut dropAt : Std.HashSet Nat := {}
  let mut declared : Std.HashMap String Nat := {}
  for h : i in [0:ss.size] do
    let s := ss[i]
    if let .vmDecl n := s then declared := declared.insert n i
    -- The initialisation, as a declaration's or as the output's assignment.
    let init? : Option (String × Expr) := match s with
      | .init l #[.store #[] v] => some (l, v)
      | .expr (.mk (.assign (.mk (.var (.local l)) _ _ _) v) _ _ _) => some (l, v)
      | _ => none
    -- (An atomic parameter is read by an atomic load, #217.)
    let src? (v : Expr) : Option String := match (stripConvs v).node with
      | .var (.local prm) => some prm
      | .atomicLoad (.mk (.var (.local prm)) _ _ _) .seqCst false => some prm
      | _ => none
    if let some (l, v) := init? then
      if let some prm := src? v then
        if let (true, some d, some lv, some pv) := (params.contains prm, declared[l]?, vars[l]?, vars[prm]?) then
          let bounds := matchBounds lv.type.ty pv.type.ty
          -- (Or, for elements of size 0, whose dimension the output
          -- cannot recompute, the same expression without an effect as the
          -- parameter's bound, set again with nothing in between that may
          -- change it, #217 review.)
          let again (u w : String) : Bool := Id.run do
            let mut src : Option (Nat × Expr) := none
            for j in [0:i] do
              if let some (.vlaBound n e) := ss[j]? then
                if n == w then src := some (j, e)
            let some (wj, we) := src | return false
            if Interp.hasEffect {} we then return false
            let mut vs : Std.HashSet String := {}
            for x in Interp.exprsOfExpr we #[] do
              if let .var (.local n) := x.node then vs := vs.insert n
            let mut found := false
            for j in [wj + 1:i] do
              match ss[j]? with
              | some (.vlaBound n e) =>
                if Interp.hasEffect {} e then return false
                if n == u && pureSame e we then found := true
              | some (.vmDecl _) => pure ()
              | some (.expr (.mk (.assign (.mk (.var (.local l')) _ _ _) v) _ _ _)) =>
                if vs.contains l' || Interp.hasEffect {} v then return false
              | some (.init l' #[]) => if vs.contains l' then return false
              | _ => return false
            return found
          let recomputed := bounds.all fun (u, w) =>
            (ss.extract 0 i).any (fun
              | .vlaBound n e => n == u && recomputedBound w e
              | _ => false) || again u w
          -- A split parameter stands for a volatile one when the local is
          -- volatile and the incoming one is not: only when every other
          -- reference to it is a volatile view (`volatileView?`), as in
          -- the output, and the qualifiers otherwise agree.
          let qualsOK := lv.type.quals == pv.type.quals ||
            ({ lv.type.quals with volatile := false } == pv.type.quals && lv.type.quals.volatile &&
              onlyViews prm (fun j st => j == i || match st with
                | .vlaBound n _ => bounds.any (·.1 == n)
                | _ => false))
          -- (The output's local has bounds of its own, which it recomputes:
          -- a local whose type shares all its bounds with a variably
          -- modified parameter's, such as one declared with `__typeof__
          -- (P)`, is not the parameter, #196. A K&R parameter's incoming
          -- one, `void *` or `int (*)[]`, has none.)
          let shares := pv.type.ty.isVM && bounds.isEmpty
          let onlyIncoming := (lastRef[prm]?).all (· ≤ i)
          if lv.type.ty.isVM && !alias.contains l && !shares && recomputed && qualsOK && onlyIncoming then
            alias := alias.insert l prm
            dropAt := (dropAt.insert d).insert i
            for (u, w) in bounds do alias := alias.insert u w
  let mut out := #[]
  for h : i in [0:ss.size] do
    match ss[i] with
    | .vlaBound n _ => if !alias.contains n then out := out.push ss[i]
    | s => if !dropAt.contains i then out := out.push s
  return (alias, out)

/-- The normalised listing of a function's body. -/
def bodyLines (f : FunctionDecl) (b : FunctionBody) : B (Array String) := do
  let c ← read
  -- A K&R parameter whose type changes: an incoming parameter, and a
  -- local initialised from it.
  let mut params : Array String := #[]
  let mut entry : Array Stmt := #[]
  let mut entryLocals : Array String := #[]
  let mut vars := c.vars
  let (locals, body) := match b.body with
    | .block ls ss => (ls, ss)
    | s => (#[], #[s])
  let body := match body.back? with
    | some s => if isMainRet f s then body.pop else body
    | none => body
  let (alias, body) := splitParams vars (b.params.foldl (fun acc p => acc.insert p.var.name) {}) body
  -- The qualifiers of the parameter a split one stands for: the output's
  -- incoming parameter is not volatile (`--emit=c`, *Variably modified
  -- types*), the parameter it initialises is.
  let splitQuals : Std.HashMap String Quals := alias.fold (fun acc l prm =>
    match vars[l]? with
    | some lv => acc.insert prm lv.type.quals
    | none => acc) {}
  for prm in b.params do
    if b.knr && !(prm.incoming.same prm.var.type) && !prm.var.type.ty.isVM && !Elab.knrQualifiedArray prm then
      let inName := prm.var.name ++ "#in"
      let inc := Elab.knrIncoming prm
      params := params.push s!"{← localName inName} : {← liftN (ty inc)}"
      -- (An atomic incoming parameter, `_Atomic int` for `_Atomic short`,
      -- is read by an atomic load, and the cast to an atomic type is one to
      -- its non-atomic type, as elaborating the printed definition gives
      -- them.)
      let inV : Expr := .mk (.var (.local inName)) inc .lvalue default
      let rd : Expr := if inc.ty.isAtomic then .mk (.atomicLoad inV .seqCst false) inc.valueType .rvalue default
        else .mk (.conv .lvalue inV false false []) inc.unqual .rvalue default
      let tgt := if prm.var.type.ty.isAtomic then prm.var.type.valueType else prm.var.type.unqual
      let x : Expr := .mk (.conv .cast rd true prm.fenvAccess []) tgt .rvalue default
      entry := entry.push (.init prm.var.name #[.store #[] x])
      entryLocals := entryLocals.push prm.var.name
    else
      let t := if b.knr && !Elab.knrQualifiedArray prm then Elab.knrIncoming prm else prm.var.type
      -- (A K&R parameter is listed with its incoming type, which has no
      -- qualifiers, also when the output splits it, #216.)
      let t := match (if b.knr then none else splitQuals[prm.var.name]?), t with
        | some q, .mk ty _ w => QualType.mk ty q w
        | none, t => t
      let st ← match prm.outerBound with
        | some ob =>
          let n ← match ob.len with
            | .fixed n => pure (toString n)
            | .variable bn => localName bn
            | .incomplete => pure ""
            | .unspecified => pure "*"
          pure s!" [{if ob.static then "static " else ""}{n}]"
        | none => pure ""
      params := params.push s!"{← localName prm.var.name} : {← liftN (ty t)}{st}"
  let locals := locals.filter (!alias.contains ·)
  let volatileViews : Std.HashSet String := splitQuals.fold (fun acc prm q =>
    if q.volatile && !((vars[prm]?).any (·.type.quals.volatile)) then acc.insert prm else acc) {}
  withReader (fun c => { c with vars, alias, volatileViews }) do
    let ls ← stmtLines (.block (entryLocals ++ locals) (entry ++ dropLeadingUninit body))
    let ls := match ls[0]? with
      | some "{" => (ls.extract 1 (ls.size - 1)).map fun (l : String) => (l.drop 2).toString
      | _ => ls
    return #[s!"body {symName c.ext f.symbol} ({", ".intercalate params.toList})"] ++ ls.map ("  " ++ ·)

/-- The normalised listing. -/
def decls (t : Target) (p : Program) : String := Id.run do
  -- (A program elaborated from `--emit=c` output: the calls of the
  -- helpers it defines for the elementwise builtins as those builtins.)
  let p := Elementwise.raise p
  let strs := strings p
  let ext := listedNames (p.globals.filter (!isGenerated ·) |> fun gs => { p with globals := gs })
  let objs := (p.globals.filter (!isGenerated ·)).qsort (fun a b => symName ext a.symbol < symName ext b.symbol)
  let fns := p.functions.qsort (fun a b => symName ext a.symbol < symName ext b.symbol)
  let run : N (Array String) := do
    let mut out := #[]
    for g in objs do out := out ++ (← objectLines ext strs g)
    for f in fns do out := out.push (← functionLine ext f)
    -- The other names of the symbols, by name, each as its entry is
    -- listed, after `shared NAME`.
    -- (Without `--emit=c`'s `__lcf_kw_` prefix, `unKw`, as references
    -- through them are listed.)
    let sharedG := p.sharedGlobals.qsort (unKw ·.name < unKw ·.name)
    let sharedF := p.sharedFunctions.qsort (unKw ·.name < unKw ·.name)
    for g in sharedG do
      let ls ← objectLines ext strs g
      out := out ++ ls.modify 0 (s!"shared {unKw g.name} " ++ ·)
    for f in sharedF do out := out.push (s!"shared {unKw f.name} " ++ (← functionLine ext f))
    -- The composites and enums are numbered by their first reference:
    -- from the objects and function types, then from the composites
    -- reached, then from the bodies, and only then, for those never
    -- referenced, by their contents. Numbering by the order of the table
    -- would differ between a program and its output, which defines an
    -- anonymous member's type inside its enclosing definition, after the
    -- forward declarations of the standalone ones. (Not the structure
    -- `--emit=c` defines to spell GCC's types of widths,
    -- `Emit.bitsTypeName`, which only `typeof` operands name.)
    let rest := (List.range p.composites.size).filter fun i =>
      i != 0 && (p.composites[i]?.map (·.complete)).getD false &&
        !((p.composites[i]?.bind (·.tag)).any (·.startsWith "__lcf_bits"))
    -- Largest first, so that a composite reached only from another one is
    -- numbered from it, not by its own contents. Composites with the same
    -- contents that nothing references keep their order in the table:
    -- `qsort` is not stable, and would otherwise order them by their
    -- neighbours.
    let keys := Id.run do
      let mut K : Squash (TypeNames.Memo .key) := default
      let mut ks : Array String := #[]
      for c in p.composites do
        let (k, K') := shallowKey c K
        K := K'
        ks := ks.push k
      return ks
    let rest := (rest.toArray.qsort fun a b => keys[a]! > keys[b]! || (keys[a]! == keys[b]! && a < b))
    let ekeys := p.enums.map fun e => toString (e.enumerators.map (·.2)).toList
    let erest := ((List.range p.enums.size).toArray.qsort fun a b =>
      ekeys[a]! < ekeys[b]! || (ekeys[a]! == ekeys[b]! && a < b))
    -- The queue grows while it is printed; when it runs out, the bodies
    -- are listed, and then the next composite not reached joins it.
    let mut k := 0
    let mut r := 0
    let mut tk := 0
    let mut bodies : Array String := #[]
    let mut bodiesDone := false
    while true do
      if k < (← get).compOrder.size then
        let id := (← get).compOrder[k]!
        let ls ← compLines p.composites[id]!
        out := out.push s!"composite C{k + 1} {ls[0]!}" ++ ls.extract 1 ls.size
        k := k + 1
      else if let some (t, qs) ← modifyGet (fun s => (s.treps[tk]?, s)) then
        -- The definition of a type printed by name (`ty`), which may name
        -- more of them, and reach composites.
        let body ← tyBig (.mk t qs none) {} true
        let defs ← modifyGet fun s => (s.tdefs, { s with tdefs := #[] })
        modify fun s => { s with tdefs := defs.set! tk s!"type T{tk + 1} = {body}" }
        tk := tk + 1
      else if !bodiesDone then
        bodiesDone := true
        for (sh, f) in fns.map (none, ·) ++ sharedF.map fun f => (some (unKw f.name), f) do
          if let some b := f.body then
            let vars := (b.params.map (·.var) ++ b.locals).foldl (fun m v => m.insert v.name v) {}
            let (ls, bs) := ((bodyLines f b).run { p, t, ext, strs, vars }).run { n := ← get }
            set bs.n
            bodies := bodies ++ (match sh with
              | some n => ls.modify 0 (s!"shared {n} " ++ ·)
              | none => ls)
      else if h : r < rest.size then
        let _ ← compRef rest[r]
        r := r + 1
      else break
    for i in erest do let _ ← enumRef i
    let order := (← get).enumOrder
    for h : j in [0:order.size] do
      out := out ++ (enumLines p.enums[order[j]]!).map (s!"E{j + 1} " ++ ·)
    out := out ++ bodies
    -- The types printed by name (`ty`), by number.
    out := out ++ (← modifyGet fun s => (s.tdefs, { s with tdefs := #[] }))
    return out
  let (out, _) := run.run {}
  return "\n".intercalate out.toList ++ "\n"

end LeanCFrontend.Emit.Normal
