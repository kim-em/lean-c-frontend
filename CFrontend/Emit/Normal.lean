/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Elab.Dump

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
  suffixes and numbered among those with the same name (`listedNames`). An object of no linkage (a
  lifted block-scope static, a file-scope compound literal) is listed as
  internal; a tentative definition as a definition;
- the string literals, and the objects `--emit=c` generates for them and
  for automatic initialisers (`__str_*`, `__lcf_init*`, `__lcf_zeros*`),
  are not listed. An address of a string literal in static data is printed
  as the literal's element type and code units;
- types are printed structurally, without typedef names, with qualifiers
  of an array on its elements. Composites and enums are numbered in the
  order the listing first reaches them (`C1`, `E1`); the others follow,
  sorted by their contents. Tags and enumerator names are not printed;
- a function with a body has the prototype its body gives (for a K&R or
  `()` definition, of the incoming parameter types);
- a member name `__lcf_kw_x` is `x` (`--emit=c` renames the strict-C
  identifiers that are GNU keywords with macros);
- static data is the flattened initialiser (`GlobalInit.flat`), with the
  union members the typed initialiser selects.
-/

namespace CFrontend.Emit.Normal

open CFrontend.Ast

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
    (if q.restrict then "restrict " else "")

mutual
partial def ty (q : QualType) (extra : Quals := {}) : N String := do
  let qs := q.quals.union extra
  match q.ty with
  | .array e n =>
    let len := match n with
      | .fixed k => toString k
      | .incomplete => ""
      | .variable _ | .unspecified => "*"
    return s!"[{len}]" ++ (← ty e qs)
  | .pointer p => return qualStr qs ++ "*" ++ (← ty p)
  | .function f => return qualStr qs ++ (← funTy f)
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
  | .atomic b _ _ => return qualStr qs ++ "_Atomic(" ++ (← ty (.ofType b)) ++ ")"

partial def funTy (f : FunType) : N String := do
  let ps ← f.params.mapM (ty ·)
  let ps := ps ++ (if f.variadic then ["..."] else [])
  let proto := if f.prototyped then "" else "unprototyped "
  return s!"{proto}fn({", ".intercalate ps}) -> {← ty f.ret}"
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
  (g.name.startsWith "__str_" || g.name.startsWith "__lcf_init" || g.name.startsWith "__lcf_zeros")

def strings (p : Program) : Strings := Id.run do
  let mut m : Std.HashMap String (IntKind × Array Nat) := {}
  for s in p.strings do m := m.insert s.symbol (s.elem, s.units)
  for g in p.globals do
    if g.linkage != .external && g.name.startsWith "__str_" then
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

/-- The names objects and functions are listed by: an external one's
symbol; an internal function's symbol, mangled; and for an object of
internal or no linkage, its symbol mangled without numeric suffixes (`x.3`,
`x_3` and the `x_3_1` that elaborating the output's `x_3` again in a block
gives are all `x`), numbered among the objects with that name in the order
of the program (`x#0`, `x#1`). -/
def listedNames (p : Program) : Std.HashMap String String := Id.run do
  let mut m : Std.HashMap String String := {}
  for f in p.functions do
    m := m.insert f.symbol (if f.linkage == .external then f.symbol else mangle f.symbol)
  let mut count : Std.HashMap String Nat := {}
  for g in p.globals do
    if g.linkage == .external then m := m.insert g.symbol g.symbol
    else if !m.contains g.symbol then
      let b := stripSuffixes (mangle g.symbol)
      let k := count.getD b 0
      count := count.insert b (k + 1)
      m := m.insert g.symbol s!"{b}#{k}"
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
  | .addr s o => s!"addr {target ext strs s} {o}"

def tlsName : TlsModel → String
  | .globalDynamic => "global-dynamic" | .localDynamic => "local-dynamic"
  | .initialExec => "initial-exec" | .localExec => "local-exec"

/-- The prototype a function is listed with. -/
def listedType (f : FunctionDecl) : FunType :=
  match f.body with
  | some b =>
    if f.type.prototyped && !b.knr then f.type
    else .mk f.type.ret (b.params.toList.map fun p => (Elab.knrIncoming p).withQuals {}) f.type.variadic true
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
    for it in gi.flat do out := out.push ("  " ++ dataItem ext strs it)
    let us := unionSels "" gi.typed
    if !us.isEmpty then out := out.push s!"  unions {us}"
  return out

def functionLine (ext : Std.HashMap String String) (f : FunctionDecl) : N String := do
  let link := match f.linkage with
    | .external => "external"
    | _ => "internal"
  let defn := Elab.funDefName f.definition
  let flags := (if f.noreturn then " noreturn" else "") ++ (if f.alwaysInline then " always_inline" else "") ++
    (if f.noinline then " noinline" else "") ++
    (match f.align with
     | some a => s!" align {a}"
     | none => "")
  return s!"function {symName ext f.symbol} {link} {defn}{flags}{symAttrs f.attrs} : {← funTy (listedType f)}"

def compLines (c : Composite) : N (Array String) := do
  let kw := if c.isUnion then "union" else "struct"
  let mut out := #[s!"{kw} size {c.size} align {c.align}{if c.packed then " packed" else ""}{if c.complete then "" else " incomplete"}"]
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
contents, with the composites they refer to left unnamed. -/
def shallowKey (c : Composite) : String :=
  let shallow (q : QualType) : String := (((ty q).run {}).1)
  s!"{c.isUnion} {c.size} {c.align} {c.packed} " ++
    " ".intercalate (c.members.toList.map fun m => s!"{m.name} {m.offset} {m.bitField.map (·.bitPos)} {shallow m.type}")

/-- The normalised listing. -/
def decls (p : Program) : String := Id.run do
  let strs := strings p
  let ext := listedNames (p.globals.filter (!isGenerated ·) |> fun gs => { p with globals := gs })
  let objs := (p.globals.filter (!isGenerated ·)).qsort (fun a b => symName ext a.symbol < symName ext b.symbol)
  let fns := p.functions.qsort (fun a b => symName ext a.symbol < symName ext b.symbol)
  let run : N (Array String) := do
    let mut out := #[]
    for g in objs do out := out ++ (← objectLines ext strs g)
    for f in fns do out := out.push (← functionLine ext f)
    -- The composites and enums reached, then the others.
    let rest := (List.range p.composites.size).filter fun i =>
      i != 0 && (p.composites[i]?.map (·.complete)).getD false
    -- Largest first, so that a composite reached only from another one is
    -- numbered from it, not by its own contents.
    let keys := p.composites.map shallowKey
    let rest := (rest.toArray.qsort fun a b => keys[a]! > keys[b]!)
    let erest := ((List.range p.enums.size).toArray.qsort fun a b =>
      toString (p.enums[a]!.enumerators.map (·.2)).toList < toString (p.enums[b]!.enumerators.map (·.2)).toList)
    -- The queue grows while it is printed; when it runs out, the next
    -- composite not reached joins it.
    let mut k := 0
    let mut r := 0
    while true do
      if k < (← get).compOrder.size then
        let id := (← get).compOrder[k]!
        let ls ← compLines p.composites[id]!
        out := out.push s!"composite C{k + 1} {ls[0]!}" ++ ls.extract 1 ls.size
        k := k + 1
      else if h : r < rest.size then
        let _ ← compRef rest[r]
        r := r + 1
      else break
    for i in erest do let _ ← enumRef i
    let order := (← get).enumOrder
    for h : j in [0:order.size] do
      out := out ++ (enumLines p.enums[order[j]]!).map (s!"E{j + 1} " ++ ·)
    return out
  let (out, _) := run.run {}
  return "\n".intercalate out.toList ++ "\n"

end CFrontend.Emit.Normal
