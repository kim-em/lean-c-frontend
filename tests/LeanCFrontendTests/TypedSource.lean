/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for staged elaboration (PLAN.md, *Staged elaboration*;
`docs/AST.md`, *The typed source tree*): `typeSource` keeps the
parentheses, the `sizeof` operands, the typedef names and the spans; its
JSON round-trips and is its own format; `lower` of it is `elaborate`'s
program; and lowering reports no diagnostic of its own, on every warning
fixture.
-/

namespace LeanCFrontendTests.TypedSourceTests

open LeanCFrontend

def env : Env := Env.x86_64LinuxGlibc #[]

/-- The JSON of the typed source tree of `src`. -/
def typedJson (src : String) : Except String Json :=
  match typeSource env src with
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => match Json.parse (TypedSource.JsonCodec.encodeString t.program) with
    | .ok j => .ok j
    | .error e => .error s!"the encoding is not JSON: {e}"

/-- Every JSON object in `j` (`j` first, then depth first). -/
partial def objects (j : Json) : Array (Array (String × Json)) :=
  match j with
  | .obj fs => fs.foldl (fun acc (_, v) => acc ++ objects v) #[fs]
  | .arr xs => xs.foldl (fun acc x => acc ++ objects x) #[]
  | _ => #[]

def field (fs : Array (String × Json)) (k : String) : Option Json := (fs.find? (·.1 == k)).map (·.2)

/-- The expressions of kind `k` in the typed source tree. -/
def ofKind (j : Json) (k : String) : Array (Array (String × Json)) :=
  (objects j).filter fun fs => field fs "kind" == some (.str k) && (field fs "span").isSome

def spanOf (fs : Array (String × Json)) : Option (Int × Int) :=
  match field fs "span" with
  | some (.arr #[a, b]) => do return (← a.int?, ← b.int?)
  | _ => none

def onJson (name src : String) (test : Json → Option String) : TestCase :=
  { name, run := pure <| match typedJson src with
      | .ok j => test j
      | .error e => some e }

def src : String :=
  "typedef int myint;\n" ++
  "int g(int);\n" ++
  "int f(int n) { myint x = (myint)((n) + 1); x += 2; int a[n];\n" ++
  "  return ({ int y = x; y; }) + g(((x))) + (int)sizeof (a[0]) + (int)sizeof a; }\n"

def parens : TestCase := onJson "parentheses are paren nodes, each with its span" src fun j =>
  let ps := ofKind j "paren"
  -- `((n) + 1)`, `(n)`, `((x))`, `(x)` and `(a[0])`.
  if ps.size != 5 then some s!"expected 5 paren nodes, got {ps.size}" else
  -- Each paren's span strictly contains the span of the expression in it.
  let bad := ps.filter fun p => match field p "e" with
    | some (.obj inner) => match spanOf p, spanOf inner with
      | some (a, b), some (c, d) => !(a + 1 == c && d + 1 == b)
      | _, _ => true
    | _ => true
  if bad.isEmpty then none else some s!"{bad.size} paren nodes whose span is not one token either side of their operand's"

def spans : TestCase := onJson "every expression written has a span" src fun j =>
  let es := (objects j).filter fun fs => (field fs "span").isSome
  let empty := es.filter fun fs => spanOf fs == some (0, 0)
  if es.isEmpty then some "no spans"
  else if !empty.isEmpty then some s!"{empty.size} expressions without a span"
  else if es.any fun fs => match spanOf fs with | some (a, b) => a > b | none => true then
    some "a span that ends before it starts"
  else none

def sizeofOperands : TestCase := onJson "sizeof keeps its operand as written" src fun j =>
  let ss := ofKind j "sizeofExpr"
  if ss.size != 2 then some s!"expected 2 sizeofExpr nodes, got {ss.size}" else
  let ops := ss.filterMap fun s => match field s "operand" with
    | some (.obj o) => field o "kind"
    | _ => none
  let vals := ss.filterMap fun s => match field s "value" with
    | some (.obj o) => field o "kind"
    | _ => none
  if ops != #[.str "paren", .str "var"] then some s!"operands {ops.map (·.render)}"
  else if vals != #[.str "sizeofType", .str "vlaSizeof"] then some s!"values {vals.map (·.render)}"
  else none

def constructs : TestCase := onJson "compound assignments and statement expressions are kept" src fun j =>
  if (ofKind j "compoundAssign").size != 1 then some "no compoundAssign"
  else if (ofKind j "stmtExpr").size != 1 then some "no stmtExpr"
  else none

def typedefNames : TestCase := onJson "typedef names are kept" src fun j =>
  -- The cast `(myint)` and the object `x` have a type written `myint`.
  let types := match j with
    | .obj fs => match field fs "types" with | some (.arr ts) => ts | _ => #[]
    | _ => #[]
  let myint := (List.range types.size).filter fun i => match types[i]! with
    | .obj fs => field fs "written" == some (.str "myint")
    | _ => false
  let typed := (objects j).filter fun fs =>
    (field fs "span").isSome && match field fs "type" with
      | some t => myint.any fun i => t.int? == some i
      | none => false
  if myint.isEmpty then some "no type written myint"
  else if (typed.filter fun fs => field fs "kind" == some (.str "conv")).isEmpty then
    some "no conversion to myint (the cast)"
  else if (typed.filter fun fs => field fs "kind" == some (.str "var")).isEmpty then
    some "no use of x with its type myint"
  else none

def roundTrip : TestCase :=
  { name := "the typed source tree's JSON round-trips",
    run := pure <| match typeSource env src with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t => match TypedSource.JsonCodec.roundTrip t.program with
        | .ok _ => none
        | .error e => some e }

def ownFormat : TestCase :=
  { name := "the typed source tree's JSON is its own format",
    run := pure <| match typeSource env src, elaborate env src with
      | .ok t, .ok e =>
        let typed := TypedSource.JsonCodec.encodeString t.program
        let ast := Ast.JsonCodec.encodeString e.program
        if (typed.splitOn "\"format\":\"cfrontend/typed-source\"").length != 2 then
          some "no typed-source format name"
        else if (TypedSource.JsonCodec.decodeString ast).toOption.isSome then
          some "the typed decoder accepts the AST's JSON"
        else if (Ast.JsonCodec.decodeString typed).toOption.isSome then
          some "the AST decoder accepts the typed JSON"
        else none
      | _, _ => some "does not elaborate" }

/-- `lower (typeSource ...)` is `elaborate`'s program (the theorem
`elaborate_lower`, exercised), compared by its JSON. -/
def lowers : TestCase :=
  { name := "lower of the typed source tree is the elaborated program",
    run := pure <| match typeSource env src, elaborate env src with
      | .ok t, .ok e => match TypedSource.lower t.program with
        | .ok p => if Ast.JsonCodec.encodeString p == Ast.JsonCodec.encodeString e.program then none
          else some "different programs"
        | .error err => some s!"lowering failed: {err.msg}"
      | _, _ => some "does not elaborate" }

/-- Lowering reports nothing: on each warning fixture of tests/elab/warn,
`elaborate` gives exactly typing's diagnostics (and on success, the same
warnings), none of them `internal.*`. -/
def noLoweringDiagnostics : TestCase :=
  { name := "lowering reports no diagnostics (tests/elab/warn)",
    run := do
      let dir : System.FilePath := "tests/elab/warn"
      if !(← dir.pathExists) then return some s!"no {dir} (run from the repository root)"
      let fs := (← dir.readDir).filter (·.fileName.endsWith ".c") |>.qsort (·.fileName < ·.fileName)
      let mut checked := 0
      for f in fs do
        let text ← IO.FS.readFile f.path
        let render (ds : Array Diagnostic) := ds.toList.map (·.render)
        match typeSource env text, elaborate env text with
        | .ok t, .ok e =>
          if render t.diagnostics != render e.diagnostics then
            return some s!"{f.fileName}: elaborate's diagnostics are not typing's"
          if e.diagnostics.any (·.id.startsWith "internal.") then
            return some s!"{f.fileName}: an internal diagnostic"
          checked := checked + 1
        | .error a, .error b =>
          if render a != render b then return some s!"{f.fileName}: different errors"
        | .ok _, .error ds => return some s!"{f.fileName}: typing succeeds, elaboration fails: {render ds}"
        | .error _, .ok _ => return some s!"{f.fileName}: typing fails, elaboration succeeds"
      if checked < 20 then return some s!"only {checked} warning fixtures type in the default environment"
      return none }

def suites : List (String × List TestCase) :=
  [("typed source tree", [parens, spans, sizeofOperands, constructs, typedefNames, roundTrip, ownFormat,
      lowers, noLoweringDiagnostics])]

end LeanCFrontendTests.TypedSourceTests
