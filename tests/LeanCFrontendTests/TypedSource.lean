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
  let ops := ss.filterMap fun s => match field s "operand" with
    | some (.obj o) => field o "kind"
    | _ => none
  let vals := ss.filterMap fun s => match field s "value" with
    | some (.obj o) => field o "kind"
    | _ => none
  let vs := ofKind j "vlaSizeofExpr"
  if ss.size != 1 then some s!"expected 1 sizeofExpr node, got {ss.size}"
  else if vs.size != 1 then some s!"expected 1 vlaSizeofExpr node, got {vs.size}"
  else if ops != #[.str "paren"] then some s!"operands {ops.map (·.render)}"
  else if vals != #[.str "sizeofType"] then some s!"values {vals.map (·.render)}"
  else match field vs[0]! "operand", field vs[0]! "size", field vs[0]! "evaluate" with
    | some (.obj o), some (.obj _), some (.bool false) =>
      if field o "kind" == some (.str "var") then none else some "the VLA sizeof operand is not `a`"
    | _, _, _ => some "the VLA sizeof has no operand, size, or evaluate false"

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
  else if (typed.filter fun fs => field fs "kind" == some (.str "conv") &&
      field fs "fromCast" == some (.bool true)).isEmpty then
    some "no cast to myint (a conv with fromCast)"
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

/-- A typed source tree's JSON grows linearly with nested `sizeof`s of
variable length arrays: each operand is stored once, with whether it is
evaluated, and lowering builds its evaluation (not a second copy). -/
def nestedVlaSizeof : TestCase :=
  let depth := 14
  let inner := (List.range depth).foldl (fun acc _ => s!"sizeof *(p + {acc})") "0"
  let src := s!"int f(int n) \{ int a[n][n]; int (*p)[n] = a; return (int)({inner}); }\n"
  { name := "nested VLA sizeofs store each operand once",
    run := pure <| match typeSource env src, elaborate env src with
      | .ok t, .ok e =>
        let typed := TypedSource.JsonCodec.encodeString t.program
        match Json.parse typed with
        | .error err => some err
        | .ok j =>
          let vs := ofKind j "vlaSizeofExpr"
          if vs.size != depth then some s!"expected {depth} vlaSizeofExpr nodes, got {vs.size}"
          -- Each operand but the innermost, `*(p + 0)`, reads more than `p`.
          else if (vs.filter (field · "evaluate" == some (.bool true))).size != depth - 1 then
            some "the operands to evaluate are not those with a nontrivial index"
          else if typed.length > 60000 then some s!"the typed JSON is {typed.length} bytes"
          else match TypedSource.lower t.program with
            | .ok p => if Ast.JsonCodec.encodeString p == Ast.JsonCodec.encodeString e.program then none
              else some "lowering is not the elaborated program"
            | .error err => some s!"lowering failed: {err.msg}"
      | _, _ => some "does not elaborate" }

def callSrc : String :=
  "int g(int);\nint h(int x) { int (*fp)(int) = g; return (g)(x) + ((fp))(1); }\n"

def callParens : TestCase := onJson "a call's parenthesised designator keeps its parentheses" callSrc fun j =>
  let ps := ofKind j "paren"
  -- `(g)`, `((fp))` and `(fp)`.
  if ps.size != 3 then some s!"expected 3 paren nodes, got {ps.size}"
  else if (objects j).any fun fs => (field fs "span").isSome && spanOf fs == some (0, 0) then
    some "an expression without a span"
  else none

def noEmptySpans (name src : String) : TestCase := onJson name src fun j =>
  let empty := (objects j).filter fun fs => (field fs "span").isSome && spanOf fs == some (0, 0)
  if empty.isEmpty then none else some s!"{empty.size} expressions without a span"

def atomicLoadSpans : TestCase := noEmptySpans "atomic loads have their operand's span"
  ("_Atomic int x; struct S { int a[8]; }; _Atomic struct S s;\n" ++
   "struct S f(void) { for (x; x; x) ; return s; }\n")

/-- `encodeChecked` writes the target by name, so it refuses a target that
is not the built-in one of that name. -/
def targetFacts : TestCase :=
  { name := "the typed JSON refuses a target not built in",
    run := pure <| match typeSource env "int x;\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let p := t.program
        let changed := { p with target := { p.target with lockFreeSizes := [] } }
        let renamed := { p with target := { p.target with name := "nonesuch" } }
        if (TypedSource.JsonCodec.encodeChecked p).toOption.isNone then some "the built-in target is refused"
        else if (TypedSource.JsonCodec.encodeChecked changed).toOption.isSome then
          some "a target with other lock-free sizes is encoded under the built-in name"
        else if (TypedSource.JsonCodec.encodeChecked renamed).toOption.isSome then
          some "a target of unknown name is encoded"
        else none }

def staticInitSrc : String := "typedef int I;\nstatic int z = (sizeof ((I)1));\nint w;\n"

def staticInits : TestCase := onJson "static initialisers are kept typed, as written" staticInitSrc fun j =>
  match j with
  | .obj fs => match field fs "globalInits" with
    | some (.arr #[some1, .null]) =>
      let inner := objects some1
      let has k := inner.any (field · "kind" == some (.str k))
      if !has "paren" then some "no paren in z's initialiser"
      else if !has "sizeofExpr" then some "no sizeofExpr in z's initialiser"
      else if !(inner.any fun o => field o "kind" == some (.str "conv") && field o "fromCast" == some (.bool true))
        then some "no cast in z's initialiser"
      else match typeSource env staticInitSrc with
        | .ok t => match TypedSource.JsonCodec.roundTrip t.program with
          | .ok _ => none
          | .error e => some e
        | .error _ => some "does not type"
    | some v => some s!"globalInits is {v.render}"
    | none => some "no globalInits"
  | _ => some "not an object"

/-- The source traversal visits what is written (each parenthesised
expression and each `sizeof` operand); the evaluation traversal does not. -/
def traversals : TestCase :=
  { name := "the source traversal visits what the evaluation traversal skips",
    run := pure <| match typeSource env "int f(int x) { return (x) + (int)sizeof (x + 1); }\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let count (src : Bool) := t.program.functions.foldl (init := (0, 0)) fun acc d => match d.body with
          | some b =>
            -- What each node is: as written for the source traversal, and
            -- through its parentheses for the evaluation traversal.
            let f := fun (n : Nat × Nat) (e : TypedSource.Expr) =>
              match if src then e.rawNode else e.node with
              | .var _ => (n.1 + 1, n.2)
              | .arith .. => (n.1, n.2 + 1)
              | _ => n
            if src then TypedSource.foldSrcS f (fun n _ => n) acc b.body
            else TypedSource.foldS f (fun n _ => n) acc b.body
          | none => acc
        -- Written: `x` twice, `+` twice. Evaluated: `x` once (its paren,
        -- which the evaluation traversal looks through), `+` once.
        if count true != (2, 2) then some s!"source traversal counts {count true}"
        else if count false != (1, 1) then some s!"evaluation traversal counts {count false}"
        else none }

/-- On `src`: the typed JSON passes `test`, round-trips, and lowering gives
`elaborate`'s program. -/
def asWritten (name src : String) (test : Json → Option String) : TestCase :=
  { name, run := pure <| match typedJson src with
      | .error e => some e
      | .ok j => match test j with
        | some e => some e
        | none => match typeSource env src, elaborate env src with
          | .ok t, .ok e => match TypedSource.JsonCodec.roundTrip t.program, TypedSource.lower t.program with
            | .error err, _ => some s!"round trip: {err}"
            | _, .error err => some s!"lowering failed: {err.msg}"
            | .ok _, .ok p =>
              if Ast.JsonCodec.encodeString p == Ast.JsonCodec.encodeString e.program then none
              else some "lowering is not the elaborated program"
          | _, _ => some "does not elaborate" }

/-- The objects of kind `k` (statements and initialisers included). -/
def kindObjs (j : Json) (k : String) : Array (Array (String × Json)) :=
  (objects j).filter fun fs => field fs "kind" == some (.str k)

def initSrc : String :=
  "struct P { int x, y; };
" ++
  "int f(int n) { int a[4] = { [2] = n, [0 ... 1] = n++, 7 }; struct P p = { .y = 1 };
" ++
  "  int *q = (int[]){ [1] = 2 }; char s[4] = \"ab\"; return a[0] + p.x + q[1] + s[0]; }\n"

def designatedInits : TestCase := asWritten "automatic initialisers are kept as written" initSrc fun j =>
  let objs := kindObjs j "initObject"
  let inits := (kindObjs j "init")
  let lits := ofKind j "compoundLit"
  if objs.size != 4 then some s!"expected 4 initObject statements, got {objs.size}"
  -- Only the range temporary's object is declared by `init`, without steps.
  else if inits.any (fun fs => field fs "steps" != some (.arr #[])) then some "an init statement with steps"
  else if (kindObjs j "rangeValue").size != 1 then some "the range's value is not a rangeValue"
  else if (objects j).any (fun fs => field fs "kind" == some (.str "store")) then some "a step in the tree"
  else match lits[0]? >>= (field · "init") with
    | some (.obj fs) => if field fs "kind" == some (.str "array") then none else some "the literal's init"
    | _ => some "no compound literal with an initialiser"

def vlaSrc : String :=
  "int f(int n, int m) { int a[n][m][3]; int (*p)[n] = (int (*)[n]) 0;
" ++
  "  return (int) (sizeof (int[n + 1]) + sizeof a + (p != 0)); }\n"

def vlaDeclarators : TestCase := asWritten "variably modified declarators are kept as written" vlaSrc fun j =>
  let objs := kindObjs j "vlaObject"
  if objs.size != 1 then some s!"expected 1 vlaObject statement, got {objs.size}"
  else if (kindObjs j "vlaAlloc").size != 0 then some "a vlaAlloc in the tree"
  else if objs.any (fun fs => field fs "elemSize" != some (.num 12)) then some "the element size is not 12"
  else if (kindObjs j "vlaBoundExpr").size != 0 then some "a vlaBoundExpr in the tree"
  else if (kindObjs j "vmTypeName").size != 2 then
    some s!"expected 2 vmTypeName nodes, got {(kindObjs j "vmTypeName").size}"
  else none

def typeofSrc : String :=
  "int f(int n) { int (*p)[n] = 0; __typeof__ (p++) q = p; int k = sizeof (__typeof__ (*p++));
" ++
  "  return (int) k + (q != 0); }\n"

def typeofOperands : TestCase := asWritten "evaluated typeof operands are kept as written" typeofSrc fun j =>
  let ops := kindObjs j "typeofOperand"
  if ops.size != 2 then some s!"expected 2 typeofOperand statements, got {ops.size}"
  else
    let kinds := ops.map fun fs => match field fs "operand" with
      | some (.obj o) => field o "kind"
      | _ => none
    if kinds != #[some (.str "vmPtrIncDec"), some (.str "deref")] then some "the operands are not as written"
    else none

def genericSrc : String :=
  "int f(int n) { return _Generic(n, long: (char *) \"l\", default: 2, int: n + 1); }\n"

def genericSelections : TestCase := asWritten "generic selections are kept as written" genericSrc fun j =>
  match (ofKind j "generic")[0]? with
  | none => some "no generic node"
  | some fs =>
    match field fs "associations", field fs "selected", field fs "control" with
    | some (.arr as), some (.num 2), some (.obj c) =>
      if as.size != 3 then some "not three associations"
      else if field c "kind" != some (.str "var") then some "the control is not the variable as written"
      else match (as[1]? : Option Json) with
        | some (.obj a) => if field a "type" == some .null then none else some "the default has a type"
        | _ => some "no default association"
    | _, _, _ => some "the selection's fields"

def typedefSrc : String :=
  "int f(int n) { typedef int Row[n]; typedef long L; Row r; L k = sizeof r; return (int) k; }\n"

def blockTypedefs : TestCase := asWritten "block-scope typedefs are kept as written" typedefSrc fun j =>
  let tds := kindObjs j "typedef"
  if tds.map (field · "name") != #[some (.str "Row"), some (.str "L")] then
    some s!"expected the typedefs Row and L, got {tds.size}"
  else none

def initvSrc : String :=
  "int f(void) { int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) }; return a[0] + a[1]; }\n"

def selfReadingInits : TestCase := asWritten "self-reading initialisers are hoisted by lowering" initvSrc fun j =>
  match (kindObjs j "initObject")[0]? with
  | none => some "no initObject statement"
  | some fs =>
    match field fs "temps" with
    | some (.arr ts) => if ts.size == 1 && (kindObjs j "init").size == 0 then none else some "the temporaries"
    | _ => some "no temps"

def builtinSrc : String :=
  "unsigned long f(int n, const char *s) { if (__builtin_expect(n, 0)) return __builtin_strlen(s);
" ++
  "  return (unsigned long) (__builtin_constant_p(n) + __builtin_inf()); }\n"

def builtinCalls : TestCase := asWritten "builtin calls are kept as written" builtinSrc fun j =>
  let names := (ofKind j "builtinCall").map (field · "name")
  let want := #["__builtin_expect", "__builtin_strlen", "__builtin_constant_p", "__builtin_inf"]
  if names != want.map (some ∘ Json.str) then some s!"the builtin calls: {names.size}" else none

def atomicCompoundSrc : String :=
  "_Atomic int a; _Atomic long double d; int f(int n) { a += n; d *= 2; return a++; }\n"

def atomicCompounds : TestCase := asWritten "compound assignments of atomic objects are kept as written"
    atomicCompoundSrc fun j =>
  let ops := (ofKind j "atomicCompound").map (field · "op")
  if ops != #["+=", "*=", "x++"].map (some ∘ Json.str) then some s!"the operators: {ops.size}" else none

def atomicBuiltinSrc : String :=
  "int a; long f(int n) { __atomic_store_n(&a, n, 5); return __sync_fetch_and_add(&a, 1); }\n"

def atomicBuiltins : TestCase := asWritten "atomic builtin calls are kept as written" atomicBuiltinSrc fun j =>
  let names := (ofKind j "builtinCall").map (field · "name")
  if names != #["__atomic_store_n", "__sync_fetch_and_add"].map (some ∘ Json.str) then
    some s!"the builtin calls: {names.size}"
  else none

/-- `elaborateFile` is typing then lowering, and its theorem holds. -/
example : @elaborateFile = fun env opts file => finishFile <$> typeFile env opts file :=
  funext fun env => funext fun opts => funext fun file => elaborateFile_eq env opts file

def suites : List (String × List TestCase) :=
  [("typed source tree", [parens, spans, sizeofOperands, constructs, typedefNames, roundTrip, ownFormat,
      lowers, noLoweringDiagnostics, nestedVlaSizeof, callParens, atomicLoadSpans, targetFacts, staticInits,
      traversals, designatedInits, vlaDeclarators, typeofOperands, genericSelections, blockTypedefs, selfReadingInits, builtinCalls, atomicCompounds, atomicBuiltins])]

end LeanCFrontendTests.TypedSourceTests
