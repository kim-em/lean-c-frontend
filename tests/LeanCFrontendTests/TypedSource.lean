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

/-- A read-modify-write loop whose order is known only at run time has
the order's temporary (`orderTmp`), which the decoder requires. -/
def rmwOrderTmp : TestCase :=
  { name := "the typed decoder requires a run-time order's temporary",
    run := pure <| match typeSource env
        "_Atomic __int128 x;\n__int128 f(int o) { return __atomic_fetch_add(&x, 1, o); }\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let j := TypedSource.JsonCodec.encodeString t.program
        match j.splitOn "\"orderTmp\":" with
        | [pre, post] =>
          -- Without the member (its string value and the comma after it).
          let rest := (post.dropWhile (· != ',')).drop 1
          let without := pre ++ rest.toString
          if (TypedSource.JsonCodec.decodeString j).toOption.isNone then some "the encoding does not decode"
          else if (TypedSource.JsonCodec.decodeString without).toOption.isSome then
            some "a run-time order without its temporary decodes"
          else none
        | ps => some s!"{ps.length - 1} orderTmp members" }

/-- Linking's relations of composites (`linkedForward`, `linkedCompatible`,
#580) are refused in a typed source tree, which no linking makes: the
typed decoder does not check them as the AST's does. -/
def noLinkedRelations : TestCase :=
  { name := "the typed decoder refuses linking's relations of composites",
    run := pure <| match typeSource env "struct S { int a; } s;\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let j := TypedSource.JsonCodec.encodeString t.program
        let key := "\"inFunction\":false,\"defRange\""
        match j.splitOn key with
        | pre :: rest@(_ :: _) =>
          let bad (field : String) :=
            pre ++ s!"\"inFunction\":false,\"{field}\":[0],\"defRange\"" ++ key.intercalate rest
          if (TypedSource.JsonCodec.decodeString j).toOption.isNone then some "the encoding does not decode"
          else
            ["linkedCompatible", "linkedForward"].findSome? fun field =>
              match TypedSource.JsonCodec.decodeString (bad field) with
              | .ok _ => some s!"a composite with {field} entries decodes"
              | .error e =>
                -- (`linkedForward` on this complete entry is refused as on
                -- any complete one.)
                if (e.msg.splitOn "which only linking sets").length == 2 ||
                    (field == "linkedForward" && (e.msg.splitOn "complete or untagged").length == 2) then none
                else some s!"{field}: unexpected error {e.msg}"
        | _ => some "no composite with a definition range" }

/-- The marker of a size expression that `sizeof` drops, and the
capabilities (#386): the typed source tree's encoding and the AST's both
start with the capabilities and keep the marker; each decoder reads a
document without them (an earlier commit's), as unmarked, and its
re-encoding with the capabilities it declared is the unmarked document
with an empty list (and `encodeString` claims the default ones). -/
def erasedVMMarker : TestCase :=
  { name := "the typed and AST encodings keep erasedVM, and read documents without capabilities",
    run := pure <| do
      let src := "int f(void) { int n = 0; (void)sizeof(int (*)[++n]); return n; }\n"
      let caps := ",\"capabilities\":[\"sizeof-erased-vm\",\"used-externals\"]"
      let old (s : String) := (s.replace caps "").replace ",\"erasedVM\":true" ""
      match typeSource env src, elaborate env src with
      | .ok t, .ok e =>
        let typed := TypedSource.JsonCodec.encodeString t.program
        let ast := Ast.JsonCodec.encodeString e.program
        if (typed.splitOn caps).length != 2 || (ast.splitOn caps).length != 2 then
          some "an encoding without the capabilities"
        else if (typed.splitOn "\"erasedVM\":true").length != 2 ||
            (ast.splitOn "\"erasedVM\":true").length != 2 then
          some "an encoding without exactly one marked node"
        else match TypedSource.JsonCodec.decodeString (old typed), Ast.JsonCodec.decodeString (old ast) with
          | .ok t', .ok p' =>
            let unmarked (s : String) := (old s).replace "\"version\":1" ("\"version\":1" ++ caps)
            if TypedSource.JsonCodec.encodeString t' != unmarked typed then
              some "the typed tree read without the capabilities does not re-encode unmarked"
            else if Ast.JsonCodec.encodeString p' != unmarked ast then
              some "the AST read without the capabilities does not re-encode unmarked"
            else match TypedSource.JsonCodec.decodeBytesWithCapabilities (old typed).toUTF8,
                Ast.JsonCodec.decodeBytesWithCapabilities (old ast).toUTF8,
                Ast.JsonCodec.decodeBytesWithCapabilities ast.toUTF8 with
              | .ok (t'', ct), .ok (p'', ca), .ok (_, cn) =>
                let empty (s : String) := (old s).replace "\"version\":1" "\"version\":1,\"capabilities\":[]"
                if !ct.isEmpty || !ca.isEmpty || cn != Ast.JsonCodec.capabilities then
                  some "the capabilities read are not the ones declared"
                else if (TypedSource.JsonCodec.encodeStringAux t'' ct).1 != empty typed ||
                    (Ast.JsonCodec.encodeStringAux p'' ca).1 != empty ast then
                  some "a document without the capabilities does not re-encode with none"
                else none
              | _, _, _ => some "decodeBytesWithCapabilities refuses a document"

          | _, _ => some "a document without the capabilities does not decode"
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
          -- Every operand reads `p` (decision 55, #219), the innermost,
          -- `*(p + 0)`, too.
          else if (vs.filter (field · "evaluate" == some (.bool true))).size != depth then
            some "not every operand is evaluated"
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
  -- (Not starting with `_Atomic`, whose `atomicBase` part has the span of
  -- the first token, `(0, 0)`.)
  ("int y; _Atomic int x; struct S { int a[8]; }; _Atomic struct S s;\n" ++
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
      -- The value typing folded, from which lowering makes the object's
      -- initialiser, which the tree's objects do not have.
      else if !(inner.any fun o => field o "kind" == some (.str "scalar") &&
          (match field o "value" with
           | some (.obj v) => field v "kind" == some (.str "intConst")
           | _ => false)) then some "no folded value in z's initialiser"
      else if (match field fs "globals" with
          | some (.arr gs) => gs.any fun g => match g with
            | .obj g => match field g "init" with
              | some .null | none => false
              | some _ => true
            | _ => false
          | _ => true : Bool) then some "an object of the tree has an evaluated initialiser"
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

/-- The source traversal visits the operands of an atomic compound
assignment and of an atomic builtin as written, once each, and not again
in the operation typing resolved (which holds them too). -/
def atomicSourceOperands : TestCase :=
  { name := "the source traversal visits atomic operands once",
    run := pure <| match typeSource env
        ("int g(void);\n_Atomic int x, y; int z;\n" ++
         "void f(void) { x += g(); x += (y -= g()); y++; __atomic_fetch_add(&z, g(), 5); }\n") with
      | .error _ => some "does not type"
      | .ok t =>
        let calls := t.program.functions.foldl (init := 0) fun acc d => match d.body with
          | some b => TypedSource.foldSrcS (fun n (e : TypedSource.Expr) => match e.rawNode with
              | .call .. => n + 1
              | _ => n) (fun n _ => n) acc b.body
          | none => acc
        -- `g()` is written three times.
        if calls != 3 then some s!"the source traversal visits {calls} calls" else none }

/-- An atomic compound assignment `d` deep in the operand of another, of
`v`: `v += (v += (... 1))`. -/
def nestedCompound (v : String) : Nat → String
  | 0 => "1"
  | d + 1 => s!"{v} += ({nestedCompound v d})"

def compoundSrc (d : Nat) : String :=
  "_Atomic int a; _Atomic long double ld; int g(int);\n" ++
  s!"void f(void) \{ {nestedCompound "a" d}; {nestedCompound "ld" d}; a++; --ld; }\n"

/-- The lowering of an atomic compound assignment names its operands as
written (`compoundOperand`, #660) rather than writing them again, so the
typed JSON of nested ones grows linearly with their depth (it doubled at
each level); it round-trips, and decoding it, which shares each operand
with its place in the lowering again, lowers to the elaborated program. -/
def atomicCompoundOperands : TestCase :=
  { name := "the lowering of an atomic compound assignment names its operands",
    run := pure <| Id.run do
      let size (d : Nat) : Except String Nat := match typeSource env (compoundSrc d) with
        | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => match TypedSource.JsonCodec.roundTrip t.program with
          | .ok s => .ok s.utf8ByteSize
          | .error e => .error e
      match size 10, size 20 with
      | .ok s10, .ok s20 =>
        -- (Linear: ten more levels of each kind add about the same again.)
        if s20 > 3 * s10 then return some s!"{s10} bytes at depth 10, {s20} at depth 20"
      | .error e, _ | _, .error e => return some e
      match typeSource env (compoundSrc 3), elaborate env (compoundSrc 3) with
      | .ok t, .ok e =>
        let s := TypedSource.JsonCodec.encodeString t.program
        -- Eight assignments, each written once: none is a copy inside a
        -- lowering, which names it.
        let count (k : String) := (s.splitOn k).length - 1
        if count "\"kind\":\"atomicCompound\"" != 8 then
          return some s!"{count "\"kind\":\"atomicCompound\""} atomicCompound nodes"
        if count "{\"kind\":\"compoundOperand\",\"operand\":\"rhs\"}" == 0 then return some "no rhs named"
        if count "{\"kind\":\"compoundOperand\",\"operand\":\"lhs\"}" == 0 then return some "no lhs named"
        match TypedSource.JsonCodec.decodeString s with
        | .error err => return some s!"does not decode: {err.msg}"
        | .ok q => match TypedSource.lower q with
          | .ok p =>
            if Ast.JsonCodec.encodeString p != Ast.JsonCodec.encodeString e.program then
              return some "the decoded tree lowers to another program"
            return none
          | .error err => return some s!"lowering failed: {err.msg}"
      | _, _ => return some "does not elaborate" }

/-- A `compoundOperand` is refused outside the lowering of an atomic
compound assignment, and `rhs` in that of an increment or decrement,
which has none (#660). -/
def compoundOperandRefused : TestCase :=
  { name := "the typed decoder refuses an operand named outside its lowering",
    run := pure <| match typeSource env "_Atomic int a; int g(int);\nvoid f(void) { a++; g(5); }\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let s := TypedSource.JsonCodec.encodeString t.program
        let lhs := "{\"kind\":\"compoundOperand\",\"operand\":\"lhs\"}"
        let rhs := "{\"kind\":\"compoundOperand\",\"operand\":\"rhs\"}"
        -- `g (5)`'s argument replaced by a name of an operand.
        let outside := match s.splitOn "\"args\":[{\"kind\":\"intConst\"" with
          | [pre, post] => match post.splitOn "\"value\":5}" with
            | _ :: rest => some (pre ++ "\"args\":[" ++ lhs ++ "\"value\":5}".intercalate rest)
            | [] => none
          | _ => none
        if (s.splitOn lhs).length != 2 then some "the increment's lowering does not name its object once"
        else if (TypedSource.JsonCodec.decodeString s).toOption.isNone then some "the encoding does not decode"
        else if (TypedSource.JsonCodec.decodeString (s.replace lhs rhs)).toOption.isSome then
          some "an increment's lowering naming its rhs decodes"
        else match outside with
          | none => some "no argument 5 found"
          | some o => if (TypedSource.JsonCodec.decodeString o).toOption.isSome then
              some "an operand named outside a lowering decodes" else none }

/-- `sameExprC` with `wr`, which the typed JSON's naming of the operands of
an atomic compound assignment relies on, is exact: two compound literals
whose initialisers differ only in a folded scalar's value (which typing
makes only in a static object's initialiser) differ (#660's review). -/
def sameExprExact : TestCase :=
  { name := "sameExprC with wr tells folded scalar values apart",
    run := pure <| Id.run do
      let int : Ast.QualType := .ofType (.int .int)
      let one : TypedSource.Expr := .mk (.intConst 1) int .rvalue default {}
      let lit (n : Int) : TypedSource.Expr :=
        .mk (.compoundLit "x" (.scalar one (.mk (.intConst n) int .rvalue default) none 0) none) int .lvalue
          default {}
      if (TypedSource.sameExprC true (lit 1) (lit 2)).1 then return some "different folded values are the same"
      if !(TypedSource.sameExprC true (lit 1) (lit 1)).1 then return some "equal literals differ"
      if !(TypedSource.sameExprC false (lit 1) (lit 2)).1 then return some "without wr, scalars are compared"
      return none }

/-! The programs these fixtures lower to, as the elaborator before the
split gave them (`lean-cfront --emit=decls` built at a7f1831, before
#268): the declarations, tables and normalised bodies (`Emit.Normal.decls`),
so that a change of lowering's steps, their order, an evaluation added or
lost, or a temporary moved, shows here. -/

def initDecls : String :=
  "function f external external definition : fn(int) -> int\n" ++
  "composite C1 struct size 8 align 4\n" ++
  "  member x offset 0 align 4 : int\n" ++
  "  member y offset 4 align 4 : int\n" ++
  "body f (v1 : int)\n" ++
  "  (= (* (ptr+ v2 0:int)) (= v3 (post++.s32 int v1)))\n" ++
  "  (= (* (ptr+ v2 1:int)) v3)\n" ++
  "  (= (* (ptr+ v2 2:int)) 7:int)\n" ++
  "  (= (* (ptr+ v2 3:int)) 0:int)\n" ++
  "  (= (. v4 C1#0) 0:int)\n" ++
  "  (= (. v4 C1#1) 1:int)\n" ++
  "  (= v5 (* (, (, (= (* (ptr+ v6 0:int)) 0:int) (= (* (ptr+ v6 1:int)) 2:int)) (& v6))))\n" ++
  "  (string v7 [97, 98])\n" ++
  "  return (+.s32 (+.s32 (+.s32 (* (ptr+ v2 0:int)) (. v4 C1#0)) (* (ptr+ v5 1:int))) ((int) (* (ptr+ v7 0:int))))\n" ++
  "  locals v2 : [4]int align 4, v3 : int align 4, v4 : C1 align 4, v5 : *int align 8, v6 : [2]int align 4, v7 : [4]char align 1\n"

def vlaDecls : String :=
  "function f external external definition : fn(int, int) -> int\n" ++
  "body f (v1 : int, v2 : int)\n" ++
  "  vla-bound v3 v2\n" ++
  "  vla-bound v4 v1\n" ++
  "  vla-alloc v5 (*.u64 v4 (*.u64 v3 12:unsigned long)) align 4\n" ++
  "  vla-bound v6 v1\n" ++
  "  (= v7 ((*[*]int) (vla-bound v8 v1 ((*[*]int) 0:int))))\n" ++
  "  vla-exit [v5]\n" ++
  "  return ((int) (+.u64 (+.u64 (vla-bound v9 (+.s32 v1 1:int) (*.u64 v9 4:unsigned long)) (*.u64 v4 (*.u64 v3 12:unsigned long))) ((unsigned long) (!=.p v7 0:int))))\n" ++
  "  vla-free [v5]\n" ++
  "  locals v3 : unsigned long align 8, v4 : unsigned long align 8, v6 : unsigned long align 8, v7 : *[*]int align 8, v8 : unsigned long align 8, v9 : unsigned long align 8\n"

def typeofDecls : String :=
  "function f external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  vla-bound v2 v1\n" ++
  "  (= v3 ((*[*]int) 0:int))\n" ++
  "  ((void) (vmptrpost++ v3 (*.u64 v2 4:unsigned long)))\n" ++
  "  (= v4 v3)\n" ++
  "  (= v5 ((int) (, ({ ((void) (* (vmptrpost++ v3 (*.u64 v2 4:unsigned long)))) }) (*.u64 v2 4:unsigned long))))\n" ++
  "  return (+.s32 v5 (!=.p v4 0:int))\n" ++
  "  locals v2 : unsigned long align 8, v3 : *[*]int align 8, v4 : *[*]int align 8, v5 : int align 4\n"

def genericDecls : String :=
  "function f external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  return (+.s32 v1 1:int)\n"

def typedefDecls : String :=
  "function f external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  vla-bound v2 v1\n" ++
  "  vla-alloc v3 (*.u64 v2 4:unsigned long) align 4\n" ++
  "  (= v4 ((long) (*.u64 v2 4:unsigned long)))\n" ++
  "  vla-exit [v3]\n" ++
  "  return ((int) v4)\n" ++
  "  vla-free [v3]\n" ++
  "  locals v2 : unsigned long align 8, v4 : long align 8\n"

def initvDecls : String :=
  "function f external external definition : fn() -> int\n" ++
  "body f ()\n" ++
  "  (= (* (ptr+ v1 1:int)) 1:int)\n" ++
  "  (= (* (ptr+ v1 0:int)) (, (= (* (ptr+ v1 1:int)) 9:int) 2:int))\n" ++
  "  return (+.s32 (* (ptr+ v1 0:int)) (* (ptr+ v1 1:int)))\n" ++
  "  locals v1 : [2]int align 4\n"

def builtinDecls : String :=
  "function f external external definition : fn(int, *const char) -> unsigned long\n" ++
  "function strlen external no definition : fn(*const char) -> unsigned long\n" ++
  "body f (v1 : int, v2 : *const char)\n" ++
  "  if ((long) v1)\n" ++
  "    return (call @strlen v2)\n" ++
  "  end\n" ++
  "  return ((unsigned long) (+.d ((double) 0:int) f9218868437227405312:double))\n"

def nanDecls : String :=
  "function f external external definition : fn() -> double\n" ++
  "body f ()\n" ++
  "  return (+.d f9221120237041090560:double ((double) f2143289344:float))\n"

def atomicCompoundDecls : String :=
  "object a external definition align 4 : _Atomic(int)\n" ++
  "object d external definition align 16 : _Atomic(long double)\n" ++
  "function __atomic_compare_exchange external no definition : fn(unsigned long, *void, *void, *void, int, int) -> _Bool\n" ++
  "function __atomic_load external no definition : fn(unsigned long, *void, *void, int) -> void\n" ++
  "function f external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  (atomic-rmw +.s32 int.seq_cst @a v1)\n" ++
  "  ({ (call @__atomic_load 16:unsigned long ((*void) (& @d)) ((*void) (& v2)) (, ((void) (= v3 ((long double) 2:int))) 5:int)); do;   (= v4 v2);   (*=.ld long double v4 v3); while (! (call @__atomic_compare_exchange 16:unsigned long ((*void) (& @d)) ((*void) (& v2)) ((*void) (& v4)) 5:int 5:int)); v4 })\n" ++
  "  return (atomic-rmw +.s32 int fetch-old.seq_cst @a 1:int)\n" ++
  "  locals v2 : long double align 16, v3 : long double align 16, v4 : long double align 16\n"

def atomicBuiltinDecls : String :=
  "object a external definition align 4 : int\n" ++
  "function f external external definition : fn(int) -> long\n" ++
  "body f (v1 : int)\n" ++
  "  (atomic-store.seq_cst @a v1)\n" ++
  "  return ((long) (atomic-rmw +.u32 unsigned int fetch-old.seq_cst @a 1:unsigned int))\n"

def sourceOnlyDecls : String :=
  "function f external external definition : fn(int) -> int\n" ++
  "function g external external definition : fn() -> *const char\n" ++
  "composite C1 struct size 4 align 4\n" ++
  "  member b offset 0 align 4 : int\n" ++
  "composite C2 struct size 16 align 8\n" ++
  "  member a offset 0 align 4 : int\n" ++
  "  member s offset 8 align 8 : *char\n" ++
  "body f (v1 : int)\n" ++
  "  (= v2 1:int)\n" ++
  "  return (+.s32 (+.s32 v2 1:int) ((int) (sizeof C1 4)))\n" ++
  "  locals v2 : int align 4, v3 : C2 align 8\n" ++
  "body g ()\n" ++
  "  return @string char [108, 97, 116, 101, 114, 0]\n"

def nestedBuiltinsDecls : String :=
  "function f external external definition : fn(long, *char) -> *char\n" ++
  "function strchr external no definition : fn(*const char, int) -> *char\n" ++
  "body f (v1 : long, v2 : *char)\n" ++
  "  return (ptr+ (call @strchr ((*const char) (call @strchr ((*const char) v2) 1:int)) 2:int) v1)\n"

def splitRangeDecls : String :=
  "function f external external definition : fn() -> int\n" ++
  "function g external no definition : fn(int) -> int\n" ++
  "body f ()\n" ++
  "  (= (* (ptr+ v1 0:int)) (= v2 (call @g 1:int)))\n" ++
  "  (= (* (ptr+ v1 2:int)) v2)\n" ++
  "  (= (* (ptr+ v1 4:int)) v2)\n" ++
  "  (= (* (ptr+ v1 5:int)) v2)\n" ++
  "  (= (* (ptr+ v1 1:int)) 7:int)\n" ++
  "  (= (* (ptr+ v1 3:int)) 8:int)\n" ++
  "  return (+.s32 (* (ptr+ v1 0:int)) (* (ptr+ v1 5:int)))\n" ++
  "  locals v1 : [6]int align 4, v2 : int align 4\n"

/-- On `src`: the typed JSON passes `test`, round-trips, and lowering gives
`elaborate`'s program, which is `expected` (`Emit.Normal.decls`, recorded
before the split). -/
def asWritten (name src expected : String) (test : Json → Option String) : TestCase :=
  { name, run := pure <| match typedJson src with
      | .error e => some e
      | .ok j => match test j with
        | some e => some e
        | none => match typeSource env src, elaborate env src with
          | .ok t, .ok e => match TypedSource.JsonCodec.roundTrip t.program, TypedSource.lower t.program with
            | .error err, _ => some s!"round trip: {err}"
            | _, .error err => some s!"lowering failed: {err.msg}"
            | .ok _, .ok p =>
              if Ast.JsonCodec.encodeString p != Ast.JsonCodec.encodeString e.program then
                some "lowering is not the elaborated program"
              else
                let got := Emit.Normal.decls t.program.target p
                if got == expected then none else some s!"lowering gives\n{got}\nnot\n{expected}"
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

def designatedInits : TestCase := asWritten "automatic initialisers are kept as written" initSrc initDecls fun j =>
  let objs := kindObjs j "initObject"
  let inits := (kindObjs j "init")
  let lits := ofKind j "compoundLit"
  if objs.size != 4 then some s!"expected 4 initObject statements, got {objs.size}"
  -- Only the range temporary's object is declared by `init`, without steps.
  else if inits.any (fun fs => field fs "steps" != some (.arr #[])) then some "an init statement with steps"
  else if (kindObjs j "rangeValue").size != 1 then some "the range's value is not a rangeValue"
  else if (objects j).any (fun fs => field fs "kind" == some (.str "store")) then some "a step in the tree"
  else match lits[0]? >>= (field · "init") with
    | some (.obj fs) => if field fs "kind" == some (.str "list") then none else some "the literal's init"
    | _ => some "no compound literal with an initialiser"

def vlaSrc : String :=
  "int f(int n, int m) { int a[n][m][3]; int (*p)[n] = (int (*)[n]) 0;
" ++
  "  return (int) (sizeof (int[n + 1]) + sizeof a + (p != 0)); }\n"

def vlaDeclarators : TestCase := asWritten "variably modified declarators are kept as written" vlaSrc vlaDecls fun j =>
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

def typeofOperands : TestCase := asWritten "evaluated typeof operands are kept as written" typeofSrc typeofDecls fun j =>
  let ops := kindObjs j "typeofOperand"
  if ops.size != 2 then some s!"expected 2 typeofOperand statements, got {ops.size}"
  else
    let kinds := ops.map fun fs => match field fs "operand" with
      | some (.obj o) => field o "kind"
      | _ => none
    if kinds != #[some (.str "vmPtrIncDec"), some (.str "deref")] then some "the operands are not as written"
    else none

def typeofUnevalSrc : String :=
  "int g;\ntypeof(g + 1) h;\nint f(int n) { typeof(n * 2) b = 2; return (int) sizeof(typeof(b)); }\n"

def typeofUnevalDecls : String :=
  "object g external definition align 4 : int\n" ++
  "object h external definition align 4 : int\n" ++
  "function f external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  (= v2 2:int)\n" ++
  "  return ((int) (sizeof int 4))\n" ++
  "  locals v2 : int align 4\n"

/-- The kinds of the expressions of an array member `k` of `fs`. -/
def kindsOf (fs : Array (String × Json)) (k : String) : Array (Option Json) :=
  match field fs k with
  | some (.arr xs) => xs.map fun x => match x with
    | .obj o => field o "kind"
    | _ => none
  | _ => #[]

def typeofUnevaluated : TestCase := asWritten "typeof operands not evaluated are kept, typed"
    typeofUnevalSrc typeofUnevalDecls fun j =>
  let top := match j with | .obj fs => fs | _ => #[]
  let inBody := (objects j).filterMap fun fs =>
    if (field fs "knr").isSome then some (kindsOf fs "typeofOperands") else none
  if kindsOf top "typeofOperands" != #[some (.str "arith")] then some "the file-scope operand"
  else if inBody != #[#[some (.str "arith"), some (.str "var")]] then some "the body's operands"
  else none

def typeofKeptSrc : String :=
  "int g;\ntypeof(g) h;\n" ++
  "int f(int n) { return _Generic(n, int: 0, default: (typeof(n + 3))4) + " ++
  "__builtin_types_compatible_p(int[n + 1], int[n + 2]); }\n" ++
  "int k(int n) { typeof((typeof(n)) n) x = 1; return x; }\n"

def typeofKeptDecls : String :=
  "object g external definition align 4 : int\n" ++
  "object h external definition align 4 : int\n" ++
  "function f external external definition : fn(int) -> int\n" ++
  "function k external external definition : fn(int) -> int\n" ++
  "body f (v1 : int)\n" ++
  "  return (+.s32 0:int 1:int)\n" ++
  "body k (v1 : int)\n" ++
  "  (= v2 1:int)\n" ++
  "  return v2\n" ++
  "  locals v2 : int align 4\n"

/-- The `typeof` operands of a function body, by function name. -/
def bodyTypeofs (j : Json) (name : String) : Array (Array (String × Json)) :=
  match (objects j).find? fun fs => field fs "name" == some (.str name) && (field fs "body").isSome with
  | some fs => match field fs "body" >>= fun b => match b with | .obj o => field o "typeofOperands" | _ => none with
    | some (.arr xs) => xs.filterMap fun (x : Json) => match x with | .obj o => some o | _ => none
    | _ => #[]
  | none => #[]

def typeofKept : TestCase := asWritten
    "typeof operands are resolved, kept with unevaluated expressions, in source order, with VLA bounds"
    typeofKeptSrc typeofKeptDecls fun j =>
  let top := match j with | .obj fs => fs | _ => #[]
  let fileOps := match field top "typeofOperands" with
    | some (.arr xs) => xs.filterMap fun (x : Json) => match x with | .obj o => some o | _ => none
    | _ => #[]
  let globalSym := fileOps[0]? >>= (field · "v") >>= fun (v : Json) => match v with
    | .obj o => field o "symbol" | _ => none
  let spanFirst (o : Array (String × Json)) : Int := match field o "span" with
    | some (.arr #[.num a, _]) => a | _ => 0
  let kOps := bodyTypeofs j "k"
  let tc := (ofKind j "typesCompatible")[0]?
  let nBounds (k : String) := match tc >>= (field · k) with | some (.arr xs) => xs.size | _ => 0
  if globalSym != some (.str "g") then some "the file-scope operand does not name the symbol g"
  else if (bodyTypeofs j "f").size != 1 then some "the operand in the unselected association is not kept"
  else if kOps.size != 2 || spanFirst kOps[0]! > spanFirst kOps[1]! then some "the operands are not in source order"
  else if nBounds "aBounds" != 1 || nBounds "bBounds" != 1 then some "the bounds of types_compatible_p's types"
  else none

def offsetofSrc : String :=
  "struct S { int a; struct { char c[4]; }; };\n" ++
  "unsigned long f(void) { return __builtin_offsetof(struct S, c[2]) + __builtin_types_compatible_p(int, const int); }\n"

def offsetofDecls : String :=
  "function f external external definition : fn() -> unsigned long\n" ++
  "composite C1 struct size 8 align 4\n" ++
  "  member a offset 0 align 4 : int\n" ++
  "  member - offset 4 align 1 : C2\n" ++
  "composite C2 struct size 4 align 1\n" ++
  "  member c offset 0 align 1 : [4]char\n" ++
  "body f ()\n" ++
  "  return (+.u64 6:unsigned long 1:unsigned long)\n"

def offsetofNodes : TestCase := asWritten "offsetof and types_compatible_p are kept as written"
    offsetofSrc offsetofDecls fun j =>
  match (ofKind j "offsetof")[0]?, (ofKind j "typesCompatible")[0]? with
  | some o, some t =>
    let desigs := match field o "designators" with
      | some (.arr ds) => ds.map fun d => match d with
        | .obj fs => (field fs "kind", match field fs "path" with | some (.arr p) => p.size | _ => 0)
        | _ => (none, 0)
      | _ => #[]
    if desigs != #[(some (.str "member"), 2), (some (.str "index"), 0)] then some "the designators"
    else if kindsOf o "indices" != #[some (.str "intConst")] then some "the index expressions"
    else if (field t "a").isNone || (field t "b").isNone then some "the types"
    else none
  | _, _ => some "no offsetof or typesCompatible node"

def expectFenvSrc : String :=
  "#pragma STDC FENV_ACCESS ON\nlong f(void) { return __builtin_expect(1.0, 0); }\n"

/-- As the elaborator before the split (`main-6e0f9ab --emit=decls`). -/
def expectFenvDecls : String :=
  "function f external external definition : fn() -> long\n" ++
  "body f ()\n" ++
  "  return ((long).fenv f4607182418800017408:double)\n"

def expectFenv : TestCase := asWritten
    "under FENV_ACCESS, __builtin_expect's conversion of a floating constant is flagged"
    expectFenvSrc expectFenvDecls fun j =>
  match (ofKind j "builtinCall")[0]? >>= (field · "lowering") with
  | some (.obj l) => if field l "fenvAccess" == some (.bool true) then none else some "the lowering's flag"
  | _ => some "no builtin call"

def genericSrc : String :=
  "int f(int n) { return _Generic(n, long: (char *) \"l\", default: 2, int: n + 1); }\n"

def genericSelections : TestCase := asWritten "generic selections are kept as written" genericSrc genericDecls fun j =>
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

def blockTypedefs : TestCase := asWritten "block-scope typedefs are kept as written" typedefSrc typedefDecls fun j =>
  let tds := kindObjs j "typedef"
  if tds.map (field · "name") != #[some (.str "Row"), some (.str "L")] then
    some s!"expected the typedefs Row and L, got {tds.size}"
  else none

def initvSrc : String :=
  "int f(void) { int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) }; return a[0] + a[1]; }\n"

/-- A value that names the object stays in its step (decision 56): no
temporary, and lowering evaluates it at its store. -/
def selfReadingInits : TestCase := asWritten "self-reading initialisers stay in their steps" initvSrc initvDecls fun j =>
  match (kindObjs j "initObject")[0]? with
  | none => some "no initObject statement"
  | some fs =>
    if (field fs "temps").isSome then some "a temps member"
    else if (kindObjs j "init").size != 0 then some "an init statement"
    else none

def builtinSrc : String :=
  "unsigned long f(int n, const char *s) { if (__builtin_expect(n, 0)) return __builtin_strlen(s);
" ++
  "  return (unsigned long) (__builtin_constant_p(n) + __builtin_inf()); }\n"

def builtinCalls : TestCase := asWritten "builtin calls are kept as written" builtinSrc builtinDecls fun j =>
  let names := (ofKind j "builtinCall").map (field · "name")
  let want := #["__builtin_expect", "__builtin_strlen", "__builtin_constant_p", "__builtin_inf"]
  if names != want.map (some ∘ Json.str) then some s!"the builtin calls: {names.size}" else none

def nanSrc : String := "double f(void) { return __builtin_nan(\"\") + __builtin_nanf(\"\"); }\n"

def nanPayloads : TestCase := asWritten "the payload strings of __builtin_nan are kept" nanSrc nanDecls fun j =>
  let calls := ofKind j "builtinCall"
  let payloads := calls.map fun fs => match field fs "unevaluated" with
    | some (.arr #[p]) => (objects p).any fun o => field o "kind" == some (Json.str "stringLit")
    | _ => false
  if calls.size != 2 then some s!"the builtin calls: {calls.size}"
  else if payloads.any (!·) then some "a payload string is missing"
  else none

/-- `encodeChecked` refuses a builtin call's floating constant whose
format is not its type's, as it refuses a floating constant's. -/
def builtinFloatFormat : TestCase :=
  { name := "the typed JSON refuses a builtin call's constant of another format",
    run := pure <| match typeSource env nanSrc with
      | .error _ => some "does not type"
      | .ok t =>
        let p := t.program
        let dbl : Ast.QualType := .ofType (.float .double)
        let call (b : Ast.FloatBits) : TypedSource.Expr :=
          .mk (.builtinCall "__builtin_nan" #[] #[] (.floatConst b)) dbl .rvalue default {}
        let withBody (b : Ast.FloatBits) : TypedSource.Program :=
          { p with functions := p.functions.map fun fd => { fd with body := fd.body.map fun fb =>
              { fb with body := .block 1 #[.ret (some (call b))] } } }
        if (TypedSource.JsonCodec.encodeChecked (withBody (.binary64 0x7ff8000000000000))).toOption.isNone then
          some "a constant of the type's format is refused"
        else if (TypedSource.JsonCodec.encodeChecked (withBody (.binary32 0x7fc00000))).toOption.isSome then
          some "a binary32 constant of type double is encoded"
        else none }

/-- The decoder takes a `stmtExprValue` only as a statement expression's
value, the one place lowering expands it (its temporary's initialisation
and `after`), as the schema does. -/
def stmtExprValuePlace : TestCase :=
  { name := "the typed JSON decodes a stmtExprValue only as a statement expression's value",
    run := pure <| match typeSource env "int f(int n) { return n; }\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let p := t.program
        let int : Ast.QualType := .ofType (.int .int)
        let v : TypedSource.Expr :=
          .mk (.stmtExprValue (.mk (.intConst 1) int .rvalue default {}) default #[]) int .rvalue default {}
        let withValue (x : TypedSource.Expr) : TypedSource.Program :=
          { p with functions := p.functions.map fun fd => { fd with body := fd.body.map fun fb =>
              { fb with body := .block 1 #[.ret (some (.mk (.stmtExpr 2 #[] (some x)) int .rvalue default {}))] } } }
        let decodes (q : TypedSource.Program) : Bool :=
          (TypedSource.JsonCodec.decodeString (TypedSource.JsonCodec.encodeString q)).toOption.isSome
        if !decodes (withValue v) then some "the value is refused"
        else if decodes (withValue (.mk (.paren v 1) int .rvalue default {})) then
          some "a stmtExprValue in parentheses is decoded"
        else none }

/-- A temporary's id (`TempId.key`) is `%`, its kind's letter, its number
in its function and role (`N`, `sN`, `fN`, `sfN`), `@` and its
definition's place; no other name is one. -/
def tempIds : TestCase :=
  { name := "a temporary's id is its kind's letter, its number and its definition's place",
    run := pure <|
      if TypedSource.TempId.key .vlaBound "3" 2 != "%b3@2" then some "the key of %b3@2"
      else if TypedSource.TempId.name? "%b3@2" != some "__vla_bound.3" then some "%b3@2"
      else if TypedSource.TempId.name? "%es12@1" != some "__stmt_expr_value.s12" then some "%es12@1"
      else if TypedSource.TempId.name? "%bf0@0" != some "__vla_bound.f0" then some "%bf0@0"
      else if ["%buffer", "%b", "%bs", "%b3", "%b3@", "%b3@x", "%b3x@1", "b3@1", "%x3@1", "%b3@1@2"].any
          (TypedSource.TempId.kind? · |>.isSome) then
        some "a name that is not an id is one"
      else none }

/-- The generated names of `src`'s AST that a definition or declaration
`owner` owns: the names of its function's parameters and automatic
objects, and the symbols of the strings, lifted objects and compound
literals qualified by it (`Elab.freshOwned`), in order. -/
def ownedNames (src owner : String) : Except String (Array String) :=
  match typeSource env src with
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => match TypedSource.lower t.program with
    | .error _ => .error "does not lower"
    | .ok p =>
      let q := s!".{owner}."
      let owned (sym : String) : Bool := (sym.splitOn q).length > 1
      let fn := (p.functions.find? (·.name == owner)).bind (·.body)
      let locals := (fn.map fun b => b.params.map (·.var.name) ++ b.locals.map (·.name)).getD #[]
      .ok (locals ++ (p.strings.map (·.symbol)).filter owned ++ (p.globals.map (·.symbol)).filter owned)

/-- Issue #405: generated names are numbered within their owner and role,
so adding a variable length array, a string literal, a shadowing object,
a block-scope static and a compound literal to one function leaves the
generated names of the other functions and declarations as they were
(with one counter for the unit, every later name moved). -/
def namesPerOwner : TestCase :=
  { name := "a function's generated names do not depend on another function's",
    run := pure <|
      let g := "int g(int n) { char *s = \"b\"; int a[n]; int x = 1;\n" ++
        "  { int x = 2; static int y; int b[x]; int *q = (int[]){x};\n" ++
        "    return s[0] + (int)sizeof a + (int)sizeof b + y + *q + ({ int a[x]; (int)sizeof a; }); } }\n" ++
        "char *p = \"c\", *r = (char[]){\"d\"};\n"
      let f0 := "int f(int n) { char *s = \"a\"; return s[0] + n; }\n"
      let f1 := "int f(int n) { char *s = \"a\"; int a[n]; int c[n + 1]; char *t = \"e\";\n" ++
        "  { int n = 3; static int y; int *q = (int[]){n}; return s[0] + (int)sizeof a + (int)sizeof c + t[0] + y + *q; } }\n"
      match ownedNames (f0 ++ g) "g", ownedNames (f1 ++ g) "g", ownedNames (f0 ++ g) "f", ownedNames (f1 ++ g) "f",
          ownedNames (f0 ++ g) "p", ownedNames (f1 ++ g) "p", ownedNames (f0 ++ g) "r", ownedNames (f1 ++ g) "r" with
      | .ok g0, .ok g1, .ok h0, .ok h1, .ok p0, .ok p1, .ok r0, .ok r1 =>
        let want := #["n", "s", "__vla_bound.0", "a", "x", "x.0", "__vla_bound.1", "b", "q",
          "__compound_literal.0", "__vla_bound.2", "a.0", "__stmt_expr_value.0", ".str.g.0", "y.g.0"]
        if g0 != want then some s!"g's names: {g0}"
        else if g1 != g0 then some s!"g's names changed with f's: {g1}"
        else if h1.size ≤ h0.size + 6 then some s!"f's names did not grow: {h0} then {h1}"
        else if p0 != #[".str.p.0"] || p1 != p0 then some s!"p's names: {p0}, {p1}"
        else if r0 != #["__compound_literal.r.0"] || r1 != r0 then some s!"r's names: {r0}, {r1}"
        else none
      | _, _, _, _, _, _, _, _ => some "does not elaborate" }

/-- The symbols of `src`'s strings owned by exactly `owner` (`.str.owner.N`;
`Elab.State.owner`), in order. -/
def ownerStrings (src owner : String) : Except String (Array String) :=
  match typeSource env src with
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => match TypedSource.lower t.program with
    | .error _ => .error "does not lower"
    | .ok p =>
      let pre := s!".str.{owner}."
      .ok ((p.strings.map (·.symbol)).filter fun sym =>
        sym.startsWith pre && !((sym.drop pre.length).toString.contains '.'))

/-- Issue #405 (Codex review): each definition and each declaration of a
name is an owner of its own (`Elab.State.owner`), so adding a string to
a `gnu_inline` definition leaves the function's later definition's
strings as they were, and a string in a prototype leaves the definition's
(with the owner the name alone, both moved). -/
def namesPerOwnerOccurrence : TestCase :=
  { name := "each definition and declaration of a name owns its own generated names",
    run := pure <|
      let rest := "int f(void) { return \"b\"[0] + \"c\"[0]; }\n" ++
        "int g(char (*q)[sizeof \"xy\"]) { return sizeof \"zz\" + (*q)[0]; }\n"
      let src0 := "extern inline __attribute__((gnu_inline)) int f(void) { return \"a\"[0]; }\n" ++
        "int g(char (*q)[sizeof \"xy\"]);\n" ++ rest
      let src1 := "extern inline __attribute__((gnu_inline)) int f(void) { return \"x\"[0] + \"a\"[0]; }\n" ++
        "int g(char (*q)[sizeof \"xy\" + sizeof \"\" - 1]);\n" ++ rest
      match ownerStrings src0 "f.def1", ownerStrings src1 "f.def1", ownerStrings src0 "g", ownerStrings src1 "g",
          ownerStrings src0 "f", ownerStrings src1 "f" with
      | .ok d0, .ok d1, .ok g0, .ok g1, .ok f0, .ok f1 =>
        if d0 != #[".str.f.def1.0", ".str.f.def1.1"] || d1 != d0 then some s!"f's second definition's strings: {d0}, {d1}"
        else if g0 != #[".str.g.0", ".str.g.1"] || g1 != g0 then some s!"g's definition's strings: {g0}, {g1}"
        else if f0 != #[".str.f.0"] || f1 != #[".str.f.0", ".str.f.1"] then some s!"f's first definition's strings: {f0}, {f1}"
        else none
      | a, b, c, d, e, f =>
        some s!"does not elaborate: {[a, b, c, d, e, f].filterMap fun | .error m => some m | .ok _ => none}" }

/-- Lowering names the hidden bounds in the types of a static
initialiser too: the folded initialiser of a `static` object keeps the
type of a pointer to a variable length array (which the checker refuses,
but lowering gives the AST of the names, as typing did when it named
them). -/
def staticTemps : TestCase :=
  { name := "lowering names the hidden bounds in a static initialiser's types",
    run := pure <| match typeSource env "int f(int n) { int (*p)[n]; static _Bool q = 1 ? 0 : p; return q; }\n" with
      | .error _ => some "does not type"
      | .ok t => match TypedSource.lower t.program with
        | .error _ => some "does not lower"
        | .ok p =>
          let s := Ast.JsonCodec.encodeString p
          if (s.splitOn "%b").length > 1 then some "an id is left"
          else if (s.splitOn "__vla_bound.").length < 2 then some "no hidden bound"
          else none }

def atomicCompoundSrc : String :=
  "_Atomic int a; _Atomic long double d; int f(int n) { a += n; d *= 2; return a++; }\n"

def atomicCompounds : TestCase := asWritten "compound assignments of atomic objects are kept as written"
    atomicCompoundSrc atomicCompoundDecls fun j =>
  let ops := (ofKind j "atomicCompound").map (field · "op")
  -- The read-modify-writes typing resolved: native on the lock-free `int`,
  -- a compare-exchange loop, which lowering makes, on the `long double`.
  let kinds := (ofKind j "atomicCompound").map fun fs => (field fs "value").bind fun
    | .obj kvs => field kvs "kind"
    | _ => none
  if ops != #["+=", "*=", "x++"].map (some ∘ Json.str) then some s!"the operators: {ops.size}"
  else if kinds != #["native", "rmwLoop", "native"].map (some ∘ Json.str) then
    some s!"the read-modify-writes: {kinds.size}"
  else none

def atomicAccessSrc : String :=
  "_Atomic long double d;\nlong double g(long double x) { d = x; return d + __c11_atomic_exchange(&d, x, 2); }\n"

def atomicAccessDecls : String :=
  "object d external definition align 16 : _Atomic(long double)\n" ++
  "function __atomic_exchange external no definition : fn(unsigned long, *void, *void, *void, int) -> void\n" ++
  "function __atomic_load external no definition : fn(unsigned long, *void, *void, int) -> void\n" ++
  "function __atomic_store external no definition : fn(unsigned long, *void, *void, int) -> void\n" ++
  "function g external external definition : fn(long double) -> long double\n" ++
  "body g (v1 : long double)\n" ++
  "  (, (call @__atomic_store 16:unsigned long ((*void) (& @d)) ((*void) (& (* (, (= v2 v1) (& v2))))) 5:int) v2)\n" ++
  "  return (+.ld (, (call @__atomic_load 16:unsigned long ((*void) (& @d)) ((*void) (& v3)) 5:int) v3) (, (call @__atomic_exchange 16:unsigned long ((*void) (& @d)) ((*void) (& (* (, (= v4 v1) (& v4))))) ((*void) (& v5)) 2:int) v5))\n" ++
  "  locals v2 : long double align 16, v3 : long double align 16, v4 : long double align 16, v5 : long double align 16\n"

def atomicAccesses : TestCase := asWritten "the accesses to an atomic object that is not lock-free are resolved, and lowered"
    atomicAccessSrc atomicAccessDecls fun j =>
  let kinds := fun (fs : Array (String × Json)) => (field fs "value").bind fun
    | .obj kvs => field kvs "kind"
    | _ => none
  let ops := (ofKind j "atomicOp").map kinds
  let calls := (ofKind j "builtinCall").filterMap fun fs => (field fs "lowering").bind fun
    | .obj kvs => (field kvs "value").bind fun
      | .obj vs => field vs "kind"
      | _ => none
    | _ => none
  if ops != #["store", "load"].map (some ∘ Json.str) then some s!"the accesses: {ops.size}"
  else if calls != #[Json.str "exchange"] then some s!"the builtin's operation: {calls.size}"
  else none

def atomicBuiltinSrc : String :=
  "int a; long f(int n) { __atomic_store_n(&a, n, 5); return __sync_fetch_and_add(&a, 1); }\n"

def atomicBuiltins : TestCase := asWritten "atomic builtin calls are kept as written" atomicBuiltinSrc atomicBuiltinDecls fun j =>
  let names := (ofKind j "builtinCall").map (field · "name")
  if names != #["__atomic_store_n", "__sync_fetch_and_add"].map (some ∘ Json.str) then
    some s!"the builtin calls: {names.size}"
  else none

def sourceOnlySrc : String :=
  "struct T { int b; };\nint f(int x) { int y = 1; return _Generic(x, int: y,\n" ++
  "  default: ({ int y = 2; y; }) + y + (int) sizeof((struct { int a; char *s; }){ 2, \"un\" }).a)\n" ++
  "  + __builtin_constant_p(\"cp\") + (int) sizeof(struct T); }\nconst char *g(void) { return \"later\"; }\n"

/-- The names of the strings, or of the objects, of a table. -/
def namesOf (j : Option Json) (k : String) : Array String :=
  match j with
  | some (.arr xs) => xs.filterMap fun
    | .obj fs => match field fs k with | some (.str n) => some n | _ => none
    | _ => none
  | _ => #[]

/-- The expressions typing checks but does not evaluate (a generic
selection's other associations, the operand of `__builtin_constant_p`) are
typed in place, as the operand of `sizeof` is (#344): their composites and
automatic objects are the program's, as a tag or an enumerator they
declare is in scope after them, and the names in them resolve in place;
their string literals, which nothing the program keeps refers to, are kept
apart, in the source-only storage, and their generated names are typing's
own. Lowering drops them. -/
def sourceOnlyStorage : TestCase := asWritten
    "what typing makes for expressions not evaluated is the program's but for their strings, and names resolve in place"
    sourceOnlySrc sourceOnlyDecls fun j =>
  let top := match j with | .obj fs => fs | _ => #[]
  let so := match field top "sourceOnly" with | some (.obj fs) => fs | _ => #[]
  let progStrings := namesOf (field top "strings") "symbol"
  let soStrings := namesOf (field so "strings") "symbol"
  let nComp := match field top "composites" with | some (.arr xs) => xs.size | _ => 0
  let nSoComp := match field so "composites" with | some (.arr xs) => xs.size | _ => 0
  let nSoLocals := match field so "locals" with | some (.arr xs) => xs.size | _ => 0
  let lits := (ofKind j "stringLit").filterMap fun fs => match field fs "symbol" with
    | some (.str n) => some n | _ => none
  let members := (ofKind j "member").filterMap fun fs => match field fs "composite" with
    | some (.num n) => n.toNat? | _ => none
  -- The locals named in the default association: the statement
  -- expression's `y` (its own) and the function's `y`.
  let dflt : Option Json := match (ofKind j "generic")[0]? >>= (field · "associations") with
    | some (.arr as) => as.findSome? fun (x : Json) => match x with
      | .obj a => if field a "type" == some .null then field a "e" else none
      | _ => none
    | _ => none
  let named : Array String := (dflt.map fun d => (objects d).filterMap fun fs =>
    if field fs "kind" == some (Json.str "local") then (match field fs "name" with
      | some (.str n) => some n | _ => none) else none).getD #[]
  if soStrings.size != 2 then some s!"expected 2 source-only strings, got {soStrings.size}"
  else if progStrings.size != 1 then some s!"expected 1 program string, got {progStrings.size}"
  else if soStrings.any progStrings.contains then some "a source-only string has a program string's symbol"
  else if lits.any (fun n => !progStrings.contains n && !soStrings.contains n) then
    some "a string literal names no string"
  -- (`__va_list_tag`, `struct T` and the literal's.)
  else if nComp != 3 || nSoComp != 0 then some s!"expected 3 composites and no source-only one, got {nComp}, {nSoComp}"
  else if nSoLocals != 0 then some s!"expected no source-only local, got {nSoLocals}"
  else if members.any (· ≥ nComp) then some "a member names no composite"
  else match named with
    | #[inner, outer] =>
      if inner == "y" then some "the statement expression's y is the function's"
      else if outer != "y" then some s!"the function's y resolves to {outer}"
      else none
    | _ => some s!"expected two locals named in the default association, got {named}"

def nestedBuiltinsSrc : String :=
  "char *f(long a, char *s) { return __builtin_strchr(__builtin_strchr(s, 1), 2) + " ++
  "__builtin_expect(__builtin_expect(a, 1), 0); }\n"

def nestedBuiltinArgs : TestCase := asWritten "a builtin call's arguments are stored once, with typing's choice"
    nestedBuiltinsSrc nestedBuiltinsDecls fun j =>
  let locals := (objects j).filter fun fs => field fs "kind" == some (.str "local")
  let uses (n : String) := (locals.filter (field · "name" == some (.str n))).size
  let lowerings := (ofKind j "builtinCall").map fun fs => match field fs "lowering" with
    | some (.obj l) => field l "kind"
    | _ => none
  if (ofKind j "builtinCall").size != 4 then some "expected 4 builtin calls"
  else if lowerings != #["libCall", "libCall", "arg", "arg"].map (some ∘ Json.str) then
    some "the lowerings are not libCall, libCall, arg, arg"
  else if uses "s" != 1 || uses "a" != 1 then some s!"the parameters are named {uses "s"} and {uses "a"} times"
  else none

def splitRangeSrc : String :=
  "int g(int);\nint f(void) { int b[6] = { [0 ... 5] = g(1), [1] = 7, [3] = 8 }; return b[0] + b[5]; }\n"

def splitRangeOnce : TestCase := asWritten "a split GNU range's value is stored once"
    splitRangeSrc splitRangeDecls fun j =>
  if (kindObjs j "rangeValue").size != 1 then some "the range's value is not stored once"
  else if (ofKind j "call").size != 1 then some "the value's call is stored more than once"
  else none

def declsSrc : String :=
  "int f(int n) {\n  int a[sizeof (int){1}];\n  int x = ({ int y = 2; y; }) + (int){3};\n" ++
  "  { int (*p)[n] = 0; int b[n]; (void)p; (void)b; }\n  return a[0] + x; }\n"

/-- The automatic objects are declarations, which lowering lists in the
order typing made them (`x`, `y`, then the literal), one made in an
operand that lowering drops (`sizeof`'s, in a constant expression)
declared by a `declare` statement of its block, and a variable length
array object in no block's list. -/
def declarations : TestCase :=
  { name := "automatic objects are declarations, listed in the order typing made them",
    run := pure <| Id.run do
      let t ← match typeSource env declsSrc with
        | .error ds => return some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => pure t
      let some fb := t.program.functions.findSome? (·.body) | return some "no body"
      let ds := (TypedSource.collectBody fb.body).lists.2
      -- (A temporary's declaration has its id, which lowering names.)
      let names := ds.map fun d => (TypedSource.TempId.name? d.name).getD d.name
      let orphan (s : TypedSource.Stmt) : Option String := match s with
        | .declare d => if d.var.source.isEmpty then some d.name else none
        | _ => none
      let orphans : Array String := match fb.body with
        | .block _ ss => ss.filterMap orphan
        | _ => #[]
      let p ← match TypedSource.lower t.program with
        | .error err => return some s!"lowering failed: {err.msg}"
        | .ok p => pure p
      let some ab := p.functions.findSome? (·.body) | return some "no lowered body"
      let top := match ab.body with
        | .block ls _ => ls
        | _ => #[]
      let lit := names.filter (·.startsWith "__compound_literal")
      if names != ab.locals.map (·.name) then return some s!"locals {ab.locals.map (·.name)}, declarations {names}"
      if lit.size != 2 then return some s!"compound literals {lit}"
      if orphans != #[lit[0]!] then return some s!"declared at the end of the body: {orphans}"
      if names.toList.take 5 != [lit[0]!, "a", "x", "y", lit[1]!] then return some s!"order {names}"
      if top != #[lit[0]!, "a", "x", lit[1]!] then return some s!"the body's block lists {top}"
      if (ds.filter (!·.inBlock)).map (·.name) != #["b"] then return some "b is in a block's list"
      return none }

/-- The automatic objects of `src`'s first function body, its top block's
list, and the declarations at the end of the body (`declare`). -/
def lowered (src : String) : Except String (Array String × Array String × Array TypedSource.LocalDecl) := do
  let t ← match typeSource env src with
    | .error ds => throw s!"diagnostics: {ds.toList.map (·.render)}"
    | .ok t => pure t
  let some fb := t.program.functions.findSome? (·.body) | throw "no body"
  let p ← match TypedSource.lower t.program with
    | .error err => throw s!"lowering failed: {err.msg}"
    | .ok p => pure p
  let some ab := p.functions.findSome? (·.body) | throw "no lowered body"
  let top := match ab.body with
    | .block ls _ => ls
    | _ => #[]
  let declares : Array TypedSource.LocalDecl := match fb.body with
    | .block _ ss => ss.filterMap fun s => match s with
      | .declare d => some d
      | _ => none
    | _ => #[]
  return (ab.locals.map (·.name), top, declares)

/-- A value that a split GNU range copies holds its compound literal at
each copy, the literal one object (Codex review of milestone 18 part 2b:
`internal.locals`); and an overridden one is declared. -/
def sharedDeclarations : TestCase :=
  { name := "an object a split range copies is one object, an overridden one is declared",
    run := pure <| Id.run do
      match lowered "int f(void) { int *a[5] = { [0 ... 4] = &(int){1}, [2] = 0 }; return *a[0]; }\n" with
      | .error e => return some e
      | .ok (locals, top, ds) =>
        if locals.size != 2 || top != locals then return some s!"locals {locals}, top block {top}"
        if !ds.all (·.var.source == "a") then return some s!"declared {ds.map (·.name)}"
      match lowered "int f(void) { int *a[2] = { [0] = &(int){1}, [0] = 0 }; return *a[1]; }\n" with
      | .error e => return some e
      | .ok (locals, top, ds) =>
        if locals.size != 2 || top != locals then return some s!"locals {locals}, top block {top}"
        if ds.size != 2 then return some s!"declared {ds.map (·.name)}"
      return none }

/-- The objects of a scope in code typing drops are in the function's list
only, declared at the end of the body (`LocalDecl.inBlock`). -/
def droppedScopes : TestCase :=
  { name := "the objects of a dropped statement expression are in the function's list only",
    run := pure <| Id.run do
      match lowered "int f(void) { int a[sizeof ({ int x = 1; x; })]; return sizeof a; }\n" with
      | .error e => return some e
      | .ok (locals, top, ds) =>
        if locals != #["x", "a"] || top != #["a"] then return some s!"locals {locals}, top block {top}"
        if ds.map (fun d => (d.name, d.inBlock)) != #[("a", true), ("x", false)] then
          return some s!"declared {ds.map (·.name)}"
      return none }

/-- Programs whose typing drops code that makes automatic objects, or
holds an object more than once: each drop site of typing. -/
def dropSites : List String :=
  [ "int f(void) { int a[sizeof (int){1}]; return sizeof a; }",
    "int f(void) { int a[sizeof ({ int x = 1; x; })]; return sizeof a; }",
    "int f(void) { return sizeof ({ int x; x; }); }",
    "int f(void) { return __alignof__ ((int){1}); }",
    "int f(void) { __typeof__ ((int){1}) x = 0; return x; }",
    "int f(int n) { __typeof__ (({ int y = n; (int (*)[y]) 0; })) p = 0; return p == 0; }",
    "int f(void) { return _Generic ((int){1}, int: 2, default: 3); }",
    "int f(void) { return _Generic (0, int: 2, default: (int){3}); }",
    "int f(void) { return __builtin_types_compatible_p (__typeof__ ((int){1}), int); }",
    "long f(long a) { return __builtin_expect (a, (long){1}); }",
    -- An evaluated hint, and a dropped one in a sequenced call (#400).
    "long k; long f(long a) { return __builtin_expect (a, (k++, (long){1})); }",
    "long f(long a) { return __builtin_expect (a++, (long){1}) + __builtin_expect ((long){a}, a++); }",
    "int f(void) { return __builtin_constant_p ((int){1}); }",
    "int f(void) { int *a[2] = { [0] = &(int){1}, [0] = 0 }; return a[1] == 0; }",
    "int f(void) { int *a[5] = { [0 ... 4] = &(int){1}, [2] = 0 }; return *a[0]; }",
    "int g(int); int f(void) { int b[6] = { [0 ... 5] = g((int){1}), [1] = 7, [3] = 8 }; return b[0]; }",
    "int f(void) { _Atomic int x = 0; x += (int){1}; return x; }",
    "int f(int n) { int b[n]; int (*p)[n] = &b; return ({ int k = 1; (int (*)[n]) p; }) == p; }",
    "int f(void) { enum { A = sizeof ({ int z; z; }) }; return A; }",
    -- A GNU range whose value holds one (Codex review of 30fab01b, 2); of
    -- structures, as GCC 14 refuses a non-constant list for an array there
    -- (#349).
    "int x; struct R { int m[3]; }; int f(void) { struct R a[2] = { [0 ... 1] = { { [2] = 0, [0 ... 1] = x, [2] = 1 } } }; return a[1].m[1]; }",
    -- Bounds that are not evaluated, kept as written (`unevaluatedBounds`,
    -- #509): a compound literal, a statement expression's object and a
    -- hidden bound in them.
    "int f(int n) { return sizeof (int (*)[(int){n}]); }",
    "int f(int n) { return _Alignof (int (*)[(int){n}]); }",
    "int f(int n) { return __alignof__ (int (*)[(int){n}]); }",
    "int f(int n) { return sizeof (int (*)[({ int x = n; x; })]); }",
    "int f(int n) { return sizeof (int (*)[sizeof (int[n])]); }",
    "int f(int n) { for (int i = sizeof (int (*)[(int){n}]); i; ) return i; return 0; }",
    "int f(int n) { return ({ sizeof (int (*)[(int){n}]); }); }",
    "int f(int n) { static int (*p)[1] = (int (*)[(int){n}])0; return p == 0; }",
    -- `_Alignas` of a type name, and a prototype that is not a
    -- definition's (#509).
    "int f(int n) { _Alignas (int (*)[(int){n}]) int x = 1; return x; }",
    "int f(int n) { int (*fp)(int (*)[(int){n}]) = 0; return fp == 0; }",
    "int f(int n) { void h(int a[(int){n}]); return 1; }",
    "int f(int n) { return sizeof (int (*(*)(int (*)[(int){n}]))[(int){n}]); }",
    -- A compound literal of variably modified type in such a bound, and
    -- the objects a scope that is dropped in turn declares (#509).
    "int f(int n) { return sizeof (int (*)[!!(int (*)[n]){0} + 1]); }",
    "int f(int n) { return sizeof (({ sizeof ((int){n}); })); }",
    "int f(int n) { return sizeof (int (*)[({ sizeof (int (*)[(int){n}]); })]); }",
    "int f(int n) { return _Generic (({ sizeof ((int){n}); }), default: 1); }",
    "int f(int n) { return sizeof (({ int y = sizeof ((int){n}); ({ int z = sizeof ((int){y}); z; }); })); }",
    -- Dropped objects of variably modified type, in the function's list
    -- only (#509, #510).
    "int f(int n) { switch (n) { case 1: return sizeof (int (*)[!!(int (*)[n]){0} + 1]); } return 0; }",
    "int f(int n) { switch (n) { case 1: return sizeof ((int (*)[n]){0}); } return 0; }",
    "int f(int n) { { return _Generic ((int (*)[n]){0}, default: 1); } }" ]

/-- Typing declares every automatic object it makes, at each drop site
(`Options.checkLocals`, `TypedSource.checkDecls`), and the check finds an
object whose declaration is missing. -/
def localsChecked : TestCase :=
  { name := "typed bodies declare every automatic object typing made (locals check)",
    run := pure <| Id.run do
      let opts := { env.toOptions with checkLocals := true }
      for src in dropSites do
        match typePreprocessed opts "<input>" (src ++ "\n") none with
        | .error ds => return some s!"{src}: {ds.toList.map (·.render)}"
        | .ok t =>
          if t.diagnostics.any (·.id == "internal.locals") then
            return some s!"{src}: {t.diagnostics.toList.map (·.render)}"
      -- Without the declaration of `x`, the check fails.
      let src := "int f(void) { int x = 1; int y = x; return y; }\n"
      let t ← match typeSource env src with
        | .error ds => return some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => pure t
      let some fb := t.program.functions.findSome? (·.body) | return some "no body"
      let p ← match TypedSource.lower t.program with
        | .error err => return some s!"lowering failed: {err.msg}"
        | .ok p => pure p
      let some ab := p.functions.findSome? (·.body) | return some "no lowered body"
      let ls := ab.locals
      let owners := ls.map fun _ => match fb.body with
        | .block s _ => s
        | _ => 0
      if let some why := TypedSource.checkDecls ls owners fb.body then
        return some s!"the typed body fails the check: {why}"
      let strip : TypedSource.Stmt → TypedSource.Stmt
        | .block s ss => .block s (ss.filter fun st => match st with
          | .declare d => d.name != "x"
          | _ => true)
        | st => st
      if (TypedSource.checkDecls ls owners (strip fb.body)).isNone then
        return some "the check misses an undeclared object"
      -- With `x` left out of its block's list, whose block the body has,
      -- the check fails too.
      let unlist : TypedSource.Stmt → TypedSource.Stmt
        | .block s ss => .block s (ss.map fun st => match st with
          | .declare d => if d.name == "x" then .declare { d with inBlock := false } else st
          | st => st)
        | st => st
      if (TypedSource.checkDecls ls owners (unlist fb.body)).isNone then
        return some "the check misses an object left out of a surviving scope's list"
      return none }

/-- The typed source tree of `src`, with `change` made to it, encoded and
decoded (crafted typed JSON): the decoded tree, or why it is refused. -/
def crafted (src : String) (change : TypedSource.Program → TypedSource.Program) :
    Except String (TypedSource.Program × Except String TypedSource.Program) := do
  let t ← match typeSource env src with
    | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
    | .ok t => pure t
  let p := change t.program
  return (p, match TypedSource.JsonCodec.decodeString (TypedSource.JsonCodec.encodeString p) with
    | .ok q => .ok q
    | .error e => .error e.msg)

/-- `f` on the initialiser of the first object of the tree that has one. -/
def changeFirstInit (f : TypedSource.Init → TypedSource.Init) (p : TypedSource.Program) :
    TypedSource.Program :=
  match p.globalInits.findIdx? (·.isSome) with
  | some i => { p with globalInits := p.globalInits.modify i (·.map fun oi => { oi with init := f oi.init }) }
  | none => p

/-- `f` on the first item of a list. -/
def changeFirstItem (f : TypedSource.InitItem → TypedSource.InitItem) : TypedSource.Init → TypedSource.Init
  | .list items l s => .list (items.modify 0 f) l s
  | i => i

/-- An item's path outside the array (`int a[2]` with an element 2), or
naming a range past its end, decodes (the decoder has no types), and
lowering refuses it, not writing past the object. -/
def staticRangeBounds : TestCase :=
  { name := "lowering refuses a static initialiser's item outside its array",
    run := pure <| Id.run do
      let widen := changeFirstItem fun (.mk ds _ x o sp dl) => .mk ds #[(0, 2)] x o sp dl
      let outside := changeFirstItem fun (.mk ds _ x o sp dl) => .mk ds #[(5, 5)] x o sp dl
      let intoScalar := changeFirstItem fun (.mk ds _ x o sp dl) => .mk ds #[(0, 0), (0, 0)] x o sp dl
      for (what, f) in [("a range past the end", widen), ("an element past the end", outside),
          ("a path into a scalar", intoScalar)] do
        match crafted "int a[2] = { 1, 2 };\n" (changeFirstInit f) with
        | .error e => return some e
        | .ok (_, .error e) => return some s!"{what}: the decoder refuses it ({e})"
        | .ok (_, .ok q) =>
          match TypedSource.lower q with
          | .ok _ => return some s!"{what}: lowered"
          | .error e =>
            unless e.msg.startsWith "the initialiser of 'a'" do return some s!"{what}: {e.msg}"
      -- The tree typing made lowers.
      match crafted "int a[2] = { 1, 2 };\n" id with
      | .ok (_, .ok q) => if (TypedSource.lower q).toOption.isNone then return some "the typed tree fails to lower"
      | _ => return some "the typed tree does not round-trip"
      return none }

/-- Static initialisers that lowering lowers in one pass, and some it
resolves (`StaticObjInit.lower`): overrides in whole and in part, ranges,
string literals designated into, unions, bit-fields, flexible array
members, elided braces, scalars and strings in braces, empty braces. -/
def onePassSrcs : List String := [
  "int a[4] = { 1, [3] = 4, [1] = 2 };\nint b[3] = { [0 ... 2] = 5, [1] = 6 };\nint c[2] = { 1, 2, [0] = 3 };\n",
  "struct S { int a; char b[6]; double c; };\nstruct S r[4] = { [1] = { .c = 1.5, .b = \"xy\" }, [0].a = 3, [3] = { 1, \"abcdef\", 2 } };\n",
  "struct S { int a; char b[6]; double c; };\nstruct S s = { .b = \"hello\", .b[1] = 'E' };\nstruct S t = { .b = \"hi\", .b = \"yo\" };\n",
  "union U { int i; char c[8]; double d; };\nunion U u = { .i = 1, .d = 2.0 };\nunion U v = { .c = { 1, 2 }, .c[3] = 4 };\nunion U w = { .c = \"hey\" };\n",
  "struct B { unsigned a : 3, b : 5; int c : 7; unsigned : 0; unsigned d : 12; _Bool e : 1; };\nstruct B x = { 5, 17, -9, 1000, 1 };\nstruct B y = { .d = 4095, .c = -1, .a = 2 };\nstruct B z = { .a = 1, .a = 2 };\n",
  "struct F { int n; int a[]; };\nstruct F f = { 2, { 3, 4 } };\nstruct F g = { .a[4] = 5, .a = { 7 } };\nstruct F h = { .a = { 7, [1 ... 2] = 3, [1] = 4 }, .a[4] = 5, .a = { 8, [1 ... 2] = 3, [1] = 4 } };\nstruct F e = { 1, {} };\n",
  "int i = { 3 };\nchar s[4] = { \"abc\" };\nint m[2][3] = { 1, 2, 3, 4 };\nstruct P { int x, y; } p[2] = { 1, 2, 3 };\nstruct Q { struct P p; int z; } q = { {}, 1 };\nstruct Q q2 = { .p = {}, .p.y = 2 };\n",
  "int g;\nint *pa[3] = { &g, [2] = &g + 1 };\nlong l = (long)&g;\n_Bool t = &g;\nchar *str = \"x\";\n",
  "struct V { int a[2]; int b; };\nstruct V v[2] = { [0 ... 1] = { { 1, 2 }, 3 }, [1].a[1] = 9 };\n__int128 big[2] = { 1, [1] = -1 };\n_Complex double z = 1.0;\nlong double ld[2] = { 1.0L };\n" ]

/-- A static initialiser lowered in one pass (`Init.lowerDirect`) is the
one resolving it gives, on `onePassSrcs` and the static data fixtures; and
some are lowered in one pass. -/
def staticOnePass : TestCase :=
  { name := "a static initialiser lowered in one pass is the one resolved",
    run := do
      let mut srcs := (onePassSrcs.map fun s => ("<onePassSrcs>", s)).toArray
      for e in (← System.FilePath.readDir "tests/staticdata") do
        if e.path.extension == some "c" then srcs := srcs.push (e.path.toString, ← IO.FS.readFile e.path)
      let mut direct := 0
      let mut lowered := 0
      for (file, src) in srcs do
        let .ok t := typeSource env src | continue
        let p := t.program
        let S : TypedSource.StaticCtx := { target := p.target, composites := p.composites, enums := p.enums }
        for (g, oi?) in p.globals.zip p.globalInits do
          let some oi := oi? | continue
          lowered := lowered + 1
          let flex := (TypedSource.flexibleMember? p.composites g.type).map (·.2.1)
          let S' := if oi.flexCount == 0 then S else
            { S with composites := TypedSource.withFlexCount p.composites g.type oi.flexCount }
          if (oi.init.lowerDirect S' g.type flex).isSome then direct := direct + 1
          match oi.lower S g.type, oi.lower S g.type (direct := false) with
          | .ok a, .ok b => if a != b then return some s!"{file}: '{g.name}' lowers otherwise in one pass"
          | .error a, .error b => if a != b then return some s!"{file}: '{g.name}': {a}, resolved {b}"
          | _, _ => return some s!"{file}: '{g.name}' lowers in one way only"
      if lowered < 100 || direct * 2 < lowered then
        return some s!"{direct} of {lowered} initialisers lowered in one pass"
      return none }

/-- The first item of each list marked overridden (`ItemUse.overridden`). -/
def markFirstOverridden : TypedSource.Init → TypedSource.Init
  | .list items l s => .list (items.modify 0 fun (.mk ds p x _ isp dl) => .mk ds p x .overridden isp dl) l s
  | i => i

/-- `f` on the initialiser of each `initObject` among the statements of a
block, one level deep. -/
def changeInitObjects (f : TypedSource.Init → TypedSource.Init) : TypedSource.Stmt → TypedSource.Stmt
  | .block sc ss => .block sc (ss.map fun
      | .initObject n ty i => .initObject n ty (f i)
      | s => s)
  | s => s

/-- Lowering leaves out an item marked overridden, automatic and static
(so that one later items override costs nothing to lower, Codex review of
30fab01b, 3): the items are marked so here, where they are not. -/
def overriddenNotLowered : TestCase :=
  { name := "lowering leaves out an item marked overridden",
    run := pure <| Id.run do
      let .ok t := typeSource env "int f(void) { int a[2] = { 7, 8 }; return a[1]; }\nint g[2] = { 7, 8 };\n"
        | return some "does not type"
      let p := t.program
      let p := { p with
        functions := p.functions.map fun fd =>
          { fd with body := fd.body.map fun b => { b with body := changeInitObjects markFirstOverridden b.body } },
        globalInits := p.globalInits.map (·.map fun oi => { oi with init := markFirstOverridden oi.init }) }
      let .ok q := TypedSource.lower p | return some "does not lower"
      let sevens (e : Ast.Expr) : Bool := Ast.foldE (fun b x => b || x.node matches .intConst 7) (fun b _ => b) false e
      let some fb := (q.functions.find? (·.name == "f")).bind (·.body) | return some "no body of f"
      let stores : Array Ast.InitStep := match fb.body with
        | .block _ ss => ss.foldl (fun acc s => match s with | .init _ steps => acc ++ steps | _ => acc) #[]
        | _ => #[]
      if stores.isEmpty then return some "no init statement"
      if stores.any fun | .store _ v => sevens v | _ => false then return some "the automatic item is lowered"
      match q.globals.find? (·.name == "g") with
      | some { init := some gi, .. } =>
        match gi.typed with
        | .array #[.zero, .scalar _] => return none
        | _ => return some "the static item is lowered"
      | _ => return some "no initialiser of g" }

/-- An object of the tree with an `init` (as the AST has) is refused by the
decoder, and by lowering, which would otherwise replace it. -/
def treeGlobalInitNull : TestCase :=
  { name := "an object of the typed tree with an init is refused",
    run := pure <| Id.run do
      let src := "int g = 7;\n"
      let t ← match typeSource env src with
        | .error ds => return some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => pure t
      let some gi := (TypedSource.lower t.program).toOption.bind (·.globals[0]?.bind (·.init))
        | return some "g has no lowered initialiser"
      let move (p : TypedSource.Program) : TypedSource.Program :=
        { p with globals := p.globals.modify 0 ({ · with init := some gi }), globalInits := #[] }
      match crafted src move with
      | .error e => return some e
      | .ok (_, .ok _) => return some "the decoder accepts an object with an init"
      | .ok (p, .error e) =>
        unless (e.splitOn "init is null").length > 1 do return some s!"refused for another reason: {e}"
        if (TypedSource.lower p).toOption.isSome then return some "lowering drops the object's init"
      return none }

/-- The kinds of the typed tree that typing does not make (#533,
tests/json/typed_kinds.py, `NOT_MADE`): `Init.steps` with its steps
(`store`, `zero`, `string`) and `vlaAlloc`, which only a compound
literal or block read back from the AST has (`Expr.ofAst`, `Stmt.ofAst`),
round-trip through the typed JSON. -/
def unmadeKindsRoundTrip : TestCase :=
  { name := "the typed kinds typing does not make round-trip",
    run := pure <| Id.run do
      let int : Ast.QualType := .ofType (.int .int)
      let v : TypedSource.Expr := .mk (.intConst 1) int .rvalue default {}
      let steps : TypedSource.Init :=
        .steps #[.store #[.member 0 0, .element 0] v, .zero #[.element 1], .string #[] #[97, 0] 2]
      let alloc (b : TypedSource.FunctionBody) : TypedSource.FunctionBody :=
        match b.body with
        | .block sc ss => { b with body := .block sc (#[.vlaAlloc "v" v 4] ++ ss) }
        | s => { b with body := .block 0 #[.vlaAlloc "v" v 4, s] }
      let change (p : TypedSource.Program) : TypedSource.Program :=
        let p := changeFirstInit (fun _ => steps) p
        { p with functions := p.functions.modify 0 fun f => { f with body := f.body.map alloc } }
      match crafted "int a[2] = { 1, 2 };\nint f(void) { return a[0]; }\n" change with
      | .error e => return some e
      | .ok (_, .error e) => return some s!"the decoder refuses it: {e}"
      | .ok (p, .ok q) =>
        let s := TypedSource.JsonCodec.encodeString p
        if TypedSource.JsonCodec.encodeString q != s then return some "decoding gives another tree"
        for k in ["\"kind\":\"steps\"", "\"kind\":\"store\"", "\"kind\":\"zero\"", "\"kind\":\"string\"",
            "\"kind\":\"vlaAlloc\"", "\"kind\":\"member\"", "\"kind\":\"element\""] do
          unless (s.splitOn k).length > 1 do return some s!"no {k} in the encoding"
        return none }

/-- A call of an embedder's builtin, which the command line cannot declare
(tests/json/typed_kinds.py), round-trips in the typed JSON (#533). -/
def embedderRoundTrip : TestCase :=
  let int : Ast.BuiltinParam := .typed (.int .int)
  let b : Ast.BuiltinDecl := { name := "__my_add", params := #[int, int], result := .typed (.int .int) }
  { name := "a call of an embedder's builtin round-trips in the typed JSON",
    run := pure <|
      match typeSource { env with builtins := #[b] } "int f(int x) { return __my_add(x, 1); }\n" with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t => match TypedSource.JsonCodec.roundTrip t.program with
        | .error e => some e
        | .ok s => if (s.splitOn "\"b\":{\"kind\":\"embedder\"}").length == 2 then none else some s }

/-- An `initObject` with the `temps` it had before decision 56 is refused
by the decoder, not decoded without them. -/
def initObjectTempsRefused : TestCase :=
  { name := "the typed decoder refuses an initObject's temps",
    run := pure <| match typeSource env "int f(void) { int a[2] = { 1, a[0] }; return a[1]; }\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let j := TypedSource.JsonCodec.encodeString t.program
        match j.splitOn "\"kind\":\"initObject\"" with
        | [pre, post] =>
          let with_ := pre ++ "\"kind\":\"initObject\",\"temps\":[]" ++ post
          if (TypedSource.JsonCodec.decodeString j).toOption.isNone then some "the encoding does not decode"
          else match TypedSource.JsonCodec.decodeString with_ with
            | .ok _ => some "an initObject with temps decodes"
            | .error e => if (e.msg.splitOn "no temps").length > 1 then none else some s!"refused for another reason: {e}"
        | ps => some s!"{ps.length - 1} initObject statements" }

/-- A scalar whose value is an address constant with no pointer constant is
refused by the decoder, and by lowering, which would otherwise store zeros. -/
def staticPointerRequired : TestCase :=
  { name := "a static address constant without its pointer constant is refused",
    run := pure <| Id.run do
      let drop : TypedSource.Init → TypedSource.Init
        | .scalar e v _ k => .scalar e v none k
        | si => si
      match crafted "int x;\nint *p = &x;\n" (changeFirstInit drop) with
      | .error e => return some e
      | .ok (_, .ok _) => return some "the decoder accepts it"
      | .ok (p, .error e) =>
        unless (e.splitOn "no \"pointer\"").length > 1 do return some s!"refused for another reason: {e}"
        match TypedSource.lower p with
        | .ok _ => return some "lowered"
        | .error e =>
          unless (e.msg.splitOn "no pointer constant").length > 1 do return some s!"lowering: {e.msg}"
      return none }

/-- The items of the initialiser lists of `j`, in order. -/
def listItems (j : Json) : Array (Array (String × Json)) :=
  (kindObjs j "list").flatMap fun fs => match field fs "items" with
    | some (.arr xs) => xs.filterMap fun | .obj o => some o | _ => none
    | _ => #[]

/-- The kinds of an item's designators. -/
def designatorKinds (item : Array (String × Json)) : Array Json :=
  match field item "designators" with
  | some (.arr ds) => ds.filterMap fun | .obj d => field d "kind" | _ => none
  | _ => #[]

/-- The number of steps of an item's path. -/
def pathLength (item : Array (String × Json)) : Option Nat :=
  match field item "path" with
  | some (.arr p) => some p.size
  | _ => none

def isOverridden (item : Array (String × Json)) : Bool := field item "overridden" == some (.bool true)

def writtenSrc : String :=
    "struct P { int x, y; };\n" ++
  "struct Q { struct P p[2]; int z; };\n" ++
  "int g(int);\n" ++
  "int f(int k) {\n" ++
  "  struct Q q = { .p[1].y = g(1), 2, .z = k++, .p[1].y = 4, { 5 } };\n" ++
  "  struct Q r = { 1, 2, 3 };\n" ++
  "  int *c = (int[]){ [2] = g(2), [0] = k, [2] = 3 };\n" ++
  "  return q.z + r.z + c[0];\n" ++
  "}\n"

/-- As the elaborator before the initialisers were kept as written
(`main-226c683 --emit=decls`): the overridden calls of `g` are not
evaluated. -/
def writtenDecls : String :=
    "function f external external definition : fn(int) -> int\n" ++
  "function g external no definition : fn(int) -> int\n" ++
  "composite C1 struct size 20 align 4\n" ++
  "  member p offset 0 align 4 : [2]C2\n" ++
  "  member z offset 16 align 4 : int\n" ++
  "composite C2 struct size 8 align 4\n" ++
  "  member x offset 0 align 4 : int\n" ++
  "  member y offset 4 align 4 : int\n" ++
  "body f (v1 : int)\n" ++
  "  (zero (* (ptr+ (. v2 C1#0) 0:int)))\n" ++
  "  (= (. (* (ptr+ (. v2 C1#0) 1:int)) C2#0) 0:int)\n" ++
  "  (= (. (* (ptr+ (. v2 C1#0) 1:int)) C2#1) 4:int)\n" ++
  "  (= (. v2 C1#1) 5:int)\n" ++
  "  (= (. (* (ptr+ (. v3 C1#0) 0:int)) C2#0) 1:int)\n" ++
  "  (= (. (* (ptr+ (. v3 C1#0) 0:int)) C2#1) 2:int)\n" ++
  "  (= (. (* (ptr+ (. v3 C1#0) 1:int)) C2#0) 3:int)\n" ++
  "  (= (. (* (ptr+ (. v3 C1#0) 1:int)) C2#1) 0:int)\n" ++
  "  (= (. v3 C1#1) 0:int)\n" ++
  "  (= v4 (* (, (, (, (= (* (ptr+ v5 0:int)) v1) (= (* (ptr+ v5 1:int)) 0:int)) (= (* (ptr+ v5 2:int)) 3:int)) (& v5))))\n" ++
  "  return (+.s32 (+.s32 (. v2 C1#1) (. v3 C1#1)) (* (ptr+ v4 0:int)))\n" ++
  "  locals v2 : C1 align 4, v3 : C1 align 4, v4 : *int align 8, v5 : [3]int align 4\n"

/-- An automatic initialiser and a compound literal keep their designators,
their braces (elided, around a scalar) and the items later ones override,
which lowering resolves and does not evaluate. -/
def writtenInits : TestCase := asWritten "automatic initialisers keep designators, braces and overridden items"
    writtenSrc writtenDecls fun j =>
  let items := listItems j
  let over := items.filter isOverridden
  let s := Json.str
  -- `q`: `g(1)`, `2` and `k++`; the literal: `g(2)`.
  if over.size != 4 then some s!"{over.size} overridden items, not 4"
  else if !(over.any fun o => designatorKinds o == #[s "member", s "index", s "member"]) then
    some "no overridden item designated .p[1].y"
  else if !(over.any fun o => designatorKinds o == #[s "index"] && pathLength o == some 1) then
    some "the literal's overridden [2] is not kept"
  -- `r`'s 1: no designator, two pairs of braces elided.
  else if !(items.any fun o => designatorKinds o == #[] && pathLength o == some 3) then
    some "no item with elided braces"
  -- `{ 5 }`: a list for a scalar, whose item is the scalar itself.
  else if !(items.any fun o => pathLength o == some 0 && !isOverridden o) then some "no braced scalar"
  else if (ofKind j "call").size != 2 then some "the overridden calls are not kept"
  else if !(over.any fun o => match field o "init" with
      | some (.obj i) => (objects (.obj i)).any (field · "kind" == some (.str "incDec"))
      | _ => false) then some "the overridden k++ is not kept"
  else none

def writtenStaticSrc : String :=
    "struct S { char c[4]; int n; };\n" ++
  "union U { int i; float f; };\n" ++
  "struct P { int x, y; };\n" ++
  "struct S gs = { .c = \"abc\", .c[1] = 'x', 5 };\n" ++
  "union U gu = { .i = 1, .f = 2 };\n" ++
  "struct P gp[2] = { [0 ... 1] = { 1, 2 }, [1].y = 9, [0] = {} };\n" ++
  "int f(int k) {\n" ++
  "  struct S s = { .c = \"abc\", .c[1] = (char)k, 5 };\n" ++
  "  union U u = { .i = k, .f = 2 };\n" ++
  "  struct P p[2] = { [0 ... 1] = { k, 2 }, [1].y = 9, [0] = {} };\n" ++
  "  return s.c[1] + u.i + p[1].x;\n" ++
  "}\n"

/-- (`main-226c683 --emit=decls`.) -/
def writtenStaticDecls : String :=
    "object gp external definition align 16 : [2]C1\n" ++
  "  zeros 8\n" ++
  "  int 4 1\n" ++
  "  int 4 9\n" ++
  "object gs external definition align 4 : C2\n" ++
  "  int 1 97\n" ++
  "  int 1 120\n" ++
  "  int 1 5\n" ++
  "  zeros 5\n" ++
  "object gu external definition align 4 : C3\n" ++
  "  float32 1073741824\n" ++
  "  unions [:1]\n" ++
  "function f external external definition : fn(int) -> int\n" ++
  "composite C1 struct size 8 align 4\n" ++
  "  member x offset 0 align 4 : int\n" ++
  "  member y offset 4 align 4 : int\n" ++
  "composite C2 struct size 8 align 4\n" ++
  "  member c offset 0 align 1 : [4]char\n" ++
  "  member n offset 4 align 4 : int\n" ++
  "composite C3 union size 4 align 4\n" ++
  "  member i offset 0 align 4 : int\n" ++
  "  member f offset 0 align 4 : float\n" ++
  "body f (v1 : int)\n" ++
  "  (= (* (ptr+ (. v2 C2#0) 0:int)) 97:char)\n" ++
  "  (= (* (ptr+ (. v2 C2#0) 3:int)) 0:char)\n" ++
  "  (= (. v2 C2#1) 0:int)\n" ++
  "  (= (* (ptr+ (. v2 C2#0) 1:int)) ((char) v1))\n" ++
  "  (= (* (ptr+ (. v2 C2#0) 2:int)) 5:char)\n" ++
  "  (= (. v3 C3#1) ((float) 2:int))\n" ++
  "  (= (. (* (ptr+ v4 1:int)) C1#0) (= v5 v1))\n" ++
  "  (= (. (* (ptr+ v4 1:int)) C1#1) 9:int)\n" ++
  "  (zero (* (ptr+ v4 0:int)))\n" ++
  "  return (+.s32 (+.s32 ((int) (* (ptr+ (. v2 C2#0) 1:int))) (. v3 C3#0)) (. (* (ptr+ v4 1:int)) C1#0))\n" ++
  "  locals v2 : C2 align 4, v3 : C3 align 4, v4 : [2]C1 align 4, v5 : int align 4\n"

/-- Static and automatic initialisers alike keep a string literal that a
designator splits, a union member that another replaces, and a range that
later items override in part; a static one's live scalars are folded
(`scalar`), its overridden ones not (`expr`). -/
def writtenStatic : TestCase := asWritten "static initialisers keep designators and overridden items"
    writtenStaticSrc writtenStaticDecls fun j =>
  let statics := match j with
    | .obj fs => match field fs "globalInits" with
      | some g => listItems g
      | none => #[]
    | _ => #[]
  let initKind (o : Array (String × Json)) : Option Json := match field o "init" with
    | some (.obj i) => field i "kind"
    | _ => none
  let over := statics.filter isOverridden
  if statics.isEmpty then some "no static initialiser lists"
  -- `.i = 1` and `[0 ... 1] = { 1, 2 }`'s `1` (whose element 0 `[0] = {}` replaces,
  -- and element 1 `.x` keeps).
  else if !(over.any fun o => initKind o == some (.str "expr") && designatorKinds o == #[.str "member"]) then
    some "the overridden .i = 1 is not an unfolded expr"
  else if over.any (initKind · == some (.str "scalar")) then some "an overridden scalar is folded"
  else if !(statics.any fun o => designatorKinds o == #[.str "range"] && !isOverridden o) then
    some "the range is not kept"
  else if !(statics.any fun o => initKind o == some (.str "string") && !isOverridden o) then
    some "the split string is not kept"
  else if (listItems j).size ≤ statics.size then some "the automatic initialisers are not lists"
  else none

def writtenFlexSrc : String :=
    "struct F { int n; int a[]; };\n" ++
  "struct F f1 = { 1, .a = { 1, 2 }, .a = {} };\n" ++
  "struct F f2 = { 3, .a = {} };\n" ++
  "struct F f3 = { 2, .a = { [3] = 4 }, .a[1] = 7 };\n"

/-- (`main-226c683 --emit=decls`.) -/
def writtenFlexDecls : String :=
    "object f1 external definition align 4 : C1\n" ++
  "  int 4 1\n" ++
  "  int 4 1\n" ++
  "  int 4 2\n" ++
  "object f2 external definition align 4 : C1\n" ++
  "  int 4 3\n" ++
  "object f3 external definition align 4 : C1\n" ++
  "  int 4 2\n" ++
  "  zeros 4\n" ++
  "  int 4 7\n" ++
  "  zeros 4\n" ++
  "  int 4 4\n" ++
  "composite C1 struct size 4 align 4\n" ++
  "  member n offset 0 align 4 : int\n" ++
  "  member a offset 4 align 4 : []int\n"

/-- Empty braces for a flexible array member override nothing, and are
kept, marked `noop`, not overridden (Codex review of 30fab01b, 6); a
member given elements by designators has them. -/
def writtenFlex : TestCase := asWritten "a flexible array member's initialiser is kept as written"
    writtenFlexSrc writtenFlexDecls fun j =>
  let items := listItems j
  let noops := items.filter fun o => field o "noop" == some (.bool true)
  if items.any isOverridden then some "an item is marked overridden"
  else if noops.size != 2 then some s!"{noops.size} items marked noop, not 2"
  else if !(noops.all fun o => match field o "init" with
      | some (.obj i) => field i "kind" == some (.str "empty")
      | _ => false) then some "an item marked noop is not the flexible member's empty braces"
  else none

def bracesSrc : String :=
    "struct S { int x, y; };\n" ++
  "typedef struct S T;\n" ++
  "struct S s = (T){ .x = 1 };\n" ++
  "struct O { T m; int k; } o = { .m = (T){ .y = 2 }, 3 };\n" ++
  "int f(int k) {\n" ++
  "  struct S a = (T){ .y = k };\n" ++
  "  int b[2] = { [1] = 3 }, c[1] = {};\n" ++
  "  return a.y + b[1] + c[0];\n" ++
  "}\n"

/-- The character of `bracesSrc` at an initialiser's `loc` (its line and
column), and its span. -/
def locSpan (o : Array (String × Json)) : Option (Char × Int × Int) := do
  let .arr #[_, line, col, _] ← field o "loc" | none
  let (a, b) ← spanOf o
  let l ← (bracesSrc.splitOn "\n")[(← line.int?).toNat - 1]?
  return (← l.toList[(← col.int?).toNat - 1]?, a, b)

/-- (`main-226c683 --emit=decls`.) -/
def bracesDecls : String :=
    "object o external definition align 4 : C1\n" ++
  "  zeros 4\n" ++
  "  int 4 2\n" ++
  "  int 4 3\n" ++
  "object s external definition align 4 : C2\n" ++
  "  int 4 1\n" ++
  "  zeros 4\n" ++
  "function f external external definition : fn(int) -> int\n" ++
  "composite C1 struct size 12 align 4\n" ++
  "  member m offset 0 align 4 : C2\n" ++
  "  member k offset 8 align 4 : int\n" ++
  "composite C2 struct size 8 align 4\n" ++
  "  member x offset 0 align 4 : int\n" ++
  "  member y offset 4 align 4 : int\n" ++
  "body f (v1 : int)\n" ++
  "  (= (. v2 C2#0) 0:int)\n" ++
  "  (= (. v2 C2#1) v1)\n" ++
  "  (= (* (ptr+ v3 0:int)) 0:int)\n" ++
  "  (= (* (ptr+ v3 1:int)) 3:int)\n" ++
  "  (zero v4)\n" ++
  "  return (+.s32 (+.s32 (. v2 C2#1) (* (ptr+ v3 1:int))) (* (ptr+ v4 0:int)))\n" ++
  "  locals v2 : C2 align 4, v3 : [2]int align 4, v4 : [1]int align 4\n"

/-- A GNU compound literal as an object's initialiser (`T s = (T){ ... }`)
is kept as written, with the literal's type name (its typedef), position
and span, around its list (Codex review of 30fab01b, 4); and braces, a
list's or empty, have their position and span (5): the literal's at its
`(`, its list's at its `{`, within it. -/
def writtenBraces : TestCase := asWritten "compound literals as initialisers and braces are kept with their spans"
    bracesSrc bracesDecls fun j =>
  let types := match j.get? "types" with | some (.arr ts) => ts | _ => #[]
  let atC (o : Array (String × Json)) (c : Char) : Bool := match locSpan o with
    | some (x, a, b) => a < b && x == c
    | none => false
  let cs := kindObjs j "compound"
  let lists := kindObjs j "list"
  let empties := kindObjs j "empty"
  if cs.size != 3 then some s!"{cs.size} compound literals as initialisers, not 3"
  else if !(cs.all fun c => match field c "type" with
      | some n => match n.int? with
        | some i => match types[i.toNat]? with
          | some t => t.get? "written" == some (.str "T")
          | none => false
        | none => false
      | none => false) then some "a compound literal's type is not written T"
  else if !(cs.all (atC · '(')) then some "a compound literal's position is not its '('"
  else if !(cs.all fun c => match field c "init" with
      | some (.obj i) => field i "kind" == some (.str "list") && atC i '{' &&
        match locSpan c, locSpan i with
        | some (_, a, b), some (_, a', b') => a < a' && b' == b
        | _, _ => false
      | _ => false) then some "a compound literal's list is not its braces, within it"
  else if lists.size != 5 || !(lists.all (atC · '{')) then some "a list's position is not its '{'"
  else if empties.size != 1 then some s!"{empties.size} empty braces, not 1"
  else match empties[0]? >>= locSpan with
    | some (x, a, b) =>
      if a + 1 == b && x == '{' then none
      else some "the empty braces' position or span is not theirs"
    | none => some "the empty braces have no position or span"

/-- A static initialiser that a flexible array member's item designates
past the extent a later list gives the member (`.a[4] = 5, .a = { 7 }`)
lowers resolved (`StaticObjInit.lower` without `direct`), with every item
live, as when no item is marked overridden: replayed against the extent
typing used, then laid out with the final one (Codex review of 30fab01b, 1;
fixed with the one-pass lowering). -/
def flexReplay : TestCase :=
  { name := "a flexible member's item past its final extent lowers resolved",
    run := pure <| Id.run do
      let src := "struct F { int n; int a[]; };\nstruct F s = { .a[4] = 5, .a = { 7 } };\n"
      let .ok t := typeSource env src | return some "does not type"
      let p := t.program
      let some g := p.globals[0]? | return some "no object"
      let some (some oi) := p.globalInits[0]? | return some "no initialiser"
      let S : TypedSource.StaticCtx := { target := p.target, composites := p.composites, enums := p.enums }
      let unmark : TypedSource.Init → TypedSource.Init
        | .list items l s => .list (items.map fun (.mk ds p x _ isp dl) => .mk ds p x .live isp dl) l s
        | i => i
      for (what, oi) in [("as typed", oi), ("unmarked", { oi with init := unmark oi.init })] do
        for direct in [true, false] do
          match oi.lower S g.type (direct := direct) with
          | .error e => return some s!"{what}, direct {direct}: {e}"
          | .ok gi =>
            let seven := match gi.typed with
              | .struct #[.zero, .array #[.scalar v]] => (v.node matches .intConst 7)
              | _ => false
            if !seven || gi.flexCount != 1 then
              return some s!"{what}, direct {direct}: not 0 and 7, with one element"
      return none }

/-- The lowering of an initialiser as written, on crafted trees: an item a
later one overrides is not lowered (its call is gone), whatever typing
marked it; the steps follow the items in list order. -/
def resolveOrder : TestCase :=
  { name := "lowering applies the items of an initialiser in list order",
    run := pure <| Id.run do
      let src := "int g(int);\nint f(void) { int a[2] = { [1] = g(1), [0] = 2, [1] = 3 }; return a[1]; }\n"
      let t ← match typeSource env src with
        | .error ds => return some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => pure t
      let unmark : TypedSource.Init → TypedSource.Init
        | .list items l s => .list (items.map fun (.mk ds p x _ isp dl) => .mk ds p x .live isp dl) l s
        | i => i
      let rec unmarkS : TypedSource.Stmt → TypedSource.Stmt
        | .initObject n ty i => .initObject n ty (unmark i)
        | .block sc body => .block sc (body.map unmarkS)
        | st => st
      let p := { t.program with functions := t.program.functions.map fun fd =>
        { fd with body := fd.body.map fun b => { b with body := unmarkS b.body } } }
      match TypedSource.lower t.program, TypedSource.lower p with
      | .ok a, .ok b =>
        if Ast.JsonCodec.encodeString a != Ast.JsonCodec.encodeString b then
          return some "the overridden flag changes the lowering"
        let got := Emit.Normal.decls t.program.target a
        if (got.splitOn "call").length > 1 then return some s!"the overridden call is lowered:\n{got}"
        let i0 := (got.splitOn "ptr+ v1 0:int").head!.length
        let i1 := (got.splitOn "ptr+ v1 1:int").head!.length
        if i0 > i1 then return some s!"the steps are not in list order:\n{got}"
        return none
      | _, _ => return some "does not lower" }

/-! ### Integer constant expressions as written (#487) -/

/-- The kept constant expressions (`constExprs`) of the program, then of
each function body: the site's kind, the expression's kind and span, and
the value. -/
def constExprsOf (j : Json) : Array (String × String × Option (Int × Int) × Option Int) :=
  let entries (v : Option Json) : Array (Array (String × Json)) := match v with
    | some (.arr xs) => xs.filterMap fun (x : Json) => match x with | .obj o => some o | _ => none
    | _ => #[]
  let top := match j with | .obj fs => fs | _ => #[]
  let bodies := (match field top "functions" with
    | some (.arr fs) => fs
    | _ => #[]).filterMap fun (f : Json) => match f with
      | .obj o => match field o "body" with
        | some (.obj b) => some (field b "constExprs")
        | _ => none
      | _ => none
  (#[field top "constExprs"] ++ bodies).flatMap entries |>.map fun c =>
    let e := match field c "e" with | some (.obj o) => o | _ => #[]
    let str (v : Option Json) := match v with | some (.str k) => k | _ => "?"
    (str (field c "kind"), str (field e "kind"), spanOf e, (field c "value").bind Json.int?)

/-- The `sizeofExpr` nodes of the tree, in source order: each one's span
and its operand's kind and span. -/
def sizeofsIn (j : Json) : Array ((Option (Int × Int)) × String × Option (Int × Int)) :=
  let all := (ofKind j "sizeofExpr").map fun fs => match field fs "operand" with
    | some (.obj o) => (spanOf fs, match field o "kind" with | some (.str k) => k | _ => "?", spanOf o)
    | _ => (spanOf fs, "?", none)
  all.qsort fun a b => ((a.1.map (·.1)).getD 0) < ((b.1.map (·.1)).getD 0)

/-- On `src`: `test` of the typed JSON, which round-trips, and lowering
gives `elaborate`'s program, byte for byte in the AST's JSON. -/
def keptLowered (name src : String) (test : Json → Option String) : TestCase :=
  { name, run := pure <| match typedJson src with
      | .error e => some e
      | .ok j => match test j with
        | some e => some e
        | none => match typeSource env src, elaborate env src with
          | .ok t, .ok e => match TypedSource.JsonCodec.roundTrip t.program, TypedSource.lower t.program with
            | .error err, _ => some s!"round trip: {err}"
            | _, .error err => some s!"lowering failed: {err.msg}"
            | .ok _, .ok p =>
              if Ast.JsonCodec.encodeString p != Ast.JsonCodec.encodeString e.program then
                some "lowering is not the elaborated program"
              else none
          | _, _ => some "does not elaborate" }

/-- The repro of #487: an enumerator's value and an array's bound keep
their `sizeof`, with its operand and span, beside the folded value. -/
def constExprRepro : TestCase := keptLowered "#487: a sizeof in an enumerator value and an array bound is kept"
    "enum { N = sizeof(1 + 2) }; int a[sizeof(3 + 4)];\n" fun j =>
  -- enum0 {1 N2 =3 sizeof4 (5 1 6 +7 2 8 )9 }10 ;11 int12 a13 [14 sizeof15 (16 3 17 +18 4 19 )20 ]21 ;22
  let want := #[("enumerator", "sizeofExpr", some (4, 9), some 4), ("arrayBound", "sizeofExpr", some (15, 20), some 4)]
  let got := constExprsOf j
  let named := (objects j).any fun fs => field fs "kind" == some (.str "enumerator") &&
    field fs "name" == some (.str "N") && field fs "enum" == some (.num 0)
  if got != want then some s!"kept {got}"
  else if !named then some "the enumerator entry does not name N of enum 0"
  else if sizeofsIn j != #[(some (4, 9), "paren", some (5, 9)), (some (15, 20), "paren", some (16, 20))] then
    some s!"the sizeof nodes {sizeofsIn j}"
  else none

def constSitesSrc : String :=
  "char c;\n" ++
  "enum E { A = sizeof c };\n" ++
  "typedef int T[sizeof (c) + 1];\n" ++
  "struct S { int f : sizeof c; _Alignas (sizeof (int) * sizeof c) int g; };\n" ++
  "_Static_assert (sizeof c == 1, \"c\");\n" ++
  "int a[sizeof c] __attribute__ ((aligned (sizeof c * 8)));\n" ++
  "int h (int n) { switch (n) { case sizeof c: return 1; " ++
  "case sizeof (c) + 1 ... 3 * sizeof c: return 2; } return 0; }\n"

/-- Every place whose integer constant expression the AST holds folded
keeps it as written, with its span and its `sizeof` operand. -/
def constExprSites : TestCase := keptLowered "integer constant expressions are kept as written at every place"
    constSitesSrc fun j =>
  let want := #[
    ("enumerator", "sizeofExpr", some (8, 9), some 1), ("arrayBound", "arith", some (16, 21), some 2),
    ("bitWidth", "sizeofExpr", some (30, 31), some 1), ("alignas", "arith", some (35, 41), some 4),
    ("staticAssert", "cmp", some (50, 53), some 1), ("arrayBound", "sizeofExpr", some (61, 62), some 1),
    ("aligned", "arith", some (69, 72), some 8), ("caseLabel", "sizeofExpr", some (90, 91), some 1),
    ("caseLow", "arith", some (97, 102), some 2), ("caseHigh", "arith", some (104, 107), some 3)]
  let sizeofs := #[(some (8, 9), "var", some (9, 9)), (some (16, 19), "paren", some (17, 19)),
    (some (30, 31), "var", some (31, 31)), (some (40, 41), "var", some (41, 41)),
    (some (50, 51), "var", some (51, 51)), (some (61, 62), "var", some (62, 62)),
    (some (69, 70), "var", some (70, 70)), (some (90, 91), "var", some (91, 91)),
    (some (97, 100), "paren", some (98, 100)), (some (106, 107), "var", some (107, 107))]
  let got := constExprsOf j
  let member := (objects j).any fun fs => field fs "kind" == some (.str "bitWidth") && field fs "member" == some (.str "f")
  if got != want then some s!"kept {got}"
  else if !member then some "the bit-field entry does not name f"
  else if sizeofsIn j != sizeofs then some s!"the sizeof nodes {sizeofsIn j}"
  else none

def constRefsSrc : String :=
  "enum E { A = 5, B = A + 1 };\n" ++
  "int a[2] = (int[1 + 1]){3, 4};\n" ++
  "int f(void) { return _Generic(1, int: 0, default: ({ static int m; int b[sizeof(m)]; m + b[0]; })); }\n" ++
  "int g2;\n"

/-- What a kept constant expression names is kept: an enumeration constant
as `enumConst` with its name; the bound of a compound literal's type that
typing rewrites as its list; and, in a generic selection's other
association, the object it declares, by its symbol in the source-only
storage (not by a key a later object reuses). -/
def constExprRefs : TestCase := keptLowered "kept constant expressions keep the names they read"
    constRefsSrc fun j =>
  let got := constExprsOf j
  -- enum0 E1 {2 A3 =4 5 5 ,6 B7 =8 A9 +10 1 11 }12 ;13
  -- int14 a15 [16 2 17 ]18 =19 (20 int21 [22 1 23 +24 1 25 ]26 )27 ...
  let want := #[("enumerator", "intConst", some (5, 5), some 5), ("enumerator", "arith", some (9, 11), some 6),
    ("arrayBound", "intConst", some (17, 17), some 2), ("arrayBound", "arith", some (23, 25), some 2)]
  let enumRef := (kindObjs j "enumConst").any fun fs =>
    field fs "name" == some (.str "A") && field fs "value" == some (.num 5) && spanOf fs == some (9, 9)
  let refs := (objects j).filterMap fun fs =>
    if field fs "kind" == some (.str "global") then field fs "symbol" else none
  let soGlobal := match j with
    | .obj top => match field top "sourceOnly" with
      | some (.obj so) => match field so "globals" with
        | some (.arr #[.obj g]) => field g "symbol"
        | _ => none
      | _ => none
    | _ => none
  if (got.extract 0 4) != want then some s!"kept {got}"
  else if !enumRef then some "no enumConst A"
  else if soGlobal.isNone then some "no source-only global"
  else if (refs.filter (· == soGlobal.get!)).size != 2 then
    some s!"the references to m are not by its symbol {(soGlobal.map (·.render)).getD ""}: {refs.map (·.render)}"
  else none

/-- The read of a `constexpr` object folded into a constant has the read's
span (C23 6.7.1), so a bound that names one is in source order. -/
def constexprSpan : TestCase :=
  { name := "a folded constexpr read keeps its span", run := pure <|
      let src := "int a[1]; constexpr int N = 2; int b[N];\n"
      match typeSource { env with dialect := ⟨.c23, false⟩ } src with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t =>
        let spans := t.program.constExprs.map fun c => match c.expr with
          | .mk _ _ _ _ sp => (sp.first, sp.last)
        if spans == #[(3, 3), (15, 15)] then none else some s!"spans {spans}" }

/-- A builtin whose signature has GCC's type of a width (`IntKind.bits`)
has GCC's name for it in the JSON encodings, which read it back (#487); one
of a width no bit-field type has is refused, not written as a type the
decoder refuses. -/
def bitsBuiltins : List TestCase :=
  let b : Ast.BuiltinDecl := { name := "__my_bits", params := #[.typed (.int (.bits false 40)),
    .typed (.pointer (.int (.bits true 5)) { const := true })], result := .typed (.int (.bits true 9)) }
  let withB : Env := { env with builtins := #[b] }
  let bad : Env := { env with builtins := #[{ b with result := .typed (.int (.bits true 32)) }] }
  let src := "int x;\n"
  [ { name := "a builtin of a bits type: the typed JSON round-trips", run := pure <|
        match typeSource withB src with
        | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok t => match TypedSource.JsonCodec.roundTrip t.program with
          | .error e => some e
          | .ok s =>
            if (s.splitOn "{\"type\":\"<unnamed-unsigned:40>\"}").length != 2 then some s
            else if (s.splitOn "{\"type\":\"const <unnamed-signed:5> *\"}").length != 2 then some s
            else match TypedSource.JsonCodec.decodeString s with
              | .ok u => if u.builtins == #[b] then none else some "the builtins read back differ"
              | .error e => some s!"{e.msg}" },
    { name := "a builtin of a bits type: the AST's JSON round-trips", run := pure <|
        match elaborate withB src with
        | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
        | .ok e => match Ast.JsonCodec.roundTrip e.program with
          | .error e => some e
          | .ok _ => none },
    { name := "a builtin of a bits type: the environment's JSON round-trips", run := pure <|
        match withB.toJson with
        | .error e => some e
        | .ok j => match Env.ofJson j with
          | .ok e => if e.builtins == #[b] then none else some "the builtins read back differ"
          | .error e => some e },
    { name := "a builtin of a bits type of a width no bit-field has is not encoded", run := pure <|
        match typeSource bad src, elaborate bad src, bad.toJson with
        | .ok t, .ok e, .error _ =>
          match TypedSource.JsonCodec.encodeChecked t.program, Ast.JsonCodec.encodeChecked e.program with
          | .error m1, .error m2 =>
            if m1.startsWith Ast.JsonCodec.badWidthPrefix && m2.startsWith Ast.JsonCodec.badWidthPrefix then none
            else some s!"{m1} / {m2}"
          | _, _ => some "encoded"
        | _, _, _ => some "does not elaborate, or the environment is written" },
    { name := "GCC's name of a bits type parses only for a bit-field width", run := pure <|
        let ok := ["<unnamed-signed:40>", "unsigned char *", "const <unnamed-unsigned:1> * const *"]
        let bad := ["<unnamed-signed:32>", "<unnamed-signed:0>", "<unnamed-signed:128>", "<unnamed-signed:040>",
          "<unnamed-signed:>", "<unnamed-long:5>"]
        if !ok.all (fun s => (Ast.BuiltinType.parse? s).map Ast.BuiltinType.spelling == some s) then some "a spelling does not read back"
        else if bad.any (Ast.BuiltinType.parse? · |>.isSome) then some "a bad spelling reads"
        else none } ]

/-! ### Unevaluated bounds and string initialisers as written (#503) -/

/-- The kind and span of the expression `k` of the object `fs`. -/
def kindSpan (fs : Array (String × Json)) (k : String) : Option (String × Option (Int × Int)) :=
  match field fs k with
  | some (.obj o) => some (match field o "kind" with | some (.str s) => s | _ => "?", spanOf o)
  | _ => none

/-- The `unevaluatedBounds` nodes of the tree: each one's span, the kind
and span of each bound's size expression, and the kind and span of the
expression they are written in. -/
def unevaluatedBoundsIn (j : Json) :
    Array (Option (Int × Int) × Array (Option (String × Option (Int × Int))) × Option (String × Option (Int × Int))) :=
  (ofKind j "unevaluatedBounds").map fun fs =>
    let bs := match field fs "bounds" with
      | some (.arr bs) => bs.map fun b => match b with | .obj o => kindSpan o "size" | _ => none
      | _ => #[]
    (spanOf fs, bs, kindSpan fs "e")

/-- The issue's repro (#503): the bound of a type name that is not a
variable length array, `sizeof (int (*)[++n])`, is kept as written, not
evaluated, with its span, around the `sizeof`; so in `_Alignof`, and a
`typeof` operand of variably modified type. -/
def unevaluatedBoundsRepro : TestCase := keptLowered "#503: the bounds of a type name that sizeof does not evaluate are kept"
    ("int f(int n) { return sizeof(int (*)[++n]) + _Alignof(int (*)[n--]); }\n" ++
     "int g(int n) { int a[n]; return sizeof(__typeof__(*&a) *); }\n") fun j =>
  -- int0 f1 (2 int3 n4 )5 {6 return7 sizeof8 (9 int10 (11 *12 )13 [14 ++15 n16 ]17 )18 +19
  -- _Alignof20 (21 int22 (23 *24 )25 [26 n27 --28 ]29 )30 ;31 }32
  -- int33 g34 (35 int36 n37 )38 {39 int40 a41 [42 n43 ]44 ;45 return46 sizeof47 (48 __typeof__49
  -- (50 *51 &52 a53 )54 *55 )56 ;57 }58
  let want := #[(some (8, 18), #[some ("incDec", some (15, 16))], some ("sizeofType", some (8, 18))),
    (some (20, 30), #[some ("incDec", some (27, 28))], some ("alignofType", some (20, 30))),
    (some (47, 56), #[some ("deref", some (51, 53))], some ("sizeofType", some (47, 56)))]
  let got := unevaluatedBoundsIn j
  let names := (ofKind j "unevaluatedBounds").map fun fs => match field fs "bounds" with
    | some (.arr bs) => bs.map fun b => match b with
      | .obj o => match field o "bound" with | some (.str n) => n.isEmpty | _ => false
      | _ => false
    | _ => #[]
  if got != want then some s!"kept {got}"
  -- (A hidden bound has its name; a `typeof` operand an empty one.)
  else if names != #[#[false], #[false], #[true]] then some s!"bound names {names}"
  else none

/-- A cast to a variably modified type in a static initialiser keeps its
bounds, which are not evaluated, around the cast; GNU `__alignof__` of an
expression keeps its operand (`alignofExpr`). -/
def unevaluatedBoundsCast : TestCase := keptLowered "#503: a static cast's bounds and __alignof__'s operand are kept"
    "int f(int n) { static int (*q)[4] = (int (*)[n])0; return __alignof__(n + 1) + (q != 0); }\n" fun j =>
  -- int0 f1 (2 int3 n4 )5 {6 static7 int8 (9 *10 q11 )12 [13 4 14 ]15 =16 (17 int18 (19 *20 )21
  -- [22 n23 ]24 )25 0 26 ;27 return28 __alignof__29 (30 n31 +32 1 33 )34
  let want := #[(some (17, 26), #[some ("conv", some (23, 23))], some ("conv", some (17, 26)))]
  let got := unevaluatedBoundsIn j
  let al := (ofKind j "alignofExpr").map fun fs => (spanOf fs, kindSpan fs "operand", kindSpan fs "value")
  if got != want then some s!"kept {got}"
  else if al != #[(some (29, 34), some ("paren", some (30, 34)), some ("alignofType", some (29, 34)))] then
    some s!"__alignof__ {al}"
  else none

/-- The paren nodes, outermost first, then the string literal, of a
string initialiser's `e`: each one's kind and span. -/
partial def parenChain (fs : Array (String × Json)) : Array (String × Option (Int × Int)) :=
  let here := (match field fs "kind" with | some (.str s) => s | _ => "?", spanOf fs)
  match field fs "e" with
  | some (.obj o) => #[here] ++ parenChain o
  | _ => #[here]

/-- The string literal of a character array's initialiser is kept as
written, with its parentheses and spans (#503), in a declaration, in
braces and after a designator, for automatic and static objects; its
string is source-only, and the program's strings are as without it. -/
def stringInitsWritten : TestCase := keptLowered "#503: a string initialiser is kept as written, with its parentheses"
    ("struct S { char a[3]; };\n" ++
     "int f(void) { char s[] = ((\"abc\")); struct S u = { .a = (\"xy\") }; return s[0] + u.a[0]; }\n" ++
     "char t[] = { __extension__ \"q\" };\n") fun j =>
  -- struct0 S1 {2 char3 a4 [5 3 6 ]7 ;8 }9 ;10
  -- int11 f12 (13 void14 )15 {16 char17 s18 [19 ]20 =21 (22 (23 "abc"24 )25 )26 ;27
  -- struct28 S29 u30 =31 {32 .33 a34 =35 (36 "xy"37 )38 }39 ;40 return41 ... ;
  -- char t [ ] = { __extension__ "q" } ;
  let inits := (kindObjs j "string").filterMap fun fs => match field fs "e" with
    | some (.obj o) => some (parenChain o)
    | _ => none
  let strs := (ofKind j "stringLit").filterMap fun fs => match field fs "symbol" with
    | some (.str s) => some s | _ => none
  let soStrings := match j with
    | .obj top => match field top "sourceOnly" with
      | some (.obj so) => match field so "strings" with
        | some (.arr xs) => xs.filterMap fun (x : Json) => match x with
          | .obj o => match field o "symbol" with | some (.str s) => some s | _ => none
          | _ => none
        | _ => #[]
      | _ => #[]
    | _ => #[]
  let progStrings := match j with
    | .obj top => match field top "strings" with | some (.arr xs) => xs.size | _ => 99
    | _ => 99
  let want := #[#[("paren", some (22, 26)), ("paren", some (23, 25)), ("stringLit", some (24, 24))],
    #[("paren", some (36, 38)), ("stringLit", some (37, 37))]]
  if inits.extract 0 2 != want then some s!"the string initialisers {inits}"
  -- (`__extension__` is kept, #508.)
  else if inits.size != 3 || ((inits[2]?.map (·.map (·.1))) != some #["extension", "stringLit"]) then
    some s!"the braced static one {inits}"
  else if strs.size != 3 || !strs.all soStrings.contains then some s!"strings {strs}, source-only {soStrings}"
  else if progStrings != 0 then some s!"{progStrings} program strings"
  else none

/-- What the tree keeps only for its readers (#503) changes none of the
elaborator's decisions (the Codex review of #503): a `__builtin_constant_p`
in `__alignof__`'s operand or in an unevaluated bound does not make
`__builtin_expect`'s hint unsupported, and a `may_alias` typedef there
does not make the `sizeof` or `__alignof__` around it may-alias. -/
def keptNotDecisive : TestCase := keptLowered "#503: what typing keeps for readers decides nothing"
    ("typedef int __attribute__((may_alias)) A;\n" ++
     "long f(int n, A m) {\n" ++
     "  long r = __builtin_expect(__alignof__(__builtin_constant_p(n)), n++);\n" ++
     "  long s = __builtin_expect(sizeof(int (*)[__builtin_constant_p(n) + n]), n++);\n" ++
     "  __auto_type a = sizeof(sizeof(int (*)[m]));\n" ++
     "  __auto_type b = sizeof(__alignof__(m));\n" ++
     "  return r + s + a + b;\n}\n") fun j =>
  if (ofKind j "alignofExpr").size != 2 || (ofKind j "unevaluatedBounds").size != 2 then
    some "the operands and bounds are not kept"
  else none

/-- The source traversal (`foldSrcE`) visits the string literal of a
string initialiser, with its parentheses; the elaborator's (`kept :=
false`) and the evaluation traversal do not. -/
def stringInitTraversal : TestCase :=
  { name := "#503: the source traversal visits a string initialiser's literal", run := pure <|
      match typeSource env "int f(void) { char s[] = ((\"ab\")); return s[0]; }\n" with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t =>
        let body := (t.program.functions.filterMap (·.body)).map (·.body)
        let kinds (kept : Bool) := body.foldl (init := #[]) fun acc st =>
          TypedSource.foldSrcS (fun acc e => match e.ownNode with
              | .stringLit _ => acc.push ("stringLit", e.span.first, e.span.last)
              | .paren .. => acc.push ("paren", e.span.first, e.span.last)
              | _ => acc) (fun acc _ => acc) acc st kept
        let evals := body.foldl (init := 0) fun n st =>
          TypedSource.foldS (fun n e => if e.node matches .stringLit _ then n + 1 else n) (fun n _ => n) n st
        -- int0 f1 (2 void3 )4 {5 char6 s7 [8 ]9 =10 (11 (12 "ab"13 )14 )15 ;16
        let want : Array (String × Nat × Nat) := #[("paren", 11, 15), ("stringLit", 13, 13)]
        if kinds true != want then some s!"the source traversal saw {kinds true}"
        else if kinds false != #[] then some s!"the elaborator's traversal saw {kinds false}"
        else if evals != 0 then some s!"the evaluation traversal saw {evals} string literals"
        else none }

/-! ### The rest of the source as written (#508) -/

/-- The objects of kind `k`, expressions or not. -/
def ofKind' (j : Json) (k : String) : Array (Array (String × Json)) := kindObjs j k

/-- The kept parts that are in no expression (`writtenParts`), of each
function body, then of the program: each one's kind, its bound or
attribute and index, and the kind and span of its expression or name. -/
def writtenPartsOf (j : Json) : Array String :=
  let entries (v : Option Json) : Array (Array (String × Json)) := match v with
    | some (.arr xs) => xs.filterMap fun (x : Json) => match x with | .obj o => some o | _ => none
    | _ => #[]
  let top := match j with | .obj fs => fs | _ => #[]
  let bodies := (match field top "functions" with
    | some (.arr fs) => fs
    | _ => #[]).filterMap fun (f : Json) => match f with
      | .obj o => match field o "body" with
        | some (.obj b) => some (field b "writtenParts")
        | _ => none
      | _ => none
  let str (v : Option Json) := match v with
    | some (.str k) => k | some (.num n) => toString n | some .null => "null" | _ => "?"
  (bodies.push (field top "writtenParts")).flatMap entries |>.map fun w =>
    let inner := match kindSpan w "size", kindSpan w "e" with
      | some k, _ | none, some k => s!"{k.1} {k.2}"
      | none, none => s!"{str (field w "name")} {spanOf w}"
    match str (field w "kind") with
    | "prototypeBound" => s!"prototypeBound: {inner}"
    | "attrExpr" => s!"attrExpr {str (field w "attribute")} {str (field w "index")}: {inner} {str (field w "value")}"
    | k => s!"{k} {str (field w "attribute")} {str (field w "index")}: {inner}"

/-- The issue's first item (#508): the bounds of the parameters of a
prototype that is not a definition's are kept, with their spans, in the
program's or the function body's `writtenParts`; a definition's own are
in its parameters, not there. -/
def prototypeBounds : TestCase := keptLowered "#508: a prototype's parameter bounds are kept"
    ("void g(int n, int a[n++]); int f(int m) { return sizeof(void (*)(int, int[m++])); }\n" ++
     "int h(int k, int b[k++]) { return b[0]; }\n") fun j =>
  -- void0 g1 (2 int3 n4 ,5 int6 a7 [8 n9 ++10 ]11 )12 ;13 int14 f15 (16 int17 m18 )19 {20
  -- return21 sizeof22 (23 void24 (25 *26 )27 (28 int29 ,30 int31 [32 m33 ++34 ]35 )36 )37 ;38 }39
  let want := #["prototypeBound: incDec (some (33, 34))", "prototypeBound: incDec (some (9, 10))"]
  -- (The parameters' declarations are kept too, `param`, #524.)
  let got := (writtenPartsOf j).filter (·.startsWith "prototypeBound")
  if got != want then some s!"kept {got}" else none

/-- The type name of `_Alignas (type)` is kept, as an `alignofType` with
the type name's span and the alignment, in `constExprs` (#508). -/
def alignasTypes : TestCase := keptLowered "#508: the type name of _Alignas (type) is kept"
    "_Alignas(long) char c; int f(void) { _Alignas(short) char d = 0; return d; }\n" fun j =>
  -- _Alignas0 (1 long2 )3 char4 c5 ;6 int7 f8 (9 void10 )11 {12 _Alignas13 (14 short15 )16
  let got := (constExprsOf j).filter (·.1 == "alignasType")
  let want := #[("alignasType", "alignofType", some (2, 2), some 8), ("alignasType", "alignofType", some (15, 15), some 2)]
  if got != want then some s!"kept {got}" else none

/-- The `foldedArgs` nodes of the tree: each one's span, the kinds and
spans of its arguments, and the kind of the expression lowered. -/
def foldedArgsIn (j : Json) : Array (Option (Int × Int) × Array (Option (String × Option (Int × Int))) × Option String) :=
  (ofKind j "foldedArgs").map fun fs =>
    let as := match field fs "args" with
      | some (.arr as) => as.map fun a => match a with
        | .obj o => some (match field o "kind" with | some (.str s) => s | _ => "?", spanOf o)
        | _ => none
      | _ => #[]
    (spanOf fs, as, (kindSpan fs "e").map (·.1))

/-- The arguments typing folds into a builtin's call are kept (#508): a
constant memory order, both operands of `__atomic_always_lock_free`, the
type selector of `__builtin_object_size` and the alignment of
`__builtin_alloca_with_align`. -/
def foldedBuiltinArgs : TestCase := keptLowered "#508: the arguments folded into a builtin call are kept"
    ("int x; int f(int *p, int n) { int v = __atomic_load_n(&x, 2 + 3); return v + " ++
     "__builtin_object_size(p, 1 + 0) + __atomic_always_lock_free(sizeof(int), 0) + " ++
     "*(int *)__builtin_alloca_with_align(n, 8 * 8); }\n") fun j =>
  -- int0 x1 ;2 int3 f4 (5 int6 *7 p8 ,9 int10 n11 )12 {13 int14 v15 =16 __atomic_load_n17 (18
  -- &19 x20 ,21 2 22 +23 3 24 )25 ;26 return27 v28 +29 __builtin_object_size30 (31 p32 ,33 1 34
  -- +35 0 36 )37 +38 __atomic_always_lock_free39 (40 sizeof41 (42 int43 )44 ,45 0 46 )47 +48
  -- *49 (50 int51 *52 )53 __builtin_alloca_with_align54 (55 n56 ,57 8 58 *59 8 60 )61 ;62 }63
  let want := #[(some (17, 25), #[some ("conv", some (22, 24))], some "builtinCall"),
    (some (30, 37), #[some ("arith", some (34, 36))], some "builtin"),
    (some (39, 47), #[some ("sizeofType", some (41, 44)), some ("intConst", some (46, 46))], some "builtinCall"),
    (some (54, 61), #[some ("arith", some (58, 60))], some "builtin")]
  let got := foldedArgsIn j
  if got != want then some s!"kept {got}" else none

/-- The `folded` nodes of the tree: each one's span and the kinds of what
is written and of the value lowered. -/
def foldedIn (j : Json) : Array (Option (Int × Int) × Option (String × Option (Int × Int)) × Option String) :=
  (ofKind j "folded").map fun fs => (spanOf fs, kindSpan fs "written", (kindSpan fs "value").map (·.1))

/-- A statement expression's value that GCC folds to an lvalue keeps what
is written (#508), as `__builtin_complex` of constants folded does; one
that is the lvalue itself is not wrapped. -/
def foldedValues : TestCase := keptLowered "#508: a statement expression's value folded to an lvalue is kept"
    ("int f(int n) { int y = n; return ({ (0, y); }) + ({ 1 ? y : y; }) + ({ y; }); }\n" ++
     "_Complex double z(void) { return __builtin_complex(1.0, 2.0); }\n") fun j =>
  -- int0 f1 (2 int3 n4 )5 {6 int7 y8 =9 n10 ;11 return12 (13 {14 (15 0 16 ,17 y18 )19 ;20 }21 )22
  -- +23 (24 {25 1 26 ?27 y28 :29 y30 ;31 }32 )33 +34 (35 {36 y37 ;38 }39 )40 ;41 }42
  -- _Complex43 double44 z45 (46 void47 )48 {49 return50 __builtin_complex51 (52 1.0 53 ,54 2.0 55 )56
  let want := #[(some (15, 19), some ("paren", some (15, 19)), some "var"),
    (some (26, 30), some ("cond", some (26, 30)), some "var"),
    (some (51, 56), some ("builtin", some (51, 56)), some "complexConst")]
  let got := foldedIn j
  if got != want then some s!"kept {got}" else none

/-- A folded `constexpr` read keeps the name read (#508). -/
def constexprRead : TestCase :=
  { name := "#508: a folded constexpr read keeps the name read", run := pure <|
      match typeSource { env with dialect := ⟨.c23, false⟩ } "constexpr int K = 3; int f(void) { return K; }\n" with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t => match Json.parse (TypedSource.JsonCodec.encodeString t.program) with
        | .error e => some e
        | .ok j =>
          -- constexpr0 int1 K2 =3 3 4 ;5 int6 f7 (8 void9 )10 {11 return12 K13 ;14 }15
          let got := foldedIn j
          if got != #[(some (13, 13), some ("var", some (13, 13)), some "intConst")] then some s!"kept {got}"
          else none }

/-- Unary `+` and GNU `__extension__` are kept, with their spans (#508). -/
def plusExtension : TestCase := keptLowered "#508: unary + and __extension__ are kept"
    "int f(int n) { int a = +n; int b = __extension__ (n + 1); return a + b; }\n" fun j =>
  -- int0 f1 (2 int3 n4 )5 {6 int7 a8 =9 +10 n11 ;12 int13 b14 =15 __extension__16 (17 n18 +19 1 20 )21
  let got := ((ofKind j "plus") ++ (ofKind j "extension")).map fun fs => (spanOf fs, kindSpan fs "e")
  if got != #[(some (10, 11), some ("conv", some (11, 11))), (some (16, 21), some ("paren", some (17, 21)))] then
    some s!"kept {got}"
  else none

/-- The arguments of `alloc_size`, `mode` and `malloc` are kept as written
(#508), in the program's `writtenParts`. -/
def attrArgs : TestCase := keptLowered "#508: attribute arguments are kept"
    ("void *m(int) __attribute__((alloc_size(1))); typedef int Q __attribute__((mode(QI)));\n" ++
     "void fr(void *); void *k(void) __attribute__((malloc(fr, 1)));\n") fun j =>
  -- void0 *1 m2 (3 int4 )5 __attribute__6 (7 (8 alloc_size9 (10 1 11 )12 )13 )14 ;15 typedef16
  -- int17 Q18 __attribute__19 (20 (21 mode22 (23 QI24 )25 )26 )27 ;28 void29 fr30 (31 void32 *33 )34
  -- ;35 void36 *37 k38 (39 void40 )41 __attribute__42 (43 (44 malloc45 (46 fr47 ,48 1 49 )50 )51 )52 ;53
  -- (`Q`'s `typeName`, the type its typedef gives it as written, spans
  -- its init-declarator; the `modeBase`, the `int` the mode replaces,
  -- the attribute, #518; and each parameter declaration, `int` and
  -- `void *`, #524; `k`'s sole `void` parameter, #527.)
  let want := #["param ? ?: null (some (4, 4))", "attrExpr alloc_size 0: intConst (some (11, 11)) 1",
    "typeName ? ?: Q (some (18, 27))", "modeBase ? ?: ? (some (22, 25))", "attrName mode 0: QI (some (24, 24))",
    "param ? ?: null (some (32, 33))", "voidParam ? ?: ? (some (40, 40))", "attrName malloc 0: fr (some (47, 47))",
    "attrExpr malloc 1: intConst (some (49, 49)) 1"]
  let got := writtenPartsOf j
  if got != want then some s!"kept {got}" else none

/-- The arguments kept in a `foldedArgs` decide nothing (#508): a
`__builtin_constant_p` in `__atomic_always_lock_free`'s size does not
make `__builtin_expect`'s hint unsupported. -/
def foldedArgsNotDecisive : TestCase := keptLowered "#508: the arguments folded into a call decide nothing"
    ("long f(int n) {\n" ++
     "  long t = __builtin_expect(__atomic_always_lock_free(sizeof(int) + __builtin_constant_p(n), 0), n++);\n" ++
     "  return t;\n}\n") fun j =>
  if (ofKind j "foldedArgs").size != 1 then some "the arguments are not kept" else none

/-- The source traversal (`foldSrcE`) visits what a `folded` or a
`foldedArgs` keeps; the elaborator's (`kept := false`) and the
evaluation traversal do not. -/
def foldedTraversal : TestCase :=
  { name := "#508: the source traversal visits the folded parts", run := pure <|
      match typeSource env "int x; int f(void) { return __atomic_load_n(&x, 2 + 3) + ({ (0, x); }); }\n" with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t =>
        let body := (t.program.functions.filterMap (·.body)).map (·.body)
        let kinds (kept : Bool) := body.foldl (init := #[]) fun acc st =>
          TypedSource.foldSrcS (fun acc e => match e.ownNode with
              | .arith .. => acc.push ("arith", e.span.first, e.span.last)
              | .comma .. => acc.push ("comma", e.span.first, e.span.last)
              | _ => acc) (fun acc _ => acc) acc st kept
        let evals := body.foldl (init := 0) fun n st =>
          TypedSource.foldS (fun n e => if e.node matches .arith .. | .comma .. then n + 1 else n) (fun n _ => n) n st
        -- int0 x1 ;2 int3 f4 (5 void6 )7 {8 return9 __atomic_load_n10 (11 &12 x13 ,14 2 15 +16 3 17 )18
        -- +19 (20 {21 (22 0 23 ,24 x25 )26 ;27 }28 )29
        let want : Array (String × Nat × Nat) := #[("arith", 15, 17), ("comma", 23, 25)]
        if !want.all (kinds true).contains then some s!"the source traversal saw {kinds true}"
        else if (kinds false).any (fun k => want.contains k) then some s!"the elaborator's traversal saw {kinds false}"
        -- (The evaluation traversal sees the `+` of the two only.)
        else if evals != 1 then some s!"the evaluation traversal saw {evals}"
        else none }

/-- The names of the parameters in scope at a prototype bound `fs` (#508,
#546): the first `count` of those of the record of its prototype's
parameters (`prototypeParams`) whose span is its `scope`, then those its
`outer` gives, following each record (none when one is missing). -/
def boundParamNames (j : Json) (fs : Array (String × Json)) : Option (Array String) :=
  let recs := ofKind' j "prototypeParams"
  let nat (v : Option Json) : Option Nat := (v.bind (·.int?)).bind fun i => if i < 0 then none else some i.toNat
  let rec go (fuel : Nat) (sc : Option Json) (k : Nat) (acc : Array String) : Option (Array String) :=
    match fuel with
    | 0 => none
    | fuel + 1 => do
      let r ← recs.find? fun r => field r "span" == sc
      let ps ← match field r "params" with | some (.arr ps) => some ps | _ => none
      let names := (ps.extract 0 k).filterMap fun p => match p with
        | .obj o => match field o "name" with | some (.str n) => some n | _ => none
        | _ => none
      if names.size != k then none else
      match field r "outer" with
      | some (.obj o) => go fuel (field o "scope") (← nat (field o "count")) (acc ++ names)
      | _ => some (acc ++ names)
  go 64 (field fs "scope") ((nat (field fs "count")).getD 0) #[]

/-- The typed decoder refuses a prototype bound or prototype whose
reference has no target: a count past the record's parameters, an outer
prototype that does not enclose it (here its own), and two records of one
span that differ (#546, its Codex review). -/
def prototypeRefsRefused : TestCase :=
  { name := "#546: the typed decoder refuses dangling prototype references",
    run := pure <| match typeSource env "void h(int n, void (*f)(int m, int b[n + m]));\n" with
      | .error _ => some "does not type"
      | .ok t =>
        let j := TypedSource.JsonCodec.encodeString t.program
        let dec (s : String) := (TypedSource.JsonCodec.decodeString s).toOption.isSome
        -- (The spans of `h`'s and `f`'s parameter declarations.)
        let h := "[3,22]"
        let f := "[12,21]"
        let outer := s!"\"outer\":\{\"scope\":{h},\"count\":1}"
        let bound := s!"\"scope\":{f},\"count\":1}"
        let hRec := s!"\"kind\":\"prototypeParams\",\"span\":{h}"
        if !dec j then some "the encoding does not decode"
        else if (j.splitOn outer).length != 2 || (j.splitOn bound).length != 2 then some s!"unexpected encoding {j}"
        else if dec (j.replace bound s!"\"scope\":{f},\"count\":3}") then some "a count past the parameters decodes"
        else if dec (j.replace outer s!"\"outer\":\{\"scope\":{f},\"count\":1}") then some "a prototype its own outer decodes"
        else if dec (j.replace hRec s!"\"kind\":\"prototypeParams\",\"span\":{f}") then
          some "two different records of one span decode"
        else none }

/-- Each prototype bound's parameters in scope, by name (#508, the Codex
review): its prototype's earlier ones, then those of the prototypes
around it; a block-scope prototype's own `n`, not the function's. -/
def prototypeParams : TestCase := keptLowered "#508: a prototype bound has the parameters in scope"
    ("void h(int n, void (*f)(int m, int b[n + m]));\n" ++
     "int k(int n) { void q(int n, int c[n]); return n; }\n") fun j =>
  let names := (ofKind' j "prototypeBound").map (boundParamNames j)
  if names != #[some #["n"], some #["m", "n"]] then some s!"parameters {names}" else none

/-- A definition's callback parameters' bounds (`void (*p)(int[n])`) have
the definition's earlier parameters in scope, listed once, in the record
of its parameters, not once per bound (#546): its record, and one for each
callback's prototype, with no parameters. -/
def callbackBoundParams : TestCase := keptLowered "#546: callback bounds share the parameters' record"
    "void d(int n, void (*p0)(int[n]), void (*p1)(int[n * 2])) {}\n" fun j =>
  let names := (ofKind' j "prototypeBound").map (boundParamNames j)
  let sizes := (ofKind' j "prototypeParams").map fun r => match field r "params" with
    | some (.arr ps) => ps.size
    | _ => 0
  if names != #[some #["n"], some #["n", "p0"]] then some s!"parameters {names}"
  else if sizes.qsort (· < ·) != #[0, 0, 3] then some s!"records of {sizes} parameters"
  else none

/-- The operators around a `malloc` deallocator's name are kept (#508,
the Codex review). -/
def mallocWrappers : TestCase := keptLowered "#508: the operators around a malloc deallocator are kept"
    ("void fr(void *);\nvoid *k1(void) __attribute__((malloc((&fr), 1)));\n" ++
     "void *k2(void) __attribute__((malloc(*fr)));\n") fun j =>
  -- void0 fr1 (2 void3 *4 )5 ;6 void7 *8 k1 9 (10 void11 )12 __attribute__13 (14 (15 malloc16 (17
  -- (18 &19 fr20 )21 ,22 1 23 )24 )25 )26 ;27 void28 *29 k2 30 (31 void32 )33 __attribute__34 (35 (36
  -- malloc37 (38 *39 fr40 )41 )42 )43 ;44
  let ws := (ofKind' j "attrName").map fun fs => match field fs "wrappers" with
    | some (.arr ws) => ws.filterMap fun w => match w with
      | .obj o => some (match field o "kind" with | some (.str k) => k | _ => "?", spanOf o)
      | _ => none
    | _ => #[]
  if ws != #[#[("paren", some (18, 21)), ("addrOf", some (19, 20))], #[("deref", some (39, 40))]] then
    some s!"wrappers {ws}"
  else none

/-- Nested statement expressions folded to an lvalue hold what is folded
once (#508, the Codex review): one `folded` node at each level. -/
def nestedFoldedOnce : TestCase := keptLowered "#508: nested folded statement expressions are kept once each"
    ("int w(int n) { int y = n; return ({ (0, ({ (0, ({ (0, ({ (0, ({ (0, ({ (0, ({ (0, y); })); })); }));" ++
     " })); })); })); }); }\n") fun j =>
  let n := (ofKind j "folded").size
  if n != 7 then some s!"{n} folded nodes" else none

/-- A string literal in the type name of a compound literal typing takes
as its list is kept, in the source-only storage, with the attribute
argument that reads it (#508, the Codex review). -/
def compoundTypeNameStrings : TestCase := keptLowered "#508: a compound literal's type name keeps its strings"
    ("struct S { int a; };\n" ++
     "int u(void) { struct S s = (struct S __attribute__((alloc_size(\"x\"[0])))){ 1 }; return s.a; }\n") fun j =>
  let refs := (ofKind j "stringLit").filterMap fun fs => match field fs "symbol" with
    | some (.str s) => some s | _ => none
  let so := match j with
    | .obj top => match field top "sourceOnly" with
      | some (.obj so) => match field so "strings" with
        | some (.arr xs) => xs.filterMap fun (x : Json) => match x with
          | .obj o => match field o "symbol" with | some (.str s) => some s | _ => none
          | _ => none
        | _ => #[]
      | _ => #[]
    | _ => #[]
  if refs.size != 1 || !refs.all so.contains then some s!"strings {refs}, source-only {so}" else none

/-- The `weak` argument that the generic compare-exchange drops (an
object of a size with no sized operation; GCC does not evaluate it) is
kept, with the constant orders (#508, the Codex review). -/
def droppedWeakKept : TestCase := keptLowered "#508: a generic compare-exchange's dropped weak argument is kept"
    ("struct T { char c[3]; };
struct T t, e, d;
" ++
     "int f(int n) { return __atomic_compare_exchange(&t, &e, &d, n++, 5, 5); }
") fun j =>
  -- struct0 T1 {2 char3 c4 [5 3 6 ]7 ;8 }9 ;10 struct11 T12 t13 ,14 e15 ,16 d17 ;18 int19 f20 (21
  -- int22 n23 )24 {25 return26 __atomic_compare_exchange27 (28 &29 t30 ,31 &32 e33 ,34 &35 d36 ,37
  -- n38 ++39 ,40 5 41 ,42 5 43 )44 ;45 }46
  let got := foldedArgsIn j
  if got != #[(some (27, 44), #[some ("incDec", some (38, 39)), some ("conv", some (41, 41)),
      some ("conv", some (43, 43))], some "builtinCall")] then some s!"kept {got}"
  else none

/-- `j` with the arguments of each `foldedArgs` node emptied. -/
partial def emptyFoldedArgs : Json → Json
  | .obj fs =>
    let foldedArgs := fs.any fun (k, v) => k == "kind" && v == .str "foldedArgs"
    .obj (fs.map fun (k, v) => (k, if foldedArgs && k == "args" then .arr #[] else emptyFoldedArgs v))
  | .arr xs => .arr (xs.map emptyFoldedArgs)
  | j => j

/-- The decoder refuses a `foldedArgs` node without arguments, as the
schema does (#508, the Codex review). -/
def foldedArgsNonEmpty : TestCase :=
  { name := "#508: the decoder refuses a foldedArgs without arguments", run := pure <|
      match typedJson "int x; int f(void) { return __atomic_load_n(&x, 2 + 3); }\n" with
      | .error e => some e
      | .ok j =>
        let bad := emptyFoldedArgs j
        if bad == j then some "no foldedArgs node"
        else if (TypedSource.JsonCodec.decodeString j.render).toOption.isNone then some "the encoding does not decode"
        else if (TypedSource.JsonCodec.decodeString bad.render).toOption.isSome then
          some "a foldedArgs without arguments decodes"
        else none }

/-! ### The rest of the source as written, and the coverage check (#514) -/

def c23 : Env := { env with dialect := ⟨.c23, false⟩ }

/-- `keptLowered` in the environment `e`. -/
def keptLoweredIn (e : Env) (name src : String) (test : Json → Option String) : TestCase :=
  { name, run := pure <| match typeSource e src with
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}"
      | .ok t => match Json.parse (TypedSource.JsonCodec.encodeString t.program) with
        | .error err => some s!"the encoding is not JSON: {err}"
        | .ok j => match test j with
          | some err => some err
          | none => match TypedSource.JsonCodec.roundTrip t.program, TypedSource.lower t.program, elaborate e src with
            | .error err, _, _ => some s!"round trip: {err}"
            | _, .error err, _ => some s!"lowering failed: {err.msg}"
            | _, _, .error _ => some "does not elaborate"
            | .ok _, .ok p, .ok el =>
              if Ast.JsonCodec.encodeString p != Ast.JsonCodec.encodeString el.program then
                some "lowering is not the elaborated program"
              else none }

/-- The issue's three items (#514): the parentheses around an atomic
builtin's name, the type name of `typeof_unqual` with its typedef name, and
the `*` of `[*]`, each with its span. -/
def issue514Items : TestCase := keptLoweredIn c23 "#514: callee parentheses, typeof_unqual and [*] are kept"
    ("typedef const int I;\ntypeof_unqual(I) x;\nvoid f(int a[*]);\n" ++
     "int y; int g(void) { return (__atomic_load_n)(&y, 0); }\n") fun j =>
  -- typedef0 const1 int2 I3 ;4 typeof_unqual5 (6 I7 )8 x9 ;10 void11 f12 (13 int14 a15 [16 *17 ]18
  -- )19 ;20 int21 y22 ;23 int24 g25 (26 void27 )28 {29 return30 (31 __atomic_load_n32 )33 (34 &35
  -- y36 ,37 0 38 )39 ;40 }41
  let cw := (ofKind j "calleeWrappers").map fun fs => (spanOf fs, match field fs "wrappers" with
    | some (.arr ws) => ws.filterMap fun w => match w with
      | .obj o => some (match field o "kind" with | some (.str k) => k | _ => "?", spanOf o)
      | _ => none
    | _ => #[])
  let typeofs := (ofKind' j "typeofType").map fun fs =>
    (field fs "unqual" == some (.bool true), spanOf fs, (field fs "type").bind Json.int?)
  let stars := (ofKind' j "star").map spanOf
  -- The type of the `typeof_unqual` is `const int` written `I`.
  let typeI := match j, typeofs[0]? with
    | .obj top, some (_, _, some n) => match field top "types" with
      | some (.arr ts) => match ts[n.toNat]? with
        | some (.obj t) => field t "written" == some (.str "I")
        | _ => false
      | _ => false
    | _, _ => false
  if cw != #[(some (31, 39), #[("paren", some (31, 33))])] then some s!"callee wrappers {cw}"
  else if typeofs.map (fun (u, sp, _) => (u, sp)) != #[(true, some (5, 8))] then
    some s!"typeof_unqual {typeofs.map (fun (u, sp, _) => (u, sp))}"
  else if !typeI then some "the typeof_unqual type is not written I"
  else if stars != #[some (17, 17)] then some s!"stars {stars}"
  else none

/-- The texts typing reads from string literals are kept with their spans
(#514): a `_Static_assert` message, a `section` name. -/
def textsKept : TestCase := keptLowered "#514: static assertion messages and attribute strings are kept"
    "_Static_assert(1, \"m\");\nint v __attribute__((section(\"s\")));\n" fun j =>
  -- _Static_assert0 (1 1 2 ,3 "m"4 )5 ;6 int7 v8 __attribute__9 (10 (11 section12 (13 "s"14 )15 )16 )17 ;18
  let str (v : Option Json) := match v with | some (.str k) => k | _ => "?"
  let got := (ofKind' j "text").map fun fs =>
    (str (field fs "owner"), (field fs "index").bind Json.int?, str (field fs "value"), spanOf fs)
  let want := #[("_Static_assert", some 1, "m", some (4, 4)), ("section", some 0, "s", some (14, 14))]
  if got != want then some s!"texts {got}" else none

/-- The bound of a variably modified compound literal that GCC takes as
its object's initialiser list, the assignment of a `__vla_bound` object
of the `--emit=c` output, a gnu_inline body a later definition replaces,
an asm immediate folded from a condition, and a `__sync` compare-and-swap
at file scope keep what typing does not otherwise (#514). -/
def foldedKept : TestCase := keptLowered "#514: what typing folds or replaces is kept"
    ("int n0; extern inline __attribute__((gnu_inline)) int h(void) { return 1; }\n" ++
     "int h(void) { return 2; }\n" ++
     "__extension__ __int128 i; unsigned long s = sizeof(__sync_val_compare_and_swap(&i, 7, 2));\n" ++
     "int ga[2], gb[2]; int *q(void) { int *p; __asm__(\"\" : \"=r\"(p) : \"i\"(1.0 ? ga : gb)); return p; }\n" ++
     "int f(int n) { unsigned long __vla_bound0; __vla_bound0 = n;\n" ++
     "  int (*a)[n] = 0; int (*b)[n] = (int (*)[n0 + 1]){ a }; return b != 0; }\n") fun j =>
  let top := match j with | .obj fs => fs | _ => #[]
  let replaced := match field top "replacedFunctions" with
    | some (.arr fs) => fs.filterMap fun f => match f with
      | .obj o => some (field o "name" == some (.str "h"), match field o "body" with | some (.obj _) => true | _ => false)
      | _ => none
    | _ => #[]
  let sizes := (ofKind' j "boundSize").size
  let assigns := (ofKind' j "boundAssign").map fun fs => match field fs "written" with
    | some (.arr ws) => ws.filterMap fun w => match w with
      | .obj o => match field o "kind" with | some (.str k) => some k | _ => none
      | _ => none
    | _ => #[]
  -- The `7` of the compare-and-swap, which file scope drops, is a kept
  -- argument; the asm operand's condition is the folded node's.
  let kept := (ofKind j "foldedArgs").size
  let folded := (ofKind j "folded").filter fun fs => match field fs "written" with
    | some (.obj o) => field o "kind" == some (.str "cond")
    | _ => false
  if replaced != #[(true, true)] then some s!"replaced {replaced}"
  else if sizes != 1 then some s!"{sizes} bound sizes"
  else if assigns != #[#["assign", "var"]] then some s!"bound assignments {assigns}"
  else if kept == 0 then some "no kept argument"
  else if folded.size != 1 then some s!"{folded.size} folded conditions"
  else none

/-- `va_arg`'s type name keeps its typedef name, and the parentheses
around a compound literal taken as its object's list are kept (#514). -/
def typeNameParens : TestCase := keptLowered "#514: va_arg's type name and a list literal's parentheses are kept"
    ("typedef long L; struct P { int a; } gp = ((struct P){ 1 });\n" ++
     "long v(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n);\n" ++
     "  long r = __builtin_va_arg(ap, L); __builtin_va_end(ap); return r; }\n") fun j =>
  -- typedef0 long1 L2 ;3 struct4 P5 {6 int7 a8 ;9 }10 gp11 =12 (13 (14 struct15 P16 )17 {18 1 19 }20 )21 ;22
  let parens := (ofKind' j "parens").map fun fs => match field fs "spans" with
    | some (.arr ss) => ss.filterMap fun sp => match sp with
      | .arr #[a, b] => do return (← a.int?, ← b.int?)
      | _ => none
    | _ => #[]
  let written := match j with
    | .obj top => match field top "types" with
      | some (.arr ts) => (ofKind' j "typeName").any fun fs => match (field fs "type").bind Json.int? with
        | some n => match ts[n.toNat]? with
          | some (.obj t) => field t "written" == some (.str "L")
          | _ => false
        | none => false
      | _ => false
    | _ => false
  if parens != #[#[(13, 21)]] then some s!"parentheses {parens}"
  -- (And `L`'s typedef's.)
  else if (ofKind' j "typeName").size != 2 || !written then some "va_arg's type name is not kept as L"
  else none

/-- The typedef name under `_Atomic`, which the atomic type's base does not
keep, is kept with the type `_Atomic` makes atomic, as written (#518):
for the specifier `_Atomic (T)` (at file scope, in a typedef, in a
`typeof`) and for the qualifier (`_Atomic T`, `T _Atomic`, in an
expression's type name, with `__auto_type`), each at its span. -/
def atomicBases : TestCase := keptLowered "#518: the typedef names under _Atomic are kept"
    ("typedef int T; _Atomic(T) a; _Atomic T b, *c; T _Atomic d; typedef _Atomic(T) AT;
" ++
     "__typeof__(_Atomic(T)) e; int f(void) { _Atomic __auto_type g = b; return sizeof(_Atomic T) + g; }
") fun j =>
  -- typedef0 int1 T2 ;3 _Atomic4 (5 T6 )7 a8 ;9 _Atomic10 T11 b12 ,13 *14 c15 ;16 T17 _Atomic18 d19 ;20
  -- typedef21 _Atomic22 (23 T24 )25 AT26 ;27 __typeof__28 (29 _Atomic30 (31 T32 )33 )34 e35 ;36 int37
  -- f38 (39 void40 )41 {42 _Atomic43 __auto_type44 g45 =46 b47 ;48 return49 sizeof50 (51 _Atomic52 T53
  -- )54 +55 g56 ;57 }58
  let types : Array Json := match j with
    | .obj top => match field top "types" with | some (.arr ts) => ts | _ => #[]
    | _ => #[]
  let written (fs : Array (String × Json)) : Option String :=
    match (field fs "type").bind Json.int? with
    | some n => match types[n.toNat]? with
      | some (.obj t) => match field t "written" with | some (.str w) => some w | _ => none
      | _ => none
    | none => none
  let got := ((ofKind' j "atomicBase").map fun fs => (spanOf fs, written fs)).qsort
    fun a b => (a.1.map (·.1)).getD 0 < (b.1.map (·.1)).getD 0
  -- (`g`'s is the inferred type, `b`'s without its `_Atomic`: `int`.)
  let want := #[(some (4, 7), some "T"), (some (10, 10), some "T"), (some (18, 18), some "T"),
                (some (22, 25), some "T"), (some (30, 33), some "T"), (some (43, 43), none),
                (some (52, 52), some "T")]
  if got != want then some s!"atomic bases {got}" else none

/-- The coverage check (`TypedSource.Coverage.check`) of the tree of
`treeSrc` against the syntax tree of `cstSrc` (both without directives):
the kinds of construct it finds not kept. -/
def coverageGaps (cstSrc treeSrc : String) (env : Env := env) : Except String (Array String) := do
  let d := env.dialect
  let (toks, _) := Syntax.lex d "<input>" cstSrc
  let (tu, ds) := Syntax.parse d toks true
  if ds.any (·.severity == .error) then throw "does not parse"
  match typeSource env treeSrc with
  | .error ds => throw s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => return (TypedSource.Coverage.check toks tu t.program).gaps.map (·.kind)

/-- The check passes on a tree of its own source, and finds what a tree of
another source of the same tokens' shape does not keep (#514): a
parenthesis typed as a call, a unary `+` as a `-`, a cast as a call, and
a typedef name written in a declaration, a member declaration, a typedef
declaration, a K&R parameter's declaration, an enumeration's underlying
type or a type name that the tree's types do not record, and one under
`_Atomic` (the specifier or the qualifier, in a declaration, a member, a
type name, or below a pointer made atomic) or an `_Atomic` without the
type it makes atomic, a typedef name of a type that a `mode` attribute
replaces or gives, and one of a sole `void` parameter (#518). -/
def coverageSound : TestCase :=
  { name := "#514: the coverage check finds a construct the tree does not keep", run := pure <| Id.run do
      -- (The second: a parameter's prototype, checked against the
      -- parameter's type, not the function's composite, from sqlite3.c.)
      let replaced := "typedef int A; typedef A B; void f(void (*x)(A));\nvoid f(void (*x)(B)) { }\n"
      for own in #["int f(int x) { return (x) + +x + (int)x; }\n", replaced,
                   "typedef int A; typedef A B, *C; typedef A B; void f(void) { typedef B L; }\n",
                   "typedef int T; _Atomic(T) a; _Atomic T b; T _Atomic const c, *_Atomic d;\n" ++
                   "struct s { _Atomic(T *) m; T _Atomic n; }; typedef _Atomic(T) AT; AT e;\n" ++
                   "int f(_Atomic T p) { _Atomic T x = p; return sizeof(_Atomic(T)) + x; }\n",
                   -- (Mode attributes that replace the type, wherever written,
                   -- or give it: their `modeBase` parts, or the type.)
                   "typedef int T; T x __attribute__((mode(QI))); struct s { T m __attribute__((mode(QI))); };\n" ++
                   "void f(T p __attribute__((mode(QI)))); T a __attribute__((mode(QI))), b;\n" ++
                   "T __attribute__((mode(HI))) y, z; T c __attribute__((mode(SI))); T (__attribute__((mode(QI))) *pp);\n" ++
                   "_Atomic T w __attribute__((mode(QI))); _Atomic(T __attribute__((mode(QI)))) w2;\n" ++
                   "int g(T q __attribute__((mode(QI)))) { return (T __attribute__((mode(HI))))q; }\n",
                   -- (A sole `void` parameter through a typedef name, and a
                   -- declaration of no declarator with `_Atomic`.)
                   "typedef void V; V *vp; _Atomic(int (*)(V)) ax; int (*fp)(V); int h(V) { return 0; }\n" ++
                   "struct t { int (*m)(V); }; int n = sizeof(int (*)(V)); _Atomic struct S { int i; };\n"] do
        match coverageGaps own own with
        | .error e => return some e
        | .ok gs => if !gs.isEmpty then return some s!"its own tree: {gs}"
      let cases := #[("int f(int x) { return (x); }\n", "int f(int x) { return f(x); }\n", "parentheses"),
                     ("int f(int x) { return +x; }\n", "int f(int x) { return -x; }\n", "unary +"),
                     ("int f(int x) { return (int)x; }\n", "int f(int x) { return f  (x); }\n", "cast"),
                     ("typedef int T; T   x;\n", "typedef int T; int x;\n", "typedef name 'T'"),
                     ("typedef int T; int n = sizeof(int (*)(T));\n",
                      "typedef int T; int n = sizeof(int (*)(int));\n", "typedef name 'T'"),
                     (replaced, "typedef int A; typedef A B; void f(void (*x)(A));\nvoid f(void (*x)(A)) { }\n",
                      "typedef name 'B'"),
                     ("typedef int A; typedef A B; struct s { B m; };\n",
                      "typedef int A; typedef A B; struct s { A m; };\n", "typedef name 'B'"),
                     ("typedef int A; typedef A   B;\n", "typedef int A; typedef int B;\n", "typedef name 'A'"),
                     ("typedef int T; int f(a) T   a; { return a; }\n",
                      "typedef int T; int f(a) int a; { return a; }\n", "typedef name 'T'"),
                     ("typedef unsigned char U; enum E : U { X };\n",
                      "typedef unsigned char U; enum E : unsigned char { X };\n", "typedef name 'U' in a type name"),
                     ("typedef int T; _Atomic(T) x;\n", "typedef int T; _Atomic(int) x;\n",
                      "typedef name 'T' in a type name"),
                     ("typedef int T; _Atomic T   x;\n", "typedef int T; _Atomic int x;\n",
                      "typedef name 'T' under _Atomic"),
                     ("typedef int T; T   * _Atomic x;\n", "typedef int T; int * _Atomic x;\n", "typedef name 'T'"),
                     ("typedef int T; struct s { T _Atomic m; };\n",
                      "typedef int T; struct s { int _Atomic m; };\n", "typedef name 'T' under _Atomic"),
                     ("typedef int T; int n = sizeof(_Atomic(T));\n",
                      "typedef int T; int n = sizeof(_Atomic(int));\n", "typedef name 'T' in a type name"),
                     ("_Atomic int x;\n", "const   int x;\n", "_Atomic"),
                     ("_Atomic(int) x;\n", "typeof (int) x;\n", "_Atomic (type name)"),
                     ("_Atomic struct S { int i; };\n", "const   struct S { int i; };\n", "_Atomic"),
                     ("typedef int T; T   _Atomic;\n", "typedef int T; int _Atomic;\n", "typedef name 'T' under _Atomic"),
                     -- (A mode replaces `a`'s type, not `b`'s; `SI` gives `c`'s.)
                     ("typedef int T; T   a __attribute__((mode(QI))), b;\n",
                      "typedef int T; int a __attribute__((mode(QI))), b;\n", "typedef name 'T'"),
                     ("typedef int T; T   c __attribute__((mode(SI)));\n",
                      "typedef int T; int c __attribute__((mode(SI)));\n", "typedef name 'T'"),
                     ("typedef int T; _Atomic(T   __attribute__((mode(QI)))) x;\n",
                      "typedef int T; _Atomic(int __attribute__((mode(QI)))) x;\n", "typedef name 'T' in a type name"),
                     ("typedef void V; int (*f)(V   );\n", "typedef void V; int (*f)(void);\n", "typedef name 'V'")]
      for (a, b, k) in cases do
        match coverageGaps a b (if (a.splitOn "enum E :").length > 1 then c23 else env) with
        | .error e => return some e
        | .ok gs => if !gs.contains k then return some s!"{a}: found {gs}, not {k}"
      return none }

/-- `t` with each written part `f` maps (dropped when `none`), of the
program and of each function body: a tree deliberately broken. -/
def mapParts (f : TypedSource.WrittenPart → Option TypedSource.WrittenPart) (t : TypedSource.Program) :
    TypedSource.Program :=
  let fn (d : TypedSource.FunctionDecl) : TypedSource.FunctionDecl :=
    { d with body := d.body.map fun b => { b with writtenParts := b.writtenParts.filterMap f } }
  { t with writtenParts := t.writtenParts.filterMap f, functions := t.functions.map fn,
           sharedFunctions := t.sharedFunctions.map fn }

/-- What the check finds on the tree of `src` that `f` breaks. -/
def brokenGaps (src : String) (f : TypedSource.Program → TypedSource.Program) : Except String (Array String) := do
  let d := env.dialect
  let (toks, _) := Syntax.lex d "<input>" src
  let (tu, ds) := Syntax.parse d toks true
  if ds.any (·.severity == .error) then throw "does not parse"
  match typeSource env src with
  | .error ds => throw s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => return (TypedSource.Coverage.check toks tu (f t.program)).gaps.map (·.kind)

/-- The written parts of the tree of `src`, of the program and of each
function body. -/
def partsOf (src : String) : Except String (Array TypedSource.WrittenPart) :=
  match typeSource env src with
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
  | .ok t => .ok (t.program.functions.foldl (fun acc d => acc ++ ((d.body.map (·.writtenParts)).getD #[]))
      t.program.writtenParts)

/-- The AST of `src`'s program as JSON, without the digests of the source
(`DeclProvenance.sha256`). -/
def astOf (src : String) : Except String String :=
  match elaborate env src with
  | .error _ => .error s!"{src}: does not elaborate"
  | .ok p =>
    let parts := (Ast.JsonCodec.encodeString p.program).splitOn "\"sha256\":\""
    .ok (parts.head! ++ String.join (parts.tail!.map fun x => (x.drop 64).toString))

/-- #524: each declaration's typedef names are kept at their places, a
redeclaration's too (`WrittenPart.declaredType`); the parentheses of every
declarator, with their spans (`WrittenPart.parens`); and every parameter
declaration with an identifier or an adjusted type, as written
(`WrittenPart.param`). Lowering drops them: the AST is the AST of the
program without them (spaces in their place, where the declarator's last
token is the same, the scope's start, `Ast.DeclLoc.scopeStart`). The check passes on the
frontend's own trees, and finds what a deliberately broken tree lacks: one
without those parts, with a parameter's part changed, or of a source of
the same tokens' shape without the construct; and a declarator's pointer
(with its qualifiers), array or function (with its parameter list's
length and `...`), or a declared identifier, that the tree's type or
entities do not have. The qualifiers of a parameter that the function type
drops, its adjusted type, and a declarator's assembler name (`text`), are
kept too. (#524 review: parenthesised K&R names, atomic pointers, the
`_Alignas` type name, a chain of `typeof`.) -/
def declaratorsKept : TestCase :=
  { name := "#524: typedef names of redeclarations, declarator parentheses and parameters are kept",
    run := pure <| Id.run do
      let issue := "typedef int T; typedef int U; void f(int (*)(T), int (*)(U));\nvoid f(int (*)(U), int (*)(T));\n"
      let objects := "typedef int T; typedef int U; extern T *p[2]; U *p[2];\nvoid g(void) { extern T *(*q)(U); extern U *(*q)(T); }\nextern U *(*q)(T);\n"
      let parens := "int (c)[2];\nint (*(d))(void);\n"
      let contexts := #[
        ("int (c)[2];\n", "declaration"),
        ("void f(int (x));\n", "parameter"),
        ("int n = sizeof(int (*)(void));\n", "type name"),
        ("int m = sizeof(void (*)(int (*)[2]));\n", "nested abstract declarator"),
        ("struct s { int (m); };\n", "member"),
        ("int k(p) int (p); { return p; }\n", "K&R parameter"),
        ("int (g)(void) { return 0; }\n", "function definition"),
        ("void b(void) { int (l) = 0; (void)l; }\n", "block scope"),
        ("void b(void) { (void)(int (*)[2])0; }\n", "cast")]
      let params := "typedef int T;\nvoid h(int x, int a[], int b[static 4], int fn(void), int *ptr, T t[3]);\n" ++
        "int n = sizeof(void (*)(int y, int [static 2], int (*)(int z)));\n" ++
        "int d(int a[], int g(void)) { return a[0] + g(); }\n"
      let asm := "int x asm(\"y\" \"z\"); int f(void) __asm__(\"g\");\n" ++
        "void h(void) { register int r asm(\"rbx\") = 1; (void)r; }\n"
      let quals := "void q(const int, int *const, int [const 2], volatile int v, int *restrict);\n" ++
        "int n = sizeof(void (*)(const int, int [restrict]));\n" ++
        -- (The qualifiers of a type of array or function type written as a
        -- typedef name or `typeof`, which the elements or the function type
        -- have.)
        "typedef int FT(void); typedef int A[2]; void g(const FT q, const A a, const __typeof__(int[3]) b);\n"
      -- The frontend's own trees.
      -- (A parenthesised K&R definition's name; atomic pointers, whose
      -- pointees' names are kept, #524 review.)
      let more := #["int (f)(x) int x; { return x; }\nint ((g))(y, z) int y; long z; { return y; }\n",
        "typedef int T, U; extern T * _Atomic p; extern U * _Atomic p;\n",
        "typedef int A[3]; typedef const int C; void f(A, C); void g(int, ...); void h(void);\n",
        "int n = sizeof(int const *) + sizeof(int *const *) + sizeof(void (*)(int, int));\n",
        "_Alignas(int *) int x;\n", "typedef void V; void v(V); void w(__typeof__(void));\n"]
      for own in #[issue, objects, parens, params, quals, asm] ++ more ++ contexts.map (·.1) do
        match coverageGaps own own with
        | .error e => return some s!"{own}: {e}"
        | .ok gs => if !gs.isEmpty then return some s!"{own}: its own tree: {gs}"
      -- The parts, with their spans: `(c)` is tokens 1-3; in `(*(d))`,
      -- the outer pair 1-6, the inner 3-5.
      match partsOf parens with
      | .error e => return some e
      | .ok ps =>
        let spans := ps.filterMap fun | .parens #[sp] => some (sp.first, sp.last) | _ => none
        if spans.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) != #[(1, 3), (9, 14), (11, 13)] then
          return some s!"declarator parentheses: {spans}"
      match partsOf params with
      | .error e => return some e
      | .ok ps =>
        let got := ps.filterMap fun
          | .param n q _ st _ _ => some (n.getD "-", (match q.ty with
              | .array .. => "array" | .function _ => "function" | .pointer _ => "pointer" | _ => "other"), st)
          | _ => none
        let want := #[("x", "other", false), ("a", "array", false), ("b", "array", true), ("fn", "function", false),
          ("ptr", "pointer", false), ("t", "array", false), ("y", "other", false), ("-", "array", true),
          ("-", "pointer", false), ("z", "other", false), ("a", "array", false), ("g", "function", false)]
        if got != want then return some s!"parameters: {got}"
      -- Lowering drops them: the AST is the program's without them.
      for (a, b) in #[("int (c)[2]; int ((e))[1], (*f)[2];\n", "int  c [2]; int   e  [1], (*f)[2];\n"),
                      ("void f(int x, int a[static 2]);\n", "void f(int  , int  [static 2]);\n"),
                      -- (The AST has the first declaration's names only.)
                      (issue, issue.replace "void f(int (*)(U), int (*)(T));" "void f(int (*)(T), int (*)(U));")] do
        match astOf a, astOf b with
        | .ok x, .ok y => if x != y then return some s!"{a}: the AST is not that of {b}"
        | .error e, _ | _, .error e => return some e
      -- A chain of types that share their parts (`__typeof__` of a function
      -- pointer as its result and its parameter) is typed in linear time
      -- (`Elab.writtenBelow`, #524 review).
      let chain := (List.range 40).foldl (init := "int (*f0)(int);\n") fun acc i =>
        acc ++ s!"__typeof__(f{i}) (*f{i + 1})(__typeof__(f{i}));\n"
      if let .error e := partsOf chain then return some s!"the chain of typeof: {e}"
      -- Broken trees.
      let drop (keep : TypedSource.WrittenPart → Bool) := mapParts fun p => if keep p then some p else none
      let noParens := drop fun | .parens _ => false | _ => true
      let noDeclared := drop fun | .declaredType .. => false | _ => true
      let noParams := drop fun | .param .. => false | _ => true
      let noDeclaredParams := drop fun | .declaredType .. | .param .. => false | _ => true
      let adjusted := mapParts fun
        | .param n (.mk (.array e _) _ w) a st l sp => some (.param n (.mk (.pointer e) {} w) a st l sp)
        | .param n (.mk (.function f) _ w) a st l sp => some (.param n (.mk (.pointer (.mk (.function f) {} none)) {} w) a st l sp)
        | p => some p
      let notStatic := mapParts fun | .param n q a _ l sp => some (.param n q a false l sp) | p => some p
      let renamed := mapParts fun | .param (some _) q a st l sp => some (.param (some "zz") q a st l sp) | p => some p
      let unqualified := mapParts fun | .param n q a st l sp => some (.param n q a.unqual st l sp) | p => some p
      let unadjusted := mapParts fun | .param n q _ st l sp => some (.param n q q st l sp) | p => some p
      let nonAtomic := mapParts fun
        | .param n q (.mk (.atomic p _ _) qs w) st l sp => some (.param n q (.mk p qs w) st l sp)
        | p => some p
      let atZero := mapParts fun | .declaredType q l _ => some (.declaredType q l (.ofPair 0 0)) | p => some p
      let otherText := mapParts fun | .text "asm" _ v l sp => some (.text "alias" 7 v l sp) | p => some p
      let noConsts (t : TypedSource.Program) : TypedSource.Program := { t with constExprs := #[] }
      let noGlobal (t : TypedSource.Program) : TypedSource.Program :=
        { t with globals := t.globals.filter (·.name != "p") }
      let mut broken : Array (String × (TypedSource.Program → TypedSource.Program) × String) :=
        contexts.map fun (src, _) => (src, noParens, "declarator parentheses")
      broken := broken ++ #[
        -- (A parameter's names are its `param` part's too.)
        (issue, noDeclaredParams, "typedef name 'U'"), (issue, noDeclaredParams, "typedef name 'T'"),
        (objects, noDeclared, "typedef name 'U'"), (objects, noDeclared, "typedef name 'T'"),
        ("void f(int x);\n", noParams, "parameter 'x'"),
        ("void f(int []);\n", noParams, "parameter declared as an array"),
        ("int n = sizeof(void (*)(int g(void)));\n", noParams, "parameter 'g' declared as a function"),
        ("int f(int a[]) { return a[0]; }\n", noParams, "parameter 'a' declared as an array"),
        ("void f(int a[]);\n", adjusted, "parameter 'a' declared as an array"),
        ("void f(int g(void));\n", adjusted, "parameter 'g' declared as a function"),
        ("void f(int a[static 2]);\n", notStatic, "parameter 'a' declared as an array with 'static'"),
        ("void f(int x);\n", renamed, "parameter 'x'"),
        ("void f(const int);\n", unqualified, "parameter, with its qualifiers"),
        ("void f(int *const);\n", unqualified, "parameter declared as a pointer, with its qualifiers"),
        ("void f(int a[const 2]);\n", unqualified, "parameter 'a' declared as an array, with its qualifiers"),
        ("int n = sizeof(void (*)(volatile int));\n", noParams, "parameter, with its qualifiers"),
        (asm, drop fun | .text "asm" .. => false | _ => true, "asm label"),
        -- (#524 review: an atomic pointer's pointee; the type the
        -- alignment's type name gives; the entity itself; a parameter
        -- declaration without an identifier, its adjustment, its own
        -- type's place; an assembler name's owner.)
        ("typedef int T, U; extern T * _Atomic p; extern U * _Atomic p;\n", noDeclared, "typedef name 'T'"),
        ("typedef int T, U; extern T * _Atomic p; extern U * _Atomic p;\n", noDeclared, "typedef name 'U'"),
        ("_Alignas(int *) int x;\n", noConsts, "type of a type name"),
        ("_Alignas(int *) int x;\n", noConsts, "_Alignas (type name)"),
        ("typedef int T; extern T *p;\n", noGlobal, "declared identifier 'p'"),
        ("typedef int A[3]; typedef const int C; void f(A, C);\n", noParams, "parameter"),
        -- (Without its part, a sole `typeof` parameter is taken as a sole
        -- `void` one: the function type has one parameter too many.)
        ("void f(__typeof__(int[2]));\n", noParams, "function declarator"),
        ("void f(int, __typeof__(int[2]));\n", noParams, "parameter"),
        ("void f(int [2]);\n", unadjusted, "parameter declared as an array"),
        ("void f(int a[_Atomic 2]);\n", nonAtomic, "parameter 'a' declared as an array"),
        ("typedef int T; extern T *p; extern T *p;\n", atZero, "typedef name 'T'"),
        ("int x asm(\"y\");\n", otherText, "asm label")]
      for (src, f, k) in broken do
        match brokenGaps src f with
        | .error e => return some s!"{src}: {e}"
        | .ok gs => if !gs.contains k then return some s!"{src}: found {gs}, not {k}"
      -- Trees of sources of the same tokens' shape without the construct.
      let cases := #[
        (issue, issue.replace "void f(int (*)(U), int (*)(T));" "void f(int (*)(U), int (*)(U));", "typedef name 'T'"),
        ("int *p;\n", "int  p;\n", "pointer declarator"),
        ("int a[2];\n", "int a   ;\n", "array declarator"),
        ("int f(void);\n", "int f      ;\n", "function declarator"),
        ("int n = sizeof(int *);\n", "int n = sizeof(int const);\n", "pointer declarator"),
        ("void f(void) { (void)(int *)0; }\n", "void f(void) { (void)(int const)0; }\n", "pointer declarator"),
        ("struct s { int *m; };\n", "struct s { int  m; };\n", "pointer declarator"),
        ("void f(int (*g)(void));\n", "void f(int (*g)      );\n", "function declarator"),
        ("int x;\n", "int  ;\n", "declared identifier 'x'"),
        ("struct s { int a; int m; };\n", "struct s { int a; int  ; };\n", "declared identifier 'm'"),
        ("void f(void) { int x; }\n", "void f(void) { int  ; }\n", "declared identifier 'x'"),
        -- (#524 review: the identifier itself, the parameter list's
        -- length and `...`, a pointer's qualifiers and the specifiers'.)
        ("int x;\n", "int y;\n", "declared identifier 'x'"),
        ("void f(void) { int x; }\n", "void f(void) { int y; }\n", "declared identifier 'x'"),
        ("typedef int x;\n", "typedef int y;\n", "declared identifier 'x'"),
        ("int f(x) int x; { return x; }\n", "int f(y) int y; { return y; }\n", "declared identifier 'x'"),
        ("void f(int);\n", "void f(int, int);\n", "function declarator"),
        ("void f(int);\n", "void f(int, ...);\n", "function declarator"),
        ("void f(int, ...);\n", "void f(int     );\n", "function declarator"),
        ("void f(void);\n", "void f(int );\n", "function declarator"),
        ("int n = sizeof(int const *);\n", "int n = sizeof(int *const);\n", "qualifiers of the declaration specifiers"),
        ("int n = sizeof(int *const *);\n", "int n = sizeof(int **const);\n", "pointer declarator"),
        ("const int *p;\n", "int *const p;\n", "qualifiers of the declaration specifiers")]
      for (a, b, k) in cases do
        match coverageGaps a b with
        | .error e => return some s!"{a}: {e}"
        | .ok gs => if !gs.contains k then return some s!"{a}: found {gs}, not {k}"
      return none }

/-- `j` with `f` applied to each of its objects, inner ones first. -/
partial def mapObjects (f : Array (String × Json) → Array (String × Json)) : Json → Json
  | .obj fs => .obj (f (fs.map fun (k, v) => (k, mapObjects f v)))
  | .arr xs => .arr (xs.map (mapObjects f))
  | j => j

/-- `j` with `f n` applied to each of its objects, inner ones first, `n`
counting the objects `f` changed before. -/
partial def mapObjectsCounted (f : Nat → Array (String × Json) → Option (Array (String × Json))) (j : Json) : Json :=
  (go j).run' 0
where
  go : Json → StateM Nat Json
    | .obj fs => do
      let fs ← fs.mapM fun (k, v) => return (k, ← go v)
      match f (← get) fs with
      | some fs' => modify (· + 1); return .obj fs'
      | none => return .obj fs
    | .arr xs => return .arr (← xs.mapM go)
    | j => return j

/-- The object `fs` with its member `k` set to `v`. -/
def setField (fs : Array (String × Json)) (k : String) (v : Json) : Array (String × Json) :=
  fs.map fun (k', v') => if k' == k then (k, v) else (k', v')

/-- `j` with `f` applied to the designators of each item and each
`__builtin_offsetof` node. -/
def mapDesignators (f : Array Json → Array Json) : Json → Json :=
  mapObjects fun fs => match field fs "designators" with
    | some (.arr ds) => setField fs "designators" (.arr (f ds))
    | _ => fs

/-- What the check finds on the tree of `src` (in the environment `e`)
whose JSON `f` changes: a tree deliberately broken, which decodes. -/
def brokenJsonGaps (src : String) (f : Json → Json) (e : Env := env) : Except String (Array String) := do
  let (toks, _) := Syntax.lex e.dialect "<input>" src
  let (tu, ds) := Syntax.parse e.dialect toks true
  if ds.any (·.severity == .error) then throw "does not parse"
  let t ← match typeSource e src with
    | .error ds => throw s!"diagnostics: {ds.toList.map (·.render)}"
    | .ok t => pure t
  let j ← match Json.parse (TypedSource.JsonCodec.encodeString t.program) with
    | .ok j => pure j
    | .error e => throw s!"the encoding is not JSON: {e}"
  match TypedSource.JsonCodec.decodeString (f j).render with
  | .error e => throw s!"the broken tree does not decode: {e.msg}"
  | .ok p => return (TypedSource.Coverage.check toks tu p).gaps.map (·.kind)

/-- The AST of `src`'s program in the environment `e`, as `astOf`. -/
def astOfIn (e : Env) (src : String) : Except String String :=
  match elaborate e src with
  | .error _ => .error s!"{src}: does not elaborate"
  | .ok p =>
    let parts := (Ast.JsonCodec.encodeString p.program).splitOn "\"sha256\":\""
    .ok (parts.head! ++ String.join (parts.tail!.map fun x => (x.drop 64).toString))

/-- #527: every designator of an initialiser (static, automatic, nested,
of a compound literal, of a compound literal as an initialiser) and of
`__builtin_offsetof` is kept with its own span, its kind and its member's
name; a written `else ;` is told from an omitted `else`; C23's `(void)`
from `()` (`WrittenPart.voidParam`); and `return g();` of a `void` `g`
from `g(); return;`. Lowering drops them: the AST is that of the program
without them. The check passes on the frontend's own trees, and finds
what a deliberately broken tree lacks (designators without their spans,
dropped, renamed or moved to another item; an item's initialiser moved
to another; an `else` dropped or added; the `voidParam` dropped; a
statement of another kind), and what the tree of a source of the same
tokens' shape without the construct lacks. -/
def designatorsKept : TestCase :=
  { name := "#527: designators with their spans, a written empty else and (void) are kept",
    run := pure <| Id.run do
      let decls := "struct S { int a, b; int c[3]; struct { int x, y; } in; };\n" ++
        "struct T { struct S s; int n; };\n"
      let statics := decls ++ "int x[4] = { [2] = 7 };\nstruct S s = { .b = 1, .c[1] = 2, .in.y = 3 };\n" ++
        "int r[10] = { [1 ... 3] = 4, [5] = 1, 9 };\n" ++
        "struct S arr[2] = { [1].c = { [0 ... 1] = 5 }, [0] = { .in = { .x = 1 } } };\n" ++
        "struct T t = { .s = { .c = { [2] = 1 }, .in.x = 2 }, .n = 3 };\n" ++
        "struct S *ps = &(struct S){ .b = 2, .c[0 ... 1] = 1 };\n" ++
        "unsigned long o = __builtin_offsetof(struct S, c[2]) + __builtin_offsetof(struct S, in.y);\n"
      let autos := decls ++ "int g;\nvoid f(int k) {\n  struct S l = { .a = k, .c = { [2] = k } };\n" ++
        "  struct S *p = &(struct S){ .b = 2, .in = { .y = k } };\n" ++
        "  struct S m = (struct S){ .c[1] = k, .a = 1 };\n" ++
        "  int q[6] = { [0 ... 2] = g++, [4] = k };\n" ++
        "  (void)l; (void)p; (void)m; (void)q;\n" ++
        "  if (k) g = 1; else ;\n  if (k) g = 2;\n  if (k) ; else if (g) ; else { }\n}\n"
      let voids := "void a(void); int (*fp)(void); int n = sizeof(int (*)(void)); void d(void) { }\n" ++
        "typedef void V; void v(V);\n"
      -- (Codex review: the split read of a member of a literal, and one
      -- under `__extension__`; a bound of the `--emit=c` output; `asm` and
      -- `#pragma` statements; null branches and bodies.)
      let split := "struct S { volatile int a, b; }; struct W { struct S i; }; struct O { struct S s; int c; };\n" ++
        "int f(int v) { struct O o = { .s = ((struct W){ { v, 2 } }).i, .s.a = 3 };\n" ++
        "  struct O p = { .s = __extension__ (struct S){ .a = v, .b = 2 }, .s.a = 3 }; return o.s.a + p.s.b; }\n"
      let bound := "int f(int n) {\n  unsigned long __vla_bound_0;\n  __vla_bound_0 = n;\n  int a[__vla_bound_0];\n" ++
        "  (a[0]) = 1;\n  return a[0];\n}\n"
      let misc := "int g; void f(int k) {\n#pragma GCC diagnostic push\n  __asm__ volatile (\"nop\");\n" ++
        "  __asm__ (\"\" : \"+r\" (k));\n  if (k) ; else g = 1;\n  while (k) ;\n  for (; k; k--) ;\n" ++
        "  for (k = 0; k < 2; ) k++;\n  switch (k) ;\n  do ; while (0);\n}\n"
      for (own, e) in #[(statics, env), (autos, env), (voids, env), (voids, c23),
                        ("void b(); void b(void); void c() { }\n", c23), (split, env), (split, c23),
                        (bound, env), (misc, env)] do
        match coverageGaps own own e with
        | .error err => return some s!"{own}: {err}"
        | .ok gs => if !gs.isEmpty then return some s!"{own}: its own tree: {gs}"
      -- Each designator with its span (the tokens from its `.` or `[`).
      match typedJson statics with
      | .error err => return some err
      | .ok j =>
        let got := (objects j).filterMap fun fs =>
          match field fs "designators" with
          | some (.arr ds) => if ds.isEmpty then none else
            some (ds.map fun d => match d with
              | .obj o => ((field o "kind").getD .null, spanOf o)
              | _ => (.null, none))
          | _ => none
        let firstOf := got.filterMap (·[0]?)
        -- (`int x[4] = { [2] = 7 };`: `[2]` is tokens 45-47 of the file.)
        if !firstOf.any (· == (.str "index", some (45, 47))) then return some s!"designators: {repr got}"
        if got.any (·.any (·.2.isNone)) then return some s!"a designator without a span: {repr got}"
      -- `else ;` and no `else`; `(void)` and C23's `()`.
      match typedJson "int g; void f(int k) { if (k) g = 1; else ; if (k) g = 2; }\n" with
      | .error err => return some err
      | .ok j =>
        let elses := (ofKind' j "ite").map (field · "e")
        if elses != #[some (.obj #[("kind", .str "null")]), some .null] then return some s!"else: {repr elses}"
      match typedJson "void g(void); void f(void) { return g(); }\n" with
      | .error err => return some err
      | .ok j =>
        let rets := (ofKind' j "ret").map fun fs => (field fs "e").map (· != .null)
        if rets != #[some true] then return some s!"return g(): {repr rets}"
      for (src, n) in #[("void f(void);\n", 1), ("void f();\n", 0)] do
        match typeSource c23 src with
        | .error _ => return some s!"{src}: does not type"
        | .ok t =>
          let k := (t.program.writtenParts.filter (· matches .voidParam ..)).size
          if k != n then return some s!"{src}: {k} voidParam parts"
      -- Lowering drops them.
      for (e, a, b) in #[(env, "int g; void f(int k) { if (k) g = 1; else ; }\n",
                                "int g; void f(int k) { if (k) g = 1;        }\n"),
                         (c23, "void f(void); void h(void) { }\n", "void f(    ); void h(    ) { }\n"),
                         -- (`return g();`, which lowering makes `{ g(); return; }`.)
                         (env, "void g(void); void f(void) { return g(); }\n",
                               "void g(void); void f(void) {       {g();return;} }\n")] do
        match astOfIn e a, astOfIn e b with
        | .ok x, .ok y => if x != y then return some s!"{a}: the AST is not that of {b}"
        | .error err, _ | _, .error err => return some err
      -- Broken trees.
      let zeroSpan : Json → Json := mapDesignators (·.map fun
        | .obj o => .obj (setField o "span" (.arr #[.num 0, .num 0]))
        | d => d)
      -- (Of an item: an offsetof node's index designators must have their
      -- expressions, which the decoder checks.)
      let dropLast : Json → Json := mapObjects fun fs => match field fs "designators", field fs "path" with
        | some (.arr ds), some _ => setField fs "designators" (.arr ds.pop)
        | _, _ => fs
      let renamed : Json → Json := mapDesignators (·.map fun
        | .obj o => if field o "kind" == some (.str "member") then .obj (setField o "name" (.str "b")) else .obj o
        | d => d)
      -- (The first item's designators moved to the second.)
      let moved : Json → Json := mapObjects fun fs => match field fs "items" with
        | some (.arr items) =>
          match (items[0]? : Option Json), (items[1]? : Option Json) with
          | some (Json.obj i0), some (Json.obj i1) =>
            match field i0 "designators", field i1 "designators" with
            | some d0, some d1 => setField fs "items"
                (.arr ((items.set! 0 (.obj (setField i0 "designators" d1))).set! 1 (.obj (setField i1 "designators" d0))))
            | _, _ => fs
          | _, _ => fs
        | _ => fs
      let noElse : Json → Json := mapObjects fun fs =>
        if field fs "kind" == some (.str "ite") then setField fs "e" .null else fs
      let anElse : Json → Json := mapObjects fun fs =>
        if field fs "kind" == some (.str "ite") && field fs "e" == some .null then
          setField fs "e" (.obj #[("kind", .str "null")]) else fs
      let ifs := "int g; void f(int k) { if (k) g = 1; else ; if (k) g = 2; }\n"
      -- (The first item's initialiser moved to the second; a statement's
      -- kind changed.)
      let movedInit : Json → Json := mapObjects fun fs => match field fs "items" with
        | some (.arr items) =>
          match (items[0]? : Option Json), (items[1]? : Option Json) with
          | some (Json.obj i0), some (Json.obj i1) =>
            match field i0 "init", field i1 "init" with
            | some x0, some x1 => setField fs "items"
                (.arr ((items.set! 0 (.obj (setField i0 "init" x1))).set! 1 (.obj (setField i1 "init" x0))))
            | _, _ => fs
          | _, _ => fs
        | _ => fs
      let rekind (a b : String) : Json → Json := mapObjects fun fs =>
        if field fs "kind" == some (.str a) && (field fs "span").isNone then setField fs "kind" (.str b) else fs
      let loops := "void g(void); void f(int k) { while (k) k--; g(); return g(); }\n"
      let broken : Array (String × (Json → Json) × String × Env) := #[
        (statics, zeroSpan, "index designator", env), (statics, zeroSpan, "member designator", env),
        (statics, zeroSpan, "range designator", env),
        (autos, zeroSpan, "index designator", env), (autos, zeroSpan, "member designator", env),
        (autos, zeroSpan, "range designator", env),
        (statics, dropLast, "index designator", env), (statics, dropLast, "member designator", env),
        (decls ++ "struct S s = { .a = 1 };\n", renamed, "member designator", env),
        (decls ++ "unsigned long o = __builtin_offsetof(struct S, a);\n", renamed, "member designator", env),
        (decls ++ "unsigned long o = __builtin_offsetof(struct S, c[1]);\n", zeroSpan, "index designator", env),
        ("int x[4] = { [1] = 1, 2 };\n", moved, "index designator", env),
        ("void f(void) { int x[4] = { [1] = 1, 2 }; (void)x; }\n", moved, "index designator", env),
        (ifs, noElse, "if statement with else", env), (ifs, anElse, "if statement without else", env),
        ("int x[2] = { 1, 2 };\n", movedInit, "initialiser of an item", env),
        (decls ++ "void f(int k) { struct S l = { .a = k, .b = 2 }; (void)l; }\n", movedInit,
         "initialiser of an item", env),
        (loops, rekind "while" "doWhile", "while statement", env),
        (loops, rekind "ret" "expr", "return statement", env),
        (loops, rekind "expr" "ret", "expression statement", env),
        -- (Codex review: no one copy of a list keeps all its designators,
        -- each of the two the read of a split literal holds keeping one;
        -- an item added to `{}`, a designator to a positional item; a
        -- null `else` made a `break`; a bound's statement made a `return`;
        -- an `asm` and a `#pragma` statement dropped.)
        (split, mapObjectsCounted (fun n fs =>
          if field fs "kind" == some (.str "list") && field fs "span" != some (.arr #[.num 0, .num 0]) then
            match field fs "items" with
            | some (.arr items) =>
              -- (The list of `(struct S){ .a = v, .b = 2 }`, of two items each
              -- with a member designator: erase the first's span in the even
              -- copies, the second's in the odd ones.)
              let k := n % 2
              match (items[k]? : Option Json) with
              | some (Json.obj it) =>
                match field it "designators" with
                | some (.arr #[Json.obj d]) =>
                  if field d "kind" == some (.str "member") && items.size == 2 then
                    some (setField fs "items" (.arr (items.set! k (.obj (setField it "designators"
                      (.arr #[.obj (setField d "span" (.arr #[.num 0, .num 0]))]))))))
                  else none
                | _ => none
              | _ => none
            | _ => none
          else none), "member designator", env),
        ("int x[1] = {};\n", mapObjects fun fs =>
          if field fs "kind" == some (.str "empty") then
            #[("kind", .str "list"), ("loc", (field fs "loc").getD .null), ("span", (field fs "span").getD .null),
              ("items", .arr #[.obj #[("designators", .arr #[]), ("path", .arr #[.obj #[("lo", .num 0), ("hi", .num 0)]]),
                ("init", .obj #[("kind", .str "none")]), ("span", .arr #[.num 0, .num 0])]])]
          else fs, "items of a braced initialiser", env),
        (decls ++ "struct S s = { 1 };\n", mapDesignators fun ds =>
          if ds.isEmpty then #[.obj #[("kind", .str "member"), ("name", .str "a"),
            ("loc", .arr #[.num 0, .num 1, .num 1, .num 0]), ("span", .arr #[.num 0, .num 0])]] else ds,
         "designators of an item", env),
        ("void f(int k) { while (k) if (k) k--; else ; }\n", mapObjects fun fs =>
          if field fs "kind" == some (.str "ite") && field fs "e" == some (.obj #[("kind", .str "null")]) then
            setField fs "e" (.obj #[("kind", .str "break")]) else fs, "else branch of an if statement", env),
        (bound, mapObjects fun fs =>
          if field fs "kind" == some (.str "vlaBound") then #[("kind", .str "ret"), ("e", (field fs "size").getD .null)]
          else fs, "expression statement", env),
        (misc, mapObjects fun fs =>
          if field fs "kind" == some (.str "asm") && (field fs "outputs" == some (.arr #[])) then
            #[("kind", .str "null")] else fs, "asm statement", env),
        (misc, mapObjects fun fs =>
          if field fs "kind" == some (.str "pragma") && (field fs "span").isNone then #[("kind", .str "null")] else fs,
         "pragma", env)]
      for (src, f, k, e) in broken do
        match brokenJsonGaps src f e with
        | .error err => return some s!"{src}: {err}"
        | .ok gs => if !gs.contains k then return some s!"{src}: found {gs}, not {k}"
      let noVoid := mapParts fun | .voidParam .. => none | p => some p
      -- (Codex review: a `voidParam` not of type `void`.)
      let notVoid := mapParts fun
        | .voidParam _ l sp => some (.voidParam (.ofType (.pointer (.ofType .void))) l sp)
        | p => some p
      match brokenGaps "void f(void);\n" notVoid with
      | .error err => return some err
      | .ok gs => if !gs.contains "sole void parameter" then return some s!"a voidParam of void *: found {gs}"
      -- (Without its part, `(V)` is taken as a parameter of a typedef name:
      -- one the function type does not have.)
      for (src, k) in #[("void f(void);\n", "sole void parameter"),
                        ("int n = sizeof(int (*)(void));\n", "sole void parameter"),
                        ("void d(void) { }\n", "sole void parameter"), ("typedef void V; void v(V);\n", "parameter")] do
        match brokenGaps src noVoid with
        | .error err => return some s!"{src}: {err}"
        | .ok gs => if !gs.contains k then return some s!"{src}: found {gs}, not {k}"
      -- Trees of sources of the same tokens' shape without the construct.
      let cases : Array (String × String × String × Env) := #[
        ("int a[3] = { [1] = 2 };\n", "int a[3] = { 1 , 1 , 2 };\n", "items of a braced initialiser", env),
        (decls ++ "struct S s = { .a = 1 };\n", decls ++ "struct S s = { .b = 1 };\n", "member designator", env),
        ("int a[4] = { [1 ... 2] = 3 };\n", "int a[4] = { [1] = 2 , 3 };\n", "items of a braced initialiser", env),
        ("int a[4] = { [1 ... 2] = 3 };\n", "int a[4] = { [1] = (3) };\n", "range designator", env),
        ("int a[4] = { [1] = (3) };\n", "int a[4] = { [1 ... 1] = 3 };\n", "index designator", env),
        (decls ++ "struct T t = { .s = { .a = 1 } };\n", decls ++ "struct T t = { .s = { .b = 1 } };\n",
         "member designator", env),
        (decls ++ "void f(void) { struct S *p = &(struct S){ .a = 1 }; (void)p; }\n",
         decls ++ "void f(void) { struct S *p = &(struct S){ .b = 1 }; (void)p; }\n", "member designator", env),
        (decls ++ "void f(void) { struct S m = (struct S){ .a = 1 }; (void)m; }\n",
         decls ++ "void f(void) { struct S m = (struct S){ .b = 1 }; (void)m; }\n", "member designator", env),
        (decls ++ "unsigned long o = __builtin_offsetof(struct S, in.x);\n",
         decls ++ "unsigned long o = __builtin_offsetof(struct S, in.y);\n", "member designator", env),
        ("void f(int x) { if (x) ; else ; }\n", "void f(int x) { if (x) ; ;    ; }\n", "if statement with else", env),
        ("void f(int x) { if (x) ; ;    ; }\n", "void f(int x) { if (x) ; else ; }\n", "if statement without else", env),
        ("void f(int x) { while (x) ; }\n", "void f(int x) { if    (x) ; }\n", "while statement", env),
        ("void f(int x) { switch (x) ; }\n", "void f(int x) { while  (x) ; }\n", "switch statement", env),
        ("void f(int x) { for (; x; ) ; }\n", "void f(int x) { for (x; ; ) ; }\n", "for statement", env),
        ("void f(void);\n", "void f(    );\n", "sole void parameter", c23),
        ("int (*f)(void);\n", "int (*f)(    );\n", "sole void parameter", c23),
        -- (Codex review: a `voidParam` inside C23's `()`; a step moved to
        -- the body; null bodies.)
        ("void f();\n", "void f(void);\n", "parameter list () (no void parameter)", c23),
        ("void f(int n) { for (; n; n++) ; }\n", "void f(int n) { for (; n; ) n++; }\n", "for statement", env),
        ("void f(int n) { while (n) ; }\n", "void f(int n) { while (n) n; }\n", "body of a while statement", env),
        ("void f(int n) { while (n) n; }\n", "void f(int n) { while (n) ; }\n", "body of a while statement", env)]
      for (a, b, k, e) in cases do
        match coverageGaps a b e with
        | .error err => return some s!"{a}: {err}"
        | .ok gs => if !gs.contains k then return some s!"{a}: found {gs}, not {k}"
      return none }

/-- The argument of GCC's `assume` attribute is kept, typed (#520), and
lowering drops it: the AST of each program is the AST of the program with
the argument replaced by `1` (padded, so that the positions after it are
the same), though the argument names an external object, takes the
address of an automatic object, declares objects (a statement
expression, a compound literal), redeclares an object with an alignment,
or has a label and a jump to it. (On a label or a declaration, where GCC
ignores the attribute with a warning, the elaboration tests and the staged
oracle check it.) -/
def assumeKept : TestCase :=
  -- (Without the digests of the source, `DeclProvenance.sha256`.)
  let ast (p : Ast.Program) : String :=
    let parts := (Ast.JsonCodec.encodeString p).splitOn "\"sha256\":\""
    parts.head! ++ String.join (parts.tail!.map fun x => (x.drop 64).toString)
  { name := "#520: the argument of assume is kept, and lowering drops it", run := pure <| Id.run do
      let cases := #[
        ("extern int g; int f(int x) { __attribute__((assume(g > 0))); return x; }\n", "g > 0"),
        ("int f(int x) { int y = 0; __attribute__((assume(&y != 0))); return x + y; }\n", "&y != 0"),
        ("int f(int x) { __attribute__((assume(({ int t = x; t; })))); return x; }\n", "({ int t = x; t; })"),
        ("int f(int x) { __attribute__((assume((int){x} > 0))); return x; }\n", "(int){x} > 0"),
        -- (A redeclaration in it adds no declaration and no alignment to
        -- the object, #520 review.)
        ("int g; int f(void) { __attribute__((assume(({ extern int g __attribute__((aligned(32))); g; })))); return g; }\n",
         "({ extern int g __attribute__((aligned(32))); g; })"),
        -- (A label and a jump in it.)
        ("int f(int x) { __attribute__((assume(({ goto L; L: x; })))); return x; }\n", "({ goto L; L: x; })")]
      for (a, arg) in cases do
        let b := a.replace arg ("1".pushn ' ' (arg.length - 1))
        match elaborate env a, elaborate env b with
        | .ok pa, .ok pb =>
          if ast pa.program != ast pb.program then
            return some s!"{a}: the AST is not that of {b}"
        | _, _ => return some s!"{a}: does not elaborate"
        match typedJson a with
        | .error e => return some s!"{a}: {e}"
        | .ok j =>
          if !(writtenPartsOf j).any (·.startsWith "attrExpr assume 0: ") then
            return some s!"{a}: kept {writtenPartsOf j}"
        match coverageGaps a a with
        | .error e => return some s!"{a}: {e}"
        | .ok gs => if !gs.isEmpty then return some s!"{a}: not kept {gs}"
      return none }

/-- The check matches typedef names by their place in the type (#521): it
passes on the trees of their own sources, and finds the name a tree of a
source with the same tokens' shape lost at one place while keeping it at
another, where matching the names as a set did not: under `_Atomic`, in a
prototype's parameters (two names swapped too), in arrays of function
pointers, below pointers, in `typeof`, `sizeof` and a cast, in a member, in
a typedef, in a K&R parameter's declaration, and in the operands of
`__builtin_types_compatible_p` and the associations of `_Generic`; and not
below a typedef name the tree has where the source has a declarator
(`sizeof (T *)` against a tree's `sizeof (P const)` for `typedef T *P`,
#521 review), while an object or function declared through both passes. -/
def coveragePositions : TestCase :=
  { name := "#521: the coverage check matches typedef names by position", run := pure <| Id.run do
      let pre := "typedef int T; typedef long U; typedef T *P; "
      -- (Each name lost is written `T  ` in the source the check reads, so
      -- that the identifiers after it are at the same positions in both.)
      let cases := #[
        ("_Atomic(T (*)(T  )) x;\n", "_Atomic(T (*)(int)) x;\n", "typedef name 'T'"),
        ("_Atomic(T   (*)(T)) x;\n", "_Atomic(int (*)(T)) x;\n", "typedef name 'T' in a type name"),
        ("void f(T, U);\n", "void f(U, T);\n", "typedef name 'T'"),
        ("void f(T   **, T);\n", "void f(int **, T);\n", "typedef name 'T'"),
        ("void f(T *a, T   b) { }\n", "void f(T *a, int b) { }\n", "typedef name 'T'"),
        ("T (*a[3])(T  );\n", "T (*a[3])(int);\n", "typedef name 'T'"),
        ("T *(*p)(T  );\n", "T *(*p)(int);\n", "typedef name 'T'"),
        ("T   *(*p)(T);\n", "int *(*p)(T);\n", "typedef name 'T'"),
        ("typeof(T (*)(T  )) x;\n", "typeof(T (*)(int)) x;\n", "typedef name 'T'"),
        ("int n = sizeof(T (*)(T  ));\n", "int n = sizeof(T (*)(int));\n", "typedef name 'T'"),
        ("void *p = (T   (*)(T))0;\n", "void *p = (int (*)(T))0;\n", "typedef name 'T' in a type name"),
        ("struct s { T (*m)(T  ); };\n", "struct s { T (*m)(int); };\n", "typedef name 'T'"),
        ("struct s { T a, *b; };\n", "struct s { U a, *b; };\n", "typedef name 'T'"),
        ("typedef T (*F)(T  );\n", "typedef T (*F)(int);\n", "typedef name 'T'"),
        ("int g(a, b) T *a; T   b; { return b; }\n", "int g(a, b) T *a; int b; { return b; }\n",
         "typedef name 'T'"),
        ("int c = __builtin_types_compatible_p(T, U);\n", "int c = __builtin_types_compatible_p(U, T);\n",
         "typedef name 'T' in a type name"),
        ("int g = _Generic(0, T: 1, U: 2);\n", "int g = _Generic(0, U: 1, T: 2);\n",
         "typedef name 'T' in a type name"),
        ("int n = sizeof(T *    );\n", "int n = sizeof(P const);\n", "typedef name 'T' in a type name"),
        ("int c = __builtin_types_compatible_p(T *    , int);\n",
         "int c = __builtin_types_compatible_p(P const, int);\n", "typedef name 'T' in a type name"),
        ("T *     x;\n", "P const x;\n", "typedef name 'T'"),
        ("T *     f(void);\n", "P const f(void);\n", "typedef name 'T'"),
        ("void f(T *    );\n", "void f(P const);\n", "typedef name 'T'"),
        ("struct s { T *     m; };\n", "struct s { P const m; };\n", "typedef name 'T'"),
        -- (A function declared twice: its type is composed from both.)
        ("void f(T); void f(T  );\n", "void f(T); void f(int);\n", "typedef name 'T'"),
        ("T   g(void); T g(void);\n", "int g(void); T g(void);\n", "typedef name 'T'")]
      -- (Declared through the typedef name and through its type.)
      for a in #["P x; T *x;\n", "T *x; P x;\n", "P f(void); T *f(void) { return 0; }\n",
                 "void f(P); void f(T *p) { }\n", "void f(int); void f(T);\n", "void f(T); void f(int);\n",
                 "T g(void); int g(void) { return 0; }\n"] do
        match coverageGaps (pre ++ a) (pre ++ a) with
        | .error e => return some s!"{a}: {e}"
        | .ok gs => if !gs.isEmpty then return some s!"{a}, its own tree: {gs}"
      for (a, b, k) in cases do
        match coverageGaps (pre ++ a) (pre ++ a) with
        | .error e => return some s!"{a}: {e}"
        | .ok gs => if !gs.isEmpty then return some s!"{a}, its own tree: {gs}"
        match coverageGaps (pre ++ a) (pre ++ b) with
        | .error e => return some s!"{a} against {b}: {e}"
        | .ok gs => if !gs.contains k then return some s!"{a} against {b}: found {gs}, not {k}"
      return none }

/-- The objects of `j` that `p` picks, each broken alone by `f` (the
others kept as they are, inner ones first): what the check finds on each
such tree of `src` (#530). -/
def eachBrokenJson (src : String) (e : Env) (p : Array (String × Json) → Bool)
    (f : Array (String × Json) → Array (String × Json)) : Except String (Array (Array String)) := do
  let j ← typedJson' src e
  let n := ((objects j).filter p).size
  if n == 0 then throw s!"{src}: no object to break"
  (Array.range n).mapM fun i =>
    brokenJsonGaps src (mapObjectsCounted (fun k fs => if p fs then some (if k == i then f fs else fs) else none)) e
where
  typedJson' (src : String) (e : Env) : Except String Json :=
    match typeSource e src with
    | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"
    | .ok t => Json.parse (TypedSource.JsonCodec.encodeString t.program)

/-- `j` with the span of the operand of `typeof` `i` (of the members
`typeofOperands`, in order) broken (#530). -/
partial def breakTypeofOperand (i : Nat) (j : Json) : Json := (go j).run' 0
where
  go : Json → StateM Nat Json
    | .obj fs => do
      let fs ← fs.mapM fun (k, v) => do
        if k == "typeofOperands" then
          match v with
          | .arr xs => return (k, .arr (← xs.mapM fun x => do
              let n ← get
              set (n + 1)
              match x with
              | .obj o => if n == i then return .obj (setField o "span" (.arr #[.num 0, .num 0])) else go x
              | _ => return x))
          | _ => return (k, ← go v)
        else return (k, ← go v)
      return .obj fs
    | .arr xs => return .arr (← xs.mapM go)
    | j => return j

/-- Each written part of `src`'s tree that `p` picks, dropped alone: what
the check finds on each such tree (#530). -/
def eachDroppedPart (src : String) (e : Env) (p : TypedSource.WrittenPart → Bool) :
    Except String (Array (Array String)) := do
  let t ← match typeSource e src with
    | .error ds => throw s!"diagnostics: {ds.toList.map (·.render)}"
    | .ok t => pure t.program
  let ps := (t.functions.foldl (fun acc d => acc ++ ((d.body.map (·.writtenParts)).getD #[])) t.writtenParts).filter p
  if ps.isEmpty then throw s!"{src}: no part to drop"
  let (toks, _) := Syntax.lex e.dialect "<input>" src
  let (tu, _) := Syntax.parse e.dialect toks true
  return ps.map fun q =>
    (TypedSource.Coverage.check toks tu (mapParts (fun x => if x == q then none else some x) t)).gaps.map (·.kind)

/-- #530: every construct PLAN.md *Staged elaboration* names has a node or
part of the tree with exactly its written span, and the coverage check
requires that node or part itself, not only what is inside it: the
initialiser item and its designator list (`InitItem.span`,
`designatorList`), the compound assignment (its node, with its operator),
the operand of `sizeof`, `__alignof__` and `typeof` (expression and type
name, `typeof_unqual` and `__typeof__` too: the type name's
`WrittenPart.typeName` at its span), the variable length array
declarator (`WrittenPart.vlaDeclarator`, in every declarator: objects,
typedefs, type names of casts, `sizeof` and compound literals,
parameters of prototypes and definitions, nested and multi-dimensional,
`[*]`, `static` and qualifiers in the brackets), the atomic builtin call
(its `builtinCall`, by name), the statement expression and the
parentheses (of expressions, declarators and type names). The check passes
on the frontend's own trees, and for each construct finds the tree with
just that construct's span broken, one occurrence at a time, and the tree
of a source of the same tokens' shape without the construct. The typedef
name of a declaration that declares nothing (`T;`) is kept (its
`typeName` at the declaration's span) and checked, not left out. -/
def namedSpansKept : TestCase :=
  { name := "#530: each named construct has its own span, and the check requires it", run := pure <| Id.run do
      let gnu23 : Env := { env with dialect := ⟨.c23, true⟩ }
      let zero : Json := .arr #[.num 0, .num 0]
      let isKind (k : String) (fs : Array (String × Json)) : Bool := field fs "kind" == some (.str k)
      let setSpan (fs : Array (String × Json)) : Array (String × Json) := setField fs "span" zero
      -- (The member `k` of the object, its span broken.)
      let setInner (k : String) (fs : Array (String × Json)) : Array (String × Json) :=
        match field fs k with
        | some (.obj o) => setField fs k (.obj (setSpan o))
        | _ => fs
      let desig := "struct S { int a, b; int c[3]; struct { int x; } in; };\n" ++
        "struct S t = { .b = 2, .in.x = 1, .c = { [1 ... 2] = 3 } };\n" ++
        "void f(int k) { struct S s = { .a = k, .c[1] = 2, 3 }; struct S *p = &(struct S){ .b = k };\n" ++
        "  int q[4] = { [2] = k, 1 }; (void)s; (void)p; (void)q; }\n"
      let compound := "int g; void f(int *p, _Atomic int a, int n) { int (*v)[n] = 0;\n" ++
        "  g += 1; g <<= 2; p -= 1; p += 2; a *= 2; g |= 1; v += 1; v -= 1; }\n"
      let sizeofs := "typedef int T; int g;\nunsigned long f(int n) { int v[n];\n" ++
        "  return sizeof g + sizeof (v) + sizeof(T) + sizeof(int[n]) + _Alignof(T) + __alignof__(int) +\n" ++
        "    __alignof__(g) + sizeof(int (*)[n]); }\n"
      let typeofs := "typedef const int T; int g; typeof(T) a; typeof_unqual(T) b; __typeof__(int) c;\n" ++
        "__typeof__(g) d; typeof_unqual(g) e;\nvoid f(int n) { int v[n]; int (*pv)[n] = &v; __typeof__(g) x; typeof(v) y;\n" ++
        "  typeof(*pv) w; __typeof__(T) z; (void)x; (void)y; (void)w; (void)z; }\n"
      let vlas := "void p1(int n, int a[n], int b[static n], int c[const n][n], int d[*], int (*e)[n]);\n" ++
        "void p2(int n, int a[n], int b[static 3][n], int (*e)[n], int c[restrict n]) {\n" ++
        "  int v[n]; int w[n][n + 1]; int (*q)[n] = 0; typedef int VT[n]; VT x;\n" ++
        "  unsigned long s = sizeof(int[n]) + sizeof(int (*)[n][2]);\n" ++
        "  int (*r)[n] = (int (*)[n])q; int (*cl)[n] = (int (*)[n]){ 0 };\n" ++
        "  void (*fp)(int m, int z[m]) = 0;\n" ++
        "  (void)a; (void)b; (void)e; (void)c; (void)v; (void)w; (void)x; (void)s; (void)r; (void)cl; (void)fp;\n}\n"
      let atomics := "int g; _Atomic int a;\nvoid f(void) { __atomic_load_n(&g, 0); (__atomic_store_n)(&g, 1, 0);\n" ++
        "  __atomic_add_fetch(&g, 1, 5); __sync_fetch_and_add(&g, 1); __c11_atomic_fetch_add(&a, 1, 5);\n" ++
        "  __atomic_thread_fence(5); __sync_synchronize(); int r; __atomic_load(&g, &r, 5); (void)r; }\n"
      let stmtExprs := "int f(int x) { return ({ int t = x; t + 1; }) + ({ x; }) + ({ ({ x; }); }); }\n"
      let parens := "int (a); int (*(b))[2];\nint f(int (c)) { int (d) = (c); return ((d)) + (a); }\n"
      let typeParens := "unsigned long n = sizeof(int (*)(void)) + sizeof(int (*)[2]);\nvoid *p = (int (*)(int))0;\n"
      let empty := "typedef int T; typedef T U; T; void f(void) { U; const T; }\nstruct s { int m; T; };\n"
      let shadow := "static int __atomic_load_n(int *p, int m) { return *p + m; }\nint g; int h(void) { return __atomic_load_n(&g, 0); }\n"
      -- The frontend's own trees.
      for (own, e) in #[(desig, env), (desig, gnu23), (compound, env), (sizeofs, env), (typeofs, c23),
                        (vlas, env), (vlas, c23), (atomics, env), (stmtExprs, env), (parens, env), (typeParens, env),
                        (empty, env), (shadow, env)] do
        match coverageGaps own own e with
        | .error err => return some s!"{own}: {err}"
        | .ok gs => if !gs.isEmpty then return some s!"{own}: its own tree: {gs}"
      -- (`T;` is checked, not left out.)
      let (toks, _) := Syntax.lex env.dialect "<input>" empty
      let (tu, _) := Syntax.parse env.dialect toks true
      match typeSource env empty with
      | .error _ => return some s!"{empty}: does not type"
      | .ok t =>
        let r := TypedSource.Coverage.check toks tu t.program
        if r.excluded.toList.any (·.1.startsWith "typedef name of a declaration") then
          return some s!"{empty}: left out {r.excluded.toList}"
      -- Each VLA declarator has its part, with its span: `a[n]`, `(*e)[n]`,
      -- `[n]`, each of `w[n][n + 1]` and `w[n]`, and `[*]`.
      match partsOf vlas with
      | .error err => return some err
      | .ok ps =>
        let vs := ps.filterMap fun | .vlaDeclarator b _ sp => some (b.isSome, sp.first, sp.last) | _ => none
        let (toks, _) := Syntax.lex env.dialect "<input>" vlas
        let text (f l : Nat) : String := " ".intercalate ((List.range (l + 1 - f)).map fun i =>
          (toks[f + i]?.map fun t => Syntax.Print.tokKind t.kind).getD "")
        let got := vs.map fun (b, f, l) => (b, text f l)
        for w in #[(true, "a [ n ]"), (true, "b [ static n ]"), (true, "c [ const n ]"), (false, "d [ * ]"),
                   (true, "c [ const n ] [ n ]"), (true, "b [ static 3 ] [ n ]"),
                   (true, "( * e ) [ n ]"), (true, "v [ n ]"), (true, "w [ n ]"), (true, "w [ n ] [ n + 1 ]"),
                   (true, "[ n ]"), (true, "( * ) [ n ]"), (true, "c [ restrict n ]"), (true, "VT [ n ]"),
                   (true, "z [ m ]")] do
          if !got.contains w then return some s!"no VLA declarator {w.2}: {got}"
        if got.any (·.2 == "b [ static 3 ]") then return some s!"a fixed array declarator kept as a VLA: {got}"
      -- Each construct's own span broken, one occurrence at a time.
      let isAtomicCall (fs : Array (String × Json)) : Bool :=
        isKind "builtinCall" fs && match field fs "name" with
          | some (.str n) => n.startsWith "__atomic_" || n.startsWith "__sync_" || n.startsWith "__c11_atomic_"
          | _ => false
      let jsonCases : Array (String × String × Env × (Array (String × Json) → Bool) ×
          (Array (String × Json) → Array (String × Json)) × String) := #[
        ("initialiser item", desig, env, (field · "path" |>.isSome), setSpan, "initialiser item"),
        ("designator list", desig, env, (field · "designatorList" |>.isSome),
          fun fs => setField fs "designatorList" zero, "designator list"),
        ("compound assignment (arithmetic)", compound, env, isKind "compoundAssign", setSpan, "compound assignment"),
        ("compound assignment (pointer)", compound, env, isKind "ptrCompoundAssign", setSpan, "compound assignment"),
        ("compound assignment (VLA pointer)", compound, env, isKind "vmPtrCompoundAssign", setSpan, "compound assignment"),
        ("compound assignment (atomic)", compound, env, isKind "atomicCompound", setSpan, "compound assignment"),
        ("operand of sizeof", sizeofs, env, isKind "sizeofExpr", setInner "operand", "operand of sizeof"),
        ("operand of sizeof (VLA)", sizeofs, env, isKind "vlaSizeofExpr", setInner "operand", "operand of sizeof"),
        ("operand of __alignof__", sizeofs, env, isKind "alignofExpr", setInner "operand", "operand of __alignof__"),
        ("operand of typeof (evaluated)", typeofs, c23, isKind "typeofOperand", setInner "operand", "operand of typeof"),
        ("atomic builtin call", atomics, env, isAtomicCall, setSpan, "atomic builtin call"),
        ("statement expression", stmtExprs, env, isKind "stmtExpr", setSpan, "statement expression"),
        ("parentheses (expression)", parens, env, isKind "paren", setSpan, "parentheses")]
      for (what, src, e, p, f, k) in jsonCases do
        match eachBrokenJson src e p f with
        | .error err => return some s!"{what}: {err}"
        | .ok gss =>
          for h : i in [0:gss.size] do
            if !gss[i].any (·.startsWith k) then return some s!"{what}: occurrence {i} broken: found {gss[i]}, not {k}"
      -- (The operands of `typeof` not evaluated: each one's span broken.)
      match (match typeSource c23 typeofs with
          | .ok t => Json.parse (TypedSource.JsonCodec.encodeString t.program)
          | .error _ => .error "does not type") with
      | .error err => return some s!"typeof operands: {err}"
      | .ok j =>
        let n := (objects j).foldl (fun n fs => match field fs "typeofOperands" with
          | some (.arr xs) => n + xs.size
          | _ => n) 0
        if n < 3 then return some s!"typeof operands: {n} kept"
        for i in [0:n] do
          match brokenJsonGaps typeofs (breakTypeofOperand i) c23 with
          | .error err => return some s!"typeof operands: {err}"
          | .ok gs => if !gs.contains "operand of typeof" then return some s!"typeof operand {i} broken: found {gs}"
      -- Each written part of a construct dropped, one at a time.
      let partCases : Array (String × String × Env × (TypedSource.WrittenPart → Bool) × String) := #[
        ("VLA declarator", vlas, env, (· matches .vlaDeclarator ..), "variable length array declarator"),
        ("VLA declarator (C23)", vlas, c23, (· matches .vlaDeclarator ..), "variable length array declarator"),
        ("type name of sizeof and _Alignof", sizeofs, env, (· matches .typeName none ..), "type name of"),
        ("type name of typeof", typeofs, c23, fun
          | .typeName none q _ _ => !(q.written == some "U")
          | _ => false, "type name of typeof"),
        ("declarator parentheses", parens, env, (· matches .parens ..), "declarator parentheses"),
        ("type name parentheses", typeParens, env, (· matches .parens ..), "declarator parentheses"),
        ("typedef name of a declaration that declares nothing", empty, env, (· matches .typeName none ..),
          "typedef name")]
      for (what, src, e, p, k) in partCases do
        match eachDroppedPart src e p with
        | .error err => return some s!"{what}: {err}"
        | .ok gss =>
          for h : i in [0:gss.size] do
            if !gss[i].any (·.startsWith k) then return some s!"{what}: part {i} dropped: found {gss[i]}, not {k}"
      -- A VLA declarator's part on an array declarator of fixed length.
      let fixed := "void f(int n) { int a[3]; int b[n]; (void)a; (void)b; }\n"
      let (toks, _) := Syntax.lex env.dialect "<input>" fixed
      match toks.findIdx? (·.kind == .ident "a"), typeSource env fixed with
      | some i, .ok t =>
        let (tu, _) := Syntax.parse env.dialect toks true
        let extra : TypedSource.WrittenPart := .vlaDeclarator none default (.ofPair i (i + 3))
        let fn (d : TypedSource.FunctionDecl) : TypedSource.FunctionDecl :=
          { d with body := d.body.map fun b => { b with writtenParts := b.writtenParts.push extra } }
        let gs := (TypedSource.Coverage.check toks tu
          { t.program with functions := t.program.functions.map fn }).gaps.map (·.kind)
        if !gs.contains "array declarator of fixed length" then return some s!"{fixed}: with a VLA part: {gs}"
      | _, _ => return some s!"{fixed}: does not type"
      -- Sources of the same tokens' shape without the construct.
      let shapes : Array (String × String × Env × String) := #[
        ("int g; void f(void) { g -= 1; }\n", "int g; void f(void) { g += 1; }\n", env, "compound assignment -="),
        ("int g; void f(void) { g += 1; }\n", "int g; void f(void) { g  = 1; }\n", env, "compound assignment +="),
        ("int g; void f(void) { g  = 1; }\n", "int g; void f(void) { g |= 1; }\n", env, "assignment"),
        -- (A VLA's size against a constant: the tree of the fixed array has
        -- no node of the identifier, nor the VLA declarator.)
        ("void f(int n) { int a[n]; (void)a; }\n", "void f(int n) { int a[3]; (void)a; }\n", env, "identifier"),
        ("void f(int n, int a[*]);\n", "void f(int n, int a[ ]);\n", env, "variable length array declarator"),
        ("int g; int f(void) { return ({ g; }); }\n", "int g; int f(void) { return  ( g  ); }\n", env,
          "statement expression"),
        ("int g; int f(void) { return __atomic_load_n(&g, 0); }\n",
         "int g; int f(void) { return __atomic_fetch_or(&g, 0, 5); }\n", env, "atomic builtin call '__atomic_load_n'"),
        ("typedef int T; void f(void) { T  ; }\n", "typedef int T; void f(void) { int; }\n", env, "typedef name 'T'"),
        ("int g; unsigned long n = sizeof (g);\n", "int g; unsigned long n = sizeof +g ;\n", env, "operand of sizeof")]
      for (a, b, e, k) in shapes do
        match coverageGaps a b e with
        | .error err => return some s!"{a}: {err}"
        | .ok gs => if !gs.any (·.startsWith k) then return some s!"{a} against the tree of {b}: found {gs}, not {k}"
      return none }

/-- #530 review: a cast to a pointer to a variable length array in the
initialiser of an object with static storage, whose type has the array
incomplete, passes; a declaration of an atomic builtin's name elsewhere
does not waive the check of a builtin's call (its name changed is a gap);
an enumeration constant is checked by its name, so that an array bound of
fixed length is not another constant's (`int a[k]` for `int a[n]`); each
operand of `sizeof` and `__alignof__` is its own node's (two swapped are a
gap); and the type name of `sizeof`, `_Alignof` and `typeof` is checked
against the type of its own `typeName` part. -/
def namedSpansReview : TestCase :=
  { name := "#530 review: static VLA casts, shadowed builtins, bound kinds, operands, type names", run := pure <| Id.run do
      let casts := "int a[4];\nint f(int n) {\n  static int (*p)[n] = (int (*)[n])a;\n" ++
        "  static int (*q)[2][n] = (int (*)[2][n])a;\n  static void *l = (int (*)[n][n])a;\n" ++
        "  return (p != 0) + (q != 0) + (l != 0);\n}\n"
      let shadow := "int g; int h(void) { int __atomic_load_n = 1; return __atomic_load_n; }\n" ++
        "int k(void) { return __atomic_load_n(&g, 0); }\n"
      let enums := "enum { k = 3 }; void f(int n) { int a[n]; (void)a; }\n"
      let sizeofs := "int a; long b; unsigned long n = sizeof a + sizeof b + __alignof__(a) + __alignof__(b);\n"
      let tnames := "typedef int T; unsigned long n = sizeof(T) + _Alignof(T); typeof(T) x;\n"
      for (own, e) in #[(casts, env), (shadow, env), (enums, env), (sizeofs, env), (tnames, c23)] do
        match coverageGaps own own e with
        | .error err => return some s!"{own}: {err}"
        | .ok gs => if !gs.isEmpty then return some s!"{own}: its own tree: {gs}"
      -- (The builtin's call renamed, with a variable of its name elsewhere.)
      let isLoad (fs : Array (String × Json)) : Bool :=
        field fs "kind" == some (.str "builtinCall") && field fs "name" == some (.str "__atomic_load_n")
      match eachBrokenJson shadow env isLoad (setField · "name" (.str "__atomic_fetch_add")) with
      | .error err => return some s!"shadowed builtin: {err}"
      | .ok gss =>
        if !gss.all (·.contains "atomic builtin call '__atomic_load_n'") then
          return some s!"shadowed builtin renamed: found {gss}"
      -- (Another constant for the size of a VLA.)
      match coverageGaps enums "enum { k = 3 }; void f(int n) { int a[k]; (void)a; }\n" with
      | .error err => return some s!"enum bound: {err}"
      | .ok gs => if !gs.contains "enumeration constant 'n'" then return some s!"enum bound: found {gs}"
      -- (Two operands swapped, the nodes kept.)
      for (k, what) in #[("sizeofExpr", "operand of sizeof"), ("alignofExpr", "operand of __alignof__")] do
        let some j := (match typeSource env sizeofs with
            | .ok t => (Json.parse (TypedSource.JsonCodec.encodeString t.program)).toOption
            | .error _ => none) | return some s!"{sizeofs}: does not type"
        let ops := ((objects j).filter (field · "kind" == some (.str k))).filterMap (field · "operand")
        if ops.size != 2 then return some s!"{k}: {ops.size} operands"
        let swap := mapObjectsCounted fun i fs =>
          if field fs "kind" == some (.str k) then some (setField fs "operand" ops[1 - i]!) else none
        match brokenJsonGaps sizeofs swap with
        | .error err => return some s!"{k}: {err}"
        | .ok gs => if !gs.contains what then return some s!"{k} operands swapped: found {gs}"
      -- (The type name part's type without its typedef name.)
      let (toks, _) := Syntax.lex c23.dialect "<input>" tnames
      let (tu, _) := Syntax.parse c23.dialect toks true
      match typeSource c23 tnames with
      | .error _ => return some s!"{tnames}: does not type"
      | .ok t =>
        let ps := t.program.writtenParts.filter (· matches .typeName none ..)
        if ps.size != 3 then return some s!"{tnames}: {ps.size} type name parts"
        for q in ps do
          let f (x : TypedSource.WrittenPart) : Option TypedSource.WrittenPart :=
            if x != q then some x else match x with
              | .typeName n (.mk ty qs _) pos sp => some (.typeName n (.mk ty qs none) pos sp)
              | x => some x
          let gs := (TypedSource.Coverage.check toks tu (mapParts f t.program)).gaps.map (·.kind)
          if !gs.any (·.startsWith "typedef name 'T'") then return some s!"{tnames}: type name part retyped: {gs}"
      return none }

/-- `elaborateFile` is typing then lowering, and its theorem holds. -/
example : @elaborateFile = fun env opts file => finishFile <$> typeFile env opts file :=
  funext fun env => funext fun opts => funext fun file => elaborateFile_eq env opts file

def suites : List (String × List TestCase) :=
  [("typed source tree", [parens, spans, sizeofOperands, constructs, typedefNames, roundTrip, ownFormat,
      lowers, noLoweringDiagnostics, staticOnePass, overriddenNotLowered, nestedVlaSizeof, callParens, atomicLoadSpans, targetFacts, staticInits,
      traversals, atomicSourceOperands, rmwOrderTmp, noLinkedRelations, designatedInits, vlaDeclarators, typeofOperands, typeofUnevaluated, typeofKept, offsetofNodes, expectFenv, builtinFloatFormat, stmtExprValuePlace, tempIds, namesPerOwner, namesPerOwnerOccurrence, staticTemps, genericSelections, blockTypedefs, selfReadingInits, builtinCalls, nanPayloads, atomicCompounds, atomicAccesses, atomicBuiltins,
      sourceOnlyStorage, nestedBuiltinArgs, splitRangeOnce, declarations, sharedDeclarations, droppedScopes,
      localsChecked, staticRangeBounds, treeGlobalInitNull, unmadeKindsRoundTrip, embedderRoundTrip, staticPointerRequired, initObjectTempsRefused,
      writtenInits, writtenStatic, writtenFlex, writtenBraces, flexReplay, resolveOrder, erasedVMMarker,
      constExprRepro, constExprSites, constExprRefs, constexprSpan, unevaluatedBoundsRepro,
      unevaluatedBoundsCast, stringInitsWritten, keptNotDecisive, stringInitTraversal,
      prototypeBounds, callbackBoundParams, prototypeRefsRefused, alignasTypes, foldedBuiltinArgs, foldedValues, constexprRead, plusExtension, attrArgs,
      foldedArgsNotDecisive, foldedTraversal, prototypeParams, mallocWrappers, nestedFoldedOnce,
      compoundTypeNameStrings, foldedArgsNonEmpty, droppedWeakKept, issue514Items, textsKept, foldedKept,
      typeNameParens, atomicBases, coverageSound, coveragePositions, assumeKept, declaratorsKept, designatorsKept, namedSpansKept, namedSpansReview,
      atomicCompoundOperands, compoundOperandRefused, sameExprExact] ++ bitsBuiltins)]

end LeanCFrontendTests.TypedSourceTests
