/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for declaration provenance (#194; `docs/AST.md`, *Declaration
provenance*): on every declaration of an object or function, whether the
identifier's expansion site is in system-header context, how that was
decided, and the SHA-256 of the physical file read there. Also SHA-256's
known answers (FIPS 180-4's examples and the lengths around the padding's
block boundaries, checked against Python's `hashlib`), and the JSON round
trip.
-/

namespace LeanCFrontendTests.ProvenanceTests

open LeanCFrontend LeanCFrontend.Ast

def sha (s : String) : String := Sha256.hexDigest s.toUTF8

def as (n : Nat) : String := String.ofList (List.replicate n 'a')

def knownAnswers : List TestCase :=
  [checkEq "SHA-256 of the empty message" (sha "")
     "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
   checkEq "SHA-256 of abc" (sha "abc")
     "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
   checkEq "SHA-256 of FIPS 180-4's two-block example"
     (sha "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
   checkEq "SHA-256 around the block boundaries"
     ([55, 56, 63, 64, 65, 119, 120].map fun n => sha (as n))
     ["9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
      "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
      "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
      "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
      "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
      "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb",
      "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"],
   checkEq "SHA-256 of a million a" (sha (as 1000000))
     "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
   checkEq "SHA-256 of every byte value, three times"
     (Sha256.hexDigest (ByteArray.mk ((Array.range 768).map (·.toUInt8))))
     "f3a25aa93aa2fbba28d79260535bbd6a5eb0fc1c24a8b0f04e12b484c1dfe363"]

/-! ## The built-in preprocessor -/

def userHeader : String := "int before_pragma;\n#pragma GCC system_header\nint after_pragma;\n"
def sysHeader : String :=
  "#define SYSDECL(x) int x\n#define SYSOBJ int sys_spelled\nint in_sys;\nint UNAME;\n#include \"sib.h\"\n"
def sibHeader : String := "int in_sib;\n"
def incHeader : String := "int in_inc;\n"

def mainSource : String :=
  "#define UNAME user_spelled\n" ++
  "#include \"u.h\"\n#include <s.h>\n#include <i.h>\n" ++
  "SYSDECL(from_sys_macro);\nSYSOBJ;\nint main_obj;\n" ++
  "void f(void) { extern int block_ext; }\n" ++
  "#line 50 \"elsewhere.h\"\nint after_line;\n" ++
  "# 1 \"marked.h\" 3\nint after_marker;\n"

/-- `-I /inc` and the system directory `/sys`, with the headers above. -/
def env : Env :=
  (Env.x86_64LinuxGlibc #["/sys"] #["/inc"])
    |>.addTextFile "/inc/u.h" userHeader |>.addTextFile "/sys/s.h" sysHeader
    |>.addTextFile "/sys/sib.h" sibHeader |>.addTextFile "/inc/i.h" incHeader

def declsOf (p : Program) (n : String) : Array DeclLoc :=
  match p.globals.find? (·.name == n) with
  | some g => g.declLocs
  | none => ((p.functions.find? (·.name == n)).map (·.declLocs)).getD #[]

/-- `src` elaborates in `e` as the main file `file`, and `test` holds of its
program. -/
def onBytes (name : String) (e : Env) (src : String) (file : String) (test : Program → Option String) :
    TestCase :=
  { name, run := pure <| match elaborateBytes e src.toUTF8 file with
      | .ok r => test r.program
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}" }

/-- Each name's declarations have the provenance `(system, file)`, `file`'s
text giving the hash, and the origin `include`. -/
def expectAll (p : Program) (cases : List (String × Bool × String)) : Option String :=
  cases.findSome? fun (n, sys, text) =>
    let ds := declsOf p n
    let want : DeclProvenance := { system := sys, origin := .include, sha256 := some (sha text) }
    if ds.isEmpty then some s!"{n}: no declaration"
    else if ds.all (·.provenance == some want) then none
    else some s!"{n}: expected {repr want}, got {repr (ds.map (·.provenance))}"

def builtIn : List TestCase :=
  [onBytes "the system context and the file of each declaration's expansion site" env mainSource
     "main.c" fun p => expectAll p
       [("before_pragma", false, userHeader), ("after_pragma", true, userHeader),
        ("in_sys", true, sysHeader), ("user_spelled", true, sysHeader), ("in_sib", true, sibHeader),
        ("in_inc", false, incHeader), ("from_sys_macro", false, mainSource),
        ("sys_spelled", false, mainSource), ("main_obj", false, mainSource),
        ("block_ext", false, mainSource), ("f", false, mainSource),
        ("after_line", false, mainSource), ("after_marker", true, mainSource)],
   onBytes "the presumed position stays that of the identifier" env mainSource "main.c" fun p =>
     let at_ (n : String) := (declsOf p n).toList.map fun d => (d.loc.file, d.loc.line)
     if at_ "after_line" != [("elsewhere.h", 50)] then some s!"after_line: {at_ "after_line"}"
     else if at_ "after_marker" != [("marked.h", 1)] then some s!"after_marker: {at_ "after_marker"}"
     else if at_ "user_spelled" != [("/sys/s.h", 4)] then some s!"user_spelled: {at_ "user_spelled"}"
     else if at_ "from_sys_macro" != [("main.c", 5)] then some s!"from_sys_macro: {at_ "from_sys_macro"}"
     else none,
   onBytes "a token of a system header's macro keeps its own flag" env mainSource "main.c" fun _ =>
     -- The identifier `sys_spelled` is spelled in `/sys/s.h` but expanded in
     -- `main.c`: its token is in a system header, its expansion site is not
     -- (checked above).
     let r := InternalCpp.runPure env "main.c" mainSource.toUTF8 (track := true)
     let (toks, _, _) := lexPreprocessed Dialect.default "main.c" r.text r.provenance
     match toks.find? (·.kind == .ident "sys_spelled") with
     | some t => if t.sysHeader then none else some "the token is not flagged"
     | none => some "no token",
   onBytes "the standard input has no hash" env "int x;\n" "-" fun p =>
     if (declsOf p "x").toList.map (·.provenance) == [some { system := false, origin := .include }]
     then none else some s!"{repr ((declsOf p "x").map (·.provenance))}",
   -- A file named `<stdin>`, included from the standard input, has its own
   -- bytes; the standard input has none.
   onBytes "a file named like the standard input has its own hash"
     (env.addTextFile "<stdin>" "int y;\n") "int x;\n#include \"<stdin>\"\n" "-" fun p =>
       if (declsOf p "x").toList.map (·.provenance) != [some { system := false, origin := .include }] then
         some s!"x: {repr ((declsOf p "x").map (·.provenance))}"
       else expectAll p [("y", false, "int y;\n")],
   -- The main file's buffer is not a file of the same name.
   onBytes "the main buffer and a file of its name have their own hashes"
     (env.addTextFile "main.c" "int z;\n") "int x;\n#include \"main.c\"\n" "main.c" fun p =>
       expectAll p [("x", false, "int x;\n#include \"main.c\"\n"), ("z", false, "int z;\n")],
   -- A function-like macro's name not followed by `(`: the lookahead reads
   -- past it, here into a header or past a pragma, before it is written.
   onBytes "the site is taken before the lookahead past a function-like macro's name"
     (env.addTextFile "/inc/semi.h" ";\n" |>.addTextFile "/inc/la.h"
       "#define nm(x) x\nint nm\n#pragma GCC system_header\n;\nint later;\n")
     "#define name(x) x\nint name\n#include \"semi.h\"\n#include \"la.h\"\n" "main.c" fun p =>
       expectAll p [("name", false, "#define name(x) x\nint name\n#include \"semi.h\"\n#include \"la.h\"\n"),
         ("nm", false, "#define nm(x) x\nint nm\n#pragma GCC system_header\n;\nint later;\n"),
         ("later", true, "#define nm(x) x\nint nm\n#pragma GCC system_header\n;\nint later;\n")],
   -- The declarations of names that share a symbol through `__asm__`.
   onBytes "the names that share a symbol have provenance" env
     "int g(void) __asm__(\"f\");\nint f(void) { return 1; }\nextern int a __asm__(\"b\");\nint b;\n"
     "main.c" fun p =>
       let ds := p.sharedGlobals.flatMap (·.declLocs) ++ p.sharedFunctions.flatMap (·.declLocs)
       if p.sharedGlobals.isEmpty || p.sharedFunctions.isEmpty then some "nothing shares a symbol"
       else if ds.all (·.provenance.isSome) && !ds.isEmpty then none
       else some "a shared name's declaration without provenance",
   onBytes "every declaration has a provenance, an implicit one too"
     { env with permissive := true }
     "int g(void);\nint g(void) { return h(); }\nstatic int s;\nextern int s;\n" "main.c" fun p =>
       let ds := p.globals.flatMap (·.declLocs) ++ p.functions.flatMap (·.declLocs)
       if !ds.any (·.implicit) then some "no implicit declaration"
       else if ds.all (·.provenance.isSome) then none
       else some "a declaration without provenance",
   onBytes "an identifier spelled with a line splice keeps its file" env "int sp\\\nlit;\n" "main.c" fun p =>
     expectAll p [("split", false, "int sp\\\nlit;\n")]]

/-! ## Line markers -/

/-- The provenance of `n`'s declarations in preprocessed `text`, lexed
without the built-in preprocessor's record (as the external route's). -/
def markerProvenance (text n : String) : List (Option DeclProvenance) :=
  let (toks, _) := Syntax.lex Dialect.default "m.c" text
  let (tu, _) := Syntax.parse Dialect.default toks
  let (p, _) := Elab.elaborate {} (Syntax.systemFiles toks) tu (declSource toks none)
  (declsOf p n).toList.map (·.provenance)

def markers : List TestCase :=
  let text := "# 1 \"m.c\"\n# 1 \"same.h\" 1 3\nint a;\n# 10 \"same.h\"\nint b;\n# 20 \"same.h\" 3\nint c;\n"
  let pv (sys : Bool) : List (Option DeclProvenance) := [some { system := sys, origin := .marker }]
  [checkEq "the governing line marker's flag" (["a", "b", "c"].map (markerProvenance text))
     [pv true, pv false, pv true]]

/-! ## JSON -/

def jsonTests : List TestCase :=
  let round (name : String) (test : Program → Program → String → Option String) : TestCase :=
    onBytes name env mainSource "main.c" fun p =>
      let text := Ast.JsonCodec.encodeString p
      match Ast.JsonCodec.decodeString text with
      | .ok q => test p q text
      | .error e => some s!"decoding failed: {e.msg}"
  let refuses (name old new frag : String) : TestCase :=
    onBytes name env mainSource "main.c" fun p =>
      let text := Ast.JsonCodec.encodeString p
      if (text.splitOn old).length < 2 then some s!"'{old}' not in the encoding" else
      match Ast.JsonCodec.decodeString (text.replace old new) with
      | .ok _ => some "accepted"
      | .error e => if (e.msg.splitOn frag).length > 1 then none else some s!"wrong error: {e.msg}"
  let h := sha mainSource
  [round "JSON round-trips provenance" fun p q text =>
     if q != p then some "decode (encode p) ≠ p"
     else if (text.splitOn s!"\"provenance\":\{\"system\":false,\"origin\":\"include\",\"sha256\":\"{h}\"}").length < 2
     then some "the encoding lacks the main file's provenance"
     else if (declsOf q "after_pragma").all (·.provenance.map (·.system) == some true) then none
     else some "after_pragma's system context is lost",
   { name := "a document without provenance decodes to declarations without it", run := pure <|
       match elaborateBytes env mainSource.toUTF8 "main.c" with
       | .error _ => some "not elaborated"
       | .ok r =>
         let stripped := r.program.globals.map fun g => { g with declLocs := g.declLocs.map ({ · with provenance := none }) }
         let p := { r.program with globals := stripped }
         let text := Ast.JsonCodec.encodeString p
         match Ast.JsonCodec.decodeString text with
         | .ok q => if q == p then none else some "differs"
         | .error e => some e.msg },
   refuses "a malformed hash is refused" s!"\"sha256\":\"{h}\"" "\"sha256\":\"ABC\"" "64 lower-case",
   refuses "a hash from line markers is refused" s!"\"origin\":\"include\",\"sha256\":\"{h}\""
     s!"\"origin\":\"marker\",\"sha256\":\"{h}\"" "no file hash",
   refuses "an unknown origin is refused" "\"origin\":\"include\"" "\"origin\":\"guess\"" "provenance origin"]

/-! ## Both preprocessors, from the disk -/

def withTmpDir (f : System.FilePath → IO (Option String)) : IO (Option String) := do
  let d ← IO.FS.createTempDir
  try f d finally IO.FS.removeDirAll d

/-- With each preprocessor, `elaborateFile` on a file with a `-I` header
using `#pragma GCC system_header` and a host system header: the system
contexts agree, the built-in route hashes the files, and the external one
records that its context came from line markers. -/
def bothRoutes : TestCase :=
  { name := "both preprocessors give the same system contexts", run := withTmpDir fun dir => do
      IO.FS.createDirAll (dir / "inc")
      IO.FS.writeFile (dir / "inc" / "u.h") userHeader
      let src := "#include \"u.h\"\n#include <string.h>\n#define D(x) int x\nD(from_macro);\nint main(void) { return 0; }\n"
      IO.FS.writeFile (dir / "m.c") src
      let mut results := #[]
      for cpp in [CppMode.internal, CppMode.external] do
        let opts : Options := { cpp, includeDirs := #[(dir / "inc").toString] }
        let .ok checked ← ExternalCpp.probeChecked opts | return some "probe failed"
        let (ds, p?) ← elaborateFile checked opts (dir / "m.c").toString
        let some p := p? | return some s!"{repr cpp}: {ds.toList.map (·.render)}"
        results := results.push p
      let names := ["before_pragma", "after_pragma", "strlen", "from_macro", "main"]
      let sysOf (p : Program) (n : String) := (declsOf p n).toList.map (·.provenance.map (·.system))
      let (pi, pe) := (results[0]!, results[1]!)
      for n in names do
        if sysOf pi n != sysOf pe n then return some s!"{n}: {sysOf pi n} against {sysOf pe n}"
      let want := [some false, some true, some true, some false, some false]
      if names.map (fun n => ((sysOf pi n).head?).join) != want then
        return some s!"system contexts: {names.map (sysOf pi)}"
      let pe' := pe.functions.flatMap (·.declLocs) ++ pe.globals.flatMap (·.declLocs)
      if !pe'.all (fun d => d.provenance.map (fun v => v.origin == .marker && v.sha256.isNone) == some true) then
        return some "the external route's provenance is not from markers"
      let uh := Sha256.hexDigest (← IO.FS.readBinFile (dir / "inc" / "u.h"))
      if (declsOf pi "before_pragma").toList.map (·.provenance.bind (·.sha256)) != [some uh] then
        return some "the header's hash"
      return none }

/-! ## Speculative typing -/

/-- The digests computed while an initialiser is typed to find the length
of an array of aggregates (`Elab.initArrayLength`), which then discards
what it typed, are kept (#305 review): the file of the declaration in it
is hashed once, though the initialiser is typed twice. The provenance
function counts its hashes in the digests, under the source 1000 (each
miss of the source 1 adds one). -/
def speculativeDigests : TestCase :=
  let src := "void f(void) { int x[][2] = { 1, ({ static int s; 2; }), 3 }; }\n"
  let (toks, _) := Syntax.lex Dialect.default "t.c" src
  let (tu, _) := Syntax.parse Dialect.default toks
  let counting : Elab.ProvenanceOf := fun m _ =>
    let m := if m.contains 1 then m else
      let n := ((m.getD 1000 none).bind String.toNat?).getD 0
      (m.insert 1 none).insert 1000 (some (toString (n + 1)))
    ({ system := false, origin := .marker }, m)
  let hashes (st : Elab.State) : Option String := st.declScopes.digests.getD 1000 none
  let row : QualType := .ofType (.array (Elab.intType .int) (.fixed 2))
  let init? : Option Syntax.Initializer := match (tu.decls[0]? : Option Syntax.ExternalDecl) with
    | some (.func f) => match f.body with
      | .compound _ items => match (items[0]? : Option Syntax.BlockItem) with
        | some (.decl (.mk _ _ ds)) => match (ds[0]? : Option Syntax.InitDeclarator) with
          | some (.mk _ _ _ _ _ i) => i
          | none => none
        | _ => none
      | _ => none
    | _ => none
  let st : Elab.State :=
    { Elab.initState {} {} with
      declScopes := { source := { tokens := toks, provenance? := some counting } },
      fn := some { name := "f", ret := Elab.intType .int, variadic := false, blocks := #[#[]],
                   scopeIds := #[1], nextScope := 2, index := 0 } }
  let run : Elab.ElabM (Option Nat × Option String) := do
    let some init := init? | return (none, none)
    Elab.withScope .block do
      let n ← Elab.initArrayLength row init
      let afterLength := hashes (← get)
      let _ ← Elab.elabInitializer (.ofType (.array row (.fixed (n.getD 0)))) init
      return (n, afterLength)
  { name := "speculative typing keeps the digests it computed (#305 review)", run := pure <|
      match run.run st with
      | .ok (n, afterLength) s =>
        if n == some 2 && afterLength == some "1" && hashes s == some "1" then none
        else some s!"length {n}, hashes after it {afterLength}, at the end {hashes s}, init {init?.isSome}"
      | .error _ s => some s!"typing failed: {s.diags.toList.map (·.render)}" }

def suites : List (String × List TestCase) :=
  [("declaration provenance", knownAnswers ++ builtIn ++ markers ++ jsonTests ++ [bothRoutes, speculativeDigests])]

end LeanCFrontendTests.ProvenanceTests
