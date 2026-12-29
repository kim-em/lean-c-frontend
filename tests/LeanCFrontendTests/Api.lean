/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for the library entry points (`LeanCFrontend.elaborate`,
`elaborateIO`, `Env`; issue #38) and for elaboration profiles (#40):

* the pure entry point on self-contained text and on headers held in the
  environment, its diagnostics, and the environment's JSON form;
* `Env.probe` and `elaborateIO`, whose returned environment reproduces the
  result with the pure entry point;
* the probe's runner (`ExternalCpp.ProbeRunner`): recording, replaying
  without a process, and the target checked on what it returns;
* the profile's diagnostics and macros through the pure entry point;
* the completeness of the profile on the corpus: for each program of
  `tests/elab/ok`, `tests/emitc/progs` and `tests/profile/fail`, and each feature class that its
  elaborated program contains (found by `featuresIn`, a scan of the AST
  independent of the elaborator's checks), the profile rejecting that class
  rejects the program.
-/

namespace LeanCFrontendTests.ApiTests

open LeanCFrontend LeanCFrontend.Ast

/-- The diagnostic identifiers of a result. -/
def ids (r : Except (Array Diagnostic) Elaborated) : List String :=
  match r with
  | .ok e => e.diagnostics.toList.map (·.id)
  | .error ds => ds.toList.map (·.id)

/-- A pure environment for x86-64 with the given files. -/
def envWith (files : List (String × String)) (sys : Array String := #["/sys"])
    (user : Array String := #[]) : Env :=
  files.foldl (fun e (p, t) => e.addTextFile p t) (Env.x86_64LinuxGlibc sys user)

/-- `src` elaborates in `env` without errors, and `test` holds of the
result. -/
def elabOk (name : String) (env : Env) (src : String) (test : Elaborated → Bool := fun _ => true)
    (file := "<input>") : TestCase :=
  { name, run := pure <|
      match elaborate env src file with
      | .ok e => if test e then none else some "the result is not as expected"
      | .error ds => some s!"diagnostics: {ds.toList.map (·.render)}" }

/-- `src` fails in `env` with the diagnostic `id`. -/
def elabFails (name : String) (env : Env) (src id : String) : TestCase :=
  { name, run := pure <|
      match elaborate env src with
      | .ok _ => some s!"elaborated; expected [{id}]"
      | .error ds => if ds.any (·.id == id) then none else some s!"expected [{id}], got {ds.toList.map (·.id)}" }

def hasFunction (n : String) (e : Elaborated) : Bool := e.program.functions.any (·.name == n)

/-- The diagnostic identifiers of `elaborateOpts`. -/
def optsIds (r : Except (Array Diagnostic) Program) : List String :=
  match r with
  | .ok _ => []
  | .error ds => ds.toList.map (·.id)

def pureCases : List TestCase := [
  { name := "-w drops the warnings of a failed preprocessing", run := pure <|
      let src := "#warning w\n#error e\n"
      let w := ids (elaborate { Env.x86_64LinuxGlibc #[] with noWarnings := true } src)
      let all := ids (elaborate (Env.x86_64LinuxGlibc #[]) src)
      if w == ["cpp.error"] && all.length == 2 then none else some s!"{w}, {all}" },
  { name := "elaborateOpts", run := pure <|
      match elaborateOpts { dialect := ⟨.c11, false⟩ } "int add(int a, int b) { return a + b; }" with
      | .ok p => if p.functions.any (·.name == "add") then none else some "no function"
      | .error ds => some s!"{ds.toList.map (·.id)}" },
  { name := "elaborateOpts uses the options' profile, macros and target", run := pure <|
      let opts : Options :=
        { target := Target.aarch64_linux, profile := Profile.ofList [.vla], macros := #[.define "N=3"] }
      match elaborateOpts opts "int a[N];", optsIds (elaborateOpts opts "void f(int n) { int a[n]; }") with
      | .ok p, ["profile.vla"] => if p.target == "aarch64-linux" then none else some p.target
      | _, d => some s!"unexpected {d}" },
  -- The C23 syntax of a statement's attributes that GCC 14 knows on x86-64
  -- only is checked there, and not on AArch64, where GCC ignores them as
  -- unknown (#389).
  { name := "statement attributes known on x86-64 only are checked by target", run := pure <|
      let src := "int g(void) {\n  [[gnu::ms_hook_prologue(1)]] return 0;\n}\n"
      let c23 : Dialect := ⟨.c23, false⟩
      match optsIds (elaborateOpts { dialect := c23 } src),
          optsIds (elaborateOpts { dialect := c23, target := Target.aarch64_linux } src) with
      | ["parse.ignored-attribute", "attr.bad-argument"], [] => none
      | x, a => some s!"x86-64 {x}, aarch64 {a}" },
  { name := "elaborateOpts refuses the external preprocessor", run := pure <|
      match optsIds (elaborateOpts { cpp := .external } "int x;") with
      | ["cpp.external-unavailable"] => none
      | d => some s!"{d}" },
  { name := "elaborateOpts reads no host header", run := pure <|
      if (optsIds (elaborateOpts {} "#include <stdio.h>\n")).contains "cpp.include-not-found" then none
      else some "found" },
  elabOk "a self-contained text" (Env.x86_64LinuxGlibc #[])
    "int add(int a, int b) { return a + b; }" (hasFunction "add"),
  elabOk "the program records the target" (Env.aarch64LinuxGlibc #[])
    "long x;" (·.program.target == "aarch64-linux"),
  elabOk "a header from the environment, on the search list"
    (envWith [("/sys/h.h", "int from_header(void);\n")])
    "#include <h.h>\nint f(void) { return from_header(); }" (hasFunction "from_header"),
  elabOk "a user directory is searched before the system directories"
    (envWith [("/sys/h.h", "#error system\n"), ("/user/h.h", "int user;\n")] (user := #["/user"]))
    "#include <h.h>\n",
  elabOk "#include \"...\" looks in the main file's directory first"
    (envWith [("/src/local.h", "int local;\n"), ("/sys/local.h", "#error system\n")])
    "#include \"local.h\"\n" (file := "/src/main.c"),
  elabOk "#include_next continues along the list"
    (envWith [("/a/h.h", "#include_next <h.h>\nint a;\n"), ("/b/h.h", "int b;\n")] #["/a", "/b"])
    "#include <h.h>\nint *p = &b;\n",
  elabOk "__has_include sees the environment's files"
    (envWith [("/sys/yes.h", "")])
    "#if !__has_include(<yes.h>) || __has_include(<no.h>)\n#error wrong\n#endif\n",
  elabOk "the frontend's own headers are served from memory"
    (envWith [("/sys/stddef.h", "typedef unsigned long size_t;\n")])
    "#include <stddef.h>\nsize_t n;\n",
  elabOk "-D and -U from the environment, after the predefined macros"
    { Env.x86_64LinuxGlibc #[] with macros := #[.define "X=2", .undef "__STDC_HOSTED__"] }
    "#if X != 2 || defined(__STDC_HOSTED__)\n#error wrong\n#endif\n",
  elabOk "-include files from the environment"
    { envWith [("pre.h", "int pre;\n")] with preIncludes := #["pre.h"] }
    "int *p = &pre;\n",
  { name := "__DATE__, __TIME__ and __TIMESTAMP__ come from the environment", run := pure <|
      let env := { (envWith [("/sys/h.h", "const char *ts = __TIMESTAMP__;\n")]) with
        date := "\"Feb  3 2001\"", time := "\"04:05:06\"" }
      let env := { env with files := env.files.modify "/sys/h.h" ({ · with timestamp := some "\"T\"" }) }
      let r := InternalCpp.runPure env "<input>" "#include <h.h>\n__DATE__ __TIME__\n".toUTF8
      let has (s : String) := (r.text.splitOn s).length > 1
      if r.ok && has "\"Feb  3 2001\" \"04:05:06\"" && has "ts = \"T\"" then none else some r.text },
  elabOk "the dialect of the environment" { Env.x86_64LinuxGlibc #[] with dialect := ⟨.c23, false⟩ }
    "constexpr int n = 3; int a[n];" (·.program.globals.any (·.name == "a")),
  elabOk "warnings are returned with the program" (Env.x86_64LinuxGlibc #[])
    "#warning careful\nint x;" (·.diagnostics.any (·.id == "cpp.warning")),
  elabOk "-w drops them" { Env.x86_64LinuxGlibc #[] with noWarnings := true }
    "#warning careful\nint x;" (·.diagnostics.isEmpty),
  elabFails "a missing header" (Env.x86_64LinuxGlibc #[]) "#include <stdio.h>\n"
    "cpp.include-not-found",
  elabFails "a file of the disk is not read" (Env.x86_64LinuxGlibc #["/usr/include"])
    "#include <stdio.h>\n" "cpp.include-not-found",
  elabFails "a parse error" (Env.x86_64LinuxGlibc #[]) "int f( {" "parse.expected",
  elabFails "an elaboration error" (Env.x86_64LinuxGlibc #[]) "int f(void) { return y; }"
    "expr.undeclared",
  elabFails "-fpermissive is off" (Env.x86_64LinuxGlibc #[]) "f(void) { return 0; }"
    "decl.implicit-int",
  elabOk "-fpermissive" { Env.x86_64LinuxGlibc #[] with permissive := true }
    "f(void) { return 0; }",
  { name := "elaborate is deterministic", run := pure <|
      let env := envWith [("/sys/h.h", "struct S { int a; char b; };\n")]
      let src := "#include <h.h>\nstruct S s = { 1, 2 };\nint g(struct S *p) { return p->a + p->b; }"
      match elaborate env src, elaborate env src with
      | .ok a, .ok b => if a.program == b.program then none else some "the programs differ"
      | _, _ => some "did not elaborate" }
]

/-- The JSON text of an environment that can be written. -/
def text (env : Env) : String := match env.render with
  | .ok t => t
  | .error m => s!"<{m}>"

/-- A JSON round trip gives the same text. -/
def jsonRoundTrip (name : String) (env : Env) : TestCase :=
  { name, run := pure <|
      match env.render with
      | .error m => some m
      | .ok t => match Env.parse t with
        | .ok e => if text e == t then none else some s!"different: {text e}"
        | .error m => some m }

def jsonRefused (name : String) (text : String) : TestCase :=
  { name, run := pure <| match Env.parse text with
      | .ok _ => some "accepted"
      | .error _ => none }

def jsonCases : List TestCase :=
  let env : Env :=
    { (envWith [("/sys/a.h", "int a;\n"), ("/sys/q\"uote.h", "\n")] #["/sys", "/other"] #["inc"]).addFile
        "/sys/bin.h" ⟨#[0xff, 0x00, 0x41]⟩ with
      dialect := ⟨.c11, false⟩, profile := Profile.ofList [.vla, .complex],
      macros := #[.define "A=1", .undef "B"], preIncludes := #["x.h"], permissive := true,
      date := "\"Jan  2 2003\"" }
  let r : FileEntry :=
    { contents := "x".toUTF8, realPath := some "/real/r.h", timestamp := some "\"Mon Jan  1 00:00:00 2024\"" }
  let env := { env with files := env.files.insert "/sys/r.h" r }
  let v := Env.x86_64LinuxGlibc #[]
  let unreadable : Env := { v with files := v.files.insert "/sys/u.h" { readable := false } }
  let withBuiltins : Env := { v with builtins := #[
    { name := "__builtin_sel", params := #[.scalar, .common, .common], result := .common },
    { name := "st", params := #[.typed (.pointer (.pointer (.int .char) { const := true }) { const := true }),
        .typed (.float .double), .typed (.complex .float)], result := .typed .void },
    { name := "z", params := #[], result := .typed (.int .ullong) }] }
  [ jsonRoundTrip "an environment" env,
    jsonRoundTrip "an environment with builtins" withBuiltins,
    { name := "the builtins read back", run := pure <|
        match Env.parse (text withBuiltins) with
        | .ok e => if e.builtins == withBuiltins.builtins then none else some "they differ"
        | .error m => some m },
    { name := "a builtin's types are C spellings", run := pure <|
        if ((text withBuiltins).splitOn "{\"type\":\"const char * const *\"}").length == 2 then none
        else some (text withBuiltins) },
    { name := "a document without builtins reads", run := pure <|
        match Env.parse ((text v).replace ",\"builtins\":[]" "") with
        | .ok e => if e.builtins.isEmpty then none else some "builtins"
        | .error m => some m },
    jsonRefused "an unknown builtin type"
      ((text withBuiltins).replace "\"double\"" "\"quad\""),
    jsonRefused "a qualified builtin type"
      ((text withBuiltins).replace "\"double\"" "\"const double\""),
    jsonRefused "an unknown builtin parameter kind"
      ((text withBuiltins).replace "\"scalar\"" "\"any\""),
    jsonRefused "a duplicate member of a builtin"
      ((text withBuiltins).replace "\"name\":\"z\"" "\"name\":\"z\",\"name\":\"y\""),
    jsonRefused "an unknown member of a builtin"
      ((text withBuiltins).replace "\"name\":\"z\"" "\"name\":\"z\",\"extra\":1"),
    { name := "elaborating with builtins", run := pure <|
        match elaborate withBuiltins "long f(int c, int a, long b) { return __builtin_sel(c, a, b); }" with
        | .ok e => if e.program.builtins == withBuiltins.builtins then none else some "not recorded"
        | .error ds => some s!"{ds.toList.map (·.render)}" },
    jsonRoundTrip "the default environment" {},
    jsonRoundTrip "an environment with -fcommon" { v with fcommon := true },
    { name := "-fcommon is written only when on, and reads back (#419)", run := pure <|
        let on := text { v with fcommon := true }
        if ((text v).splitOn "fcommon").length == 1 && (on.splitOn "\"fcommon\":true").length == 2 &&
            (Env.parse on).toOption.map (·.fcommon) == some true &&
            (Env.parse (text v)).toOption.map (·.fcommon) == some false &&
            (Env.ofOptions { fcommon := true }).fcommon && { v with fcommon := true }.toOptions.fcommon
        then none else some on },
    jsonRefused "a member fcommon that is not a Boolean"
      ((text { v with fcommon := true }).replace "\"fcommon\":true" "\"fcommon\":1"),
    jsonRoundTrip "an environment with --empty-params-as-void" { v with emptyParamsAsVoid := true },
    { name := "--empty-params-as-void is written only when on, and reads back (#430)", run := pure <|
        let on := text { v with emptyParamsAsVoid := true }
        if ((text v).splitOn "emptyParamsAsVoid").length == 1 &&
            (on.splitOn "\"emptyParamsAsVoid\":true").length == 2 &&
            (Env.parse on).toOption.map (·.emptyParamsAsVoid) == some true &&
            (Env.parse (text v)).toOption.map (·.emptyParamsAsVoid) == some false &&
            (Env.ofOptions { emptyParamsAsVoid := true }).emptyParamsAsVoid &&
            { v with emptyParamsAsVoid := true }.toOptions.emptyParamsAsVoid
        then none else some on },
    jsonRefused "a member emptyParamsAsVoid that is not a Boolean"
      ((text { v with emptyParamsAsVoid := true }).replace "\"emptyParamsAsVoid\":true" "\"emptyParamsAsVoid\":1"),
    { name := "elaborate and elaborateOpts with --empty-params-as-void (#430)", run := pure <|
        let src := "void f() {}\nvoid g(void) { f(1); }"
        let e := ids (elaborate { v with emptyParamsAsVoid := true } src)
        let e0 := ids (elaborate v src)
        let o := optsIds (elaborateOpts { emptyParamsAsVoid := true } src)
        if e == ["expr.call-args"] && e0 == [] && o == ["expr.call-args"] then none
        else some s!"{e}, {e0}, {o}" },
    jsonRoundTrip "an environment with warning options"
      { v with warnings := #[.error "int-conversion", .disable "pointer-sign", .noError "implicit-int"] },
    { name := "the warning options are written only when given, in order, and read back (#473)", run := pure <|
        let ws : Array WarningOption := #[.error "int-conversion", .disable "pointer-sign", .enable "all"]
        let on := text { v with warnings := ws }
        if ((text v).splitOn "warnings").length == 1 &&
            (on.splitOn "\"warnings\":[\"-Werror=int-conversion\",\"-Wno-pointer-sign\",\"-Wall\"]").length == 2 &&
            (Env.parse on).toOption.map (·.warnings) == some ws &&
            (Env.ofOptions { warnings := ws }).warnings == ws && { v with warnings := ws }.toOptions.warnings == ws
        then none else some on },
    jsonRefused "a warning option that is not a string"
      ((text { v with warnings := #[.error "int-conversion"] }).replace "\"-Werror=int-conversion\"" "1"),
    jsonRefused "a warning option that is not one"
      ((text { v with warnings := #[.error "int-conversion"] }).replace "\"-Werror=int-conversion\"" "\"-O2\""),
    { name := "elaborate and elaborateOpts with warning options (#473)", run := pure <|
        let src := "__attribute__((deprecated)) int v;\nint *p = 1;\nint g(void) { return v; }"
        let e0 := ids (elaborate v src)
        let e := ids (elaborate { v with warnings := #[.error "deprecated-declarations", .noError "int-conversion"] } src)
        let o := optsIds (elaborateOpts { warnings := #[.error "deprecated-declarations", .noError "int-conversion"] } src)
        let r := optsIds (elaborateOpts { warnings := #[.error "foo", .error "format"] } src)
        if e0 == ["conv.int-to-pointer", "warn.deprecated"] && e == ["conv.int-to-pointer", "warn.deprecated"] &&
            o == ["conv.int-to-pointer", "warn.deprecated"] &&
            r == ["option.unknown-warning", "option.unsupported-warning"] then none
        else some s!"{e0}, {e}, {o}, {r}" },
    jsonRoundTrip "an AArch64 environment" (Env.aarch64LinuxGlibc #["/usr/include"]),
    { name := "the JSON form keeps every field", run := pure <|
        match Env.parse (text env) with
        | .error m => some m
        | .ok e =>
          if e.dialect == env.dialect && e.profile == env.profile && e.macros == env.macros &&
              e.searchDirs == env.searchDirs && e.permissive && e.date == env.date &&
              (e.files.get? "/sys/bin.h").map (·.contents.toList) == some [0xff, 0x00, 0x41] &&
              (e.files.get? "/sys/r.h").bind (·.realPath) == some "/real/r.h" &&
              e.files.size == env.files.size
          then none else some "a field differs" },
    { name := "a non-UTF-8 file is hexadecimal", run := pure <|
        if ((text env).splitOn "\"hex\":\"ff0041\"").length == 2 then none else some (text env) },
    { name := "files are in the order of their paths", run := pure <|
        let r := text env
        let at_ (s : String) := (r.splitOn s).head!.length
        if at_ "/sys/a.h" < at_ "/sys/bin.h" && at_ "/sys/bin.h" < at_ "/sys/r.h" then none
        else some "unordered" },
    jsonRefused "another version" ((text v).replace "\"version\":1" "\"version\":2"),
    jsonRefused "another format" ((text v).replace "cfrontend/env" "cfrontend/ast"),
    jsonRefused "an unknown member" ((text v).replace "\"date\":" "\"extra\":1,\"date\":"),
    jsonRefused "an unknown target" ((text v).replace "x86_64-linux" "riscv64-linux"),
    jsonRefused "an unknown feature class"
      ((text { v with profile := Profile.ofList [.vla] }).replace "\"vla\"" "\"vlas\""),
    jsonRefused "a missing member" ((text v).replace "\"noWarnings\":false," ""),
    jsonRefused "malformed hexadecimal"
      ((text (v.addFile "f" ⟨#[0xff]⟩)).replace "\"hex\":\"ff\"" "\"hex\":\"f\""),
    jsonRefused "an unknown member of a search directory"
      ((text (Env.x86_64LinuxGlibc #["/sys"])).replace "\"system\":true" "\"system\":true,\"extra\":1"),
    jsonRefused "an unknown member of a file"
      ((text (v.addTextFile "f" "x")).replace "\"text\":\"x\"" "\"text\":\"x\",\"extra\":1"),
    jsonRefused "an unreadable file with contents"
      ((text unreadable).replace "\"readable\":false" "\"readable\":false,\"text\":\"\""),
    jsonRefused "\"readable\": true"
      ((text (v.addTextFile "f" "x")).replace "\"text\":\"x\"" "\"text\":\"x\",\"readable\":true"),
    jsonRoundTrip "an unreadable file" unreadable,
    { name := "an unreadable file reads back", run := pure <|
        match Env.parse (text unreadable) with
        | .ok e => if (e.files.get? "/sys/u.h").map (·.readable) == some false then none else some "readable"
        | .error m => some m },
    { name := "a modified target under a built-in name is not written", run := pure <|
        let t := { Target.x86_64_linux with archMacros := ("__EXTRA__", "1") :: Target.x86_64_linux.archMacros }
        match ({ v with target := t } : Env).render with
        | .ok _ => some "written"
        | .error _ => none },
    { name := "a target that is not built in is not written", run := pure <|
        match ({ v with target := { Target.x86_64_linux with name := "x86_64-other" } } : Env).render with
        | .ok _ => some "written"
        | .error _ => none },
    jsonRefused "not JSON" "{" ]

/-- The profile through the pure entry point. -/
def profileCases : List TestCase :=
  let env (fs : List ProfileFeature) : Env := { Env.x86_64LinuxGlibc #[] with profile := Profile.ofList fs }
  let rejected (f : ProfileFeature) (src : String) : TestCase :=
    elabFails s!"{f} is rejected" (env [f]) src f.diagId
  [ rejected .stmtExpr "int f(void) { return ({ 1; }); }",
    rejected .unstructuredSwitch "void f(int x) { switch (x) { { case 1: ; } } }",
    rejected .vla "void f(int n) { int a[n]; (void)a; }",
    rejected .atomics "_Atomic int x;",
    rejected .threadLocal "_Thread_local int x;",
    rejected .complex "float _Complex z;",
    rejected .int128 "__int128 x;",
    rejected .longDouble "long double x = 1;",
    elabFails "long double in a declaration that has no value (#79)" (env [.longDouble])
      "extern long double x;" "profile.long-double",
    elabFails "long double _Complex in a sizeof operand" (env [.longDouble])
      "unsigned long n = sizeof(long double _Complex);" "profile.long-double",
    elabFails "long double on the 64-bit long double target"
      ({ env [.longDouble] with target := Target.x86_64_linux_ldbl64 })
      "char a[sizeof(long double)];" "profile.long-double",
    elabOk "long double in a system header's declarations"
      ({ envWith [("/sys/h.h", "long double ldf(long double);\nstruct L { long double x; };\n")]
         with profile := Profile.ofList [.longDouble] })
      "#include <h.h>\nint x;\n",
    -- System headers by include context (`Syntax.systemFiles`), whatever
    -- macro the last tokens of a file come from.
    elabFails "an asm label in a program's file that ends in a system header's macro"
      ({ envWith [("/sys/m.h", "#define LCF_DECL extern int lcf_decl;\n")]
         with profile := Profile.ofList [.asmLabel] })
      "#include <m.h>\nextern int x __asm__(\"y\");\nLCF_DECL\n" "profile.asm-label",
    elabFails "long double in a program's file that ends in a system header's macro"
      ({ envWith [("/sys/m.h", "#define LCF_DECL extern int lcf_decl;\n")]
         with profile := Profile.ofList [.longDouble] })
      "#include <m.h>\nextern long double x;\nLCF_DECL\n" "profile.long-double",
    elabOk "asm labels and long double in a system header that ends in the program's macro"
      ({ envWith [("/sys/h.h", "extern int z __asm__(\"lcf_z\");\nlong double ldf(long double);\nLCF_USER\n")]
         with profile := Profile.ofList [.asmLabel, .longDouble] })
      "#define LCF_USER extern int lcf_user;\n#include <h.h>\nint main(void) { return z + lcf_user; }\n",
    rejected .asmLabel "extern int x __asm__(\"y\");",
    rejected .registerVariable "long f(long x) { register long r __asm__(\"r10\") = x; return r; }",
    rejected .nonscalarCast "struct S { int a; } s;\nstruct S f(void) { return (struct S)s; }",
    rejected .bitFieldType "struct S { unsigned f : 3; } s;\nunsigned long n = sizeof ((0, s.f));",
    rejected .bitInt "_BitInt(4) x;",
    -- #356: only the indirections whose value depends on GCC's folding.
    rejected .alignofExpr
      "extern long a __attribute__((aligned(16)));\nunsigned long n = __alignof__(*(long *)&a);",
    elabFails "an alignof-expr query is unsupported without the profile" (env [])
      "extern long a __attribute__((aligned(16)));\nunsigned long f(int i) { return __alignof__(*(&a + (i & 0))); }"
      "unsupported.alignof-expr",
    elabOk "__alignof__ of an indirection GCC folds is not rejected" (env [.alignofExpr])
      ("extern long a __attribute__((aligned(16)));\n" ++
       "_Static_assert(__alignof__(*&a) == 16 && __alignof__((&a)[0]) == 16, \"\");\n" ++
       "_Static_assert(__alignof__(*(char *)&a) == 8, \"\");"),
    -- #114.
    rejected .modeAttr "int x __attribute__((mode(DI)));",
    rejected .modeAttr "double d __attribute__((mode(SF)));",
    rejected .modeAttr "long long y __attribute__((mode(DI)));",
    rejected .modeAttr "struct S { int f __attribute__((mode(HI))); };",
    rejected .modeAttr "int g(__attribute__((mode(QI))) int p) { return p; }",
    rejected .modeAttr "typedef unsigned u8 __attribute__((mode(QI)));",
    elabFails "an unknown mode is profile.mode under the profile" (env [.modeAttr])
      "int x __attribute__((mode(XF)));" "profile.mode",
    elabFails "an unknown mode is unsupported without the profile" (env [])
      "int x __attribute__((mode(XF)));" "unsupported.attribute",
    elabOk "a mode in a system header's declarations (glibc's register_t)"
      ({ envWith [("/sys/h.h", "typedef int register_t __attribute__ ((__mode__ (__word__)));\n")]
         with profile := Profile.ofList [.modeAttr] })
      "#include <h.h>\nregister_t r;\n"
      (fun e => (e.program.typedefs.find? (·.1 == "register_t")).map (·.2.ty) == some (.int .long)),
    elabFails "a mode in the program written with a system header's macro"
      ({ envWith [("/sys/m.h", "#define LCF_DI __attribute__ ((__mode__ (__DI__)))\n")]
         with profile := Profile.ofList [.modeAttr] })
      "#include <m.h>\nint x LCF_DI;\n" "profile.mode",
    elabOk "a K&R parameter's mode gives its declared type (#114 review)" (env [])
      "int f(x) int x __attribute__((mode(DI))); { return sizeof x; }\nint g(y) double y __attribute__((__mode__(__SF__))); { return sizeof y; }"
      (fun e =>
        let pt (n : String) : Option CType :=
          ((e.program.functions.find? (·.name == n)).bind (·.body)).bind fun (b : FunctionBody) =>
            b.params[0]?.map (·.var.type.ty)
        pt "f" == some (.int .long) && pt "g" == some (.float .float)),
    rejected .modeAttr "int f(x) int x __attribute__((mode(DI))); { return sizeof x; }",
    elabOk "a mode that gives the type it applies to" (env [.modeAttr])
      "int x __attribute__((mode(SI))); long y __attribute__((mode(DI)));\nfloat f __attribute__((mode(SF)));\nunsigned char c __attribute__((mode(QI)));",
    rejected .machineConstraint "void f(unsigned short p) { __asm__ volatile (\"inb %w0, %%al\" : : \"Nd\"(p) : \"eax\"); }",
    rejected .machineConstraint "int f(int x) { __asm__ (\"\" : \"+a\"(x)); return x; }",
    rejected .machineConstraint "void f(void) { __asm__ volatile (\"\" : : \"N\"(1)); }",
    elabOk "generic constraint letters" (env [.machineConstraint])
      "int f(int x) { int y; __asm__ (\"mov %1, %0\" : \"=r\"(y) : \"rmi\"(x), \"n\"(1)); return y; }",
    { name := "AArch64's x is a machine constraint, and its N one too", run := pure <|
        let e : Env := { Env.aarch64LinuxGlibc #[] with profile := Profile.ofList [.machineConstraint] }
        let i1 := ids (elaborate e "double f(double x) { __asm__ (\"\" : \"+x\"(x)); return x; }")
        let i2 := ids (elaborate e "void f(void) { __asm__ volatile (\"\" : : \"N\"(1)); }")
        let i3 := ids (elaborate { e with profile := {} } "void f(void) { __asm__ volatile (\"\" : : \"N\"(1)); }")
        if i1 == ["profile.machine-constraint"] && i2 == ["profile.machine-constraint"] &&
            i3 == ["unsupported.asm-constraint"] then none
        else some s!"{i1} {i2} {i3}" },
    rejected .libcBuiltin "unsigned long f(const char *s) { return __builtin_strlen(s); }",
    rejected .libcBuiltin "void f(void *p) { __builtin_memset(p, 0, 4); }",
    elabOk "__builtin_memcpy is not a libc builtin" (env [.libcBuiltin])
      "void f(void *d, void *s) { __builtin_memcpy(d, s, 4); }",
    elabOk "__has_builtin is 0 for the libc builtins under the profile" (env [.libcBuiltin])
      ("#if __has_builtin(__builtin_strlen) || __has_builtin(__builtin_memset) || " ++
       "!__has_builtin(__builtin_memcpy) || !defined(__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__)\n#error wrong\n#endif\n"),
    elabOk "a libc builtin guarded by __has_builtin, with a fallback" (env [.libcBuiltin])
      ("unsigned long len(const char *s) {\n#if __has_builtin(__builtin_strlen)\n" ++
       "  return __builtin_strlen(s);\n#else\n  unsigned long n = 0; while (s[n]) n++; return n;\n" ++
       "#endif\n}\n"),
    elabOk "__has_builtin follows the profile, not the macro the user may undefine"
      { env [.libcBuiltin] with macros := #[.undef "__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__"] }
      "#if __has_builtin(__builtin_strlen) || defined(__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__)\n#error wrong\n#endif\n",
    elabOk "__has_builtin is 1 for them otherwise" (env [])
      ("#if !__has_builtin(__builtin_strlen) || defined(__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__)\n" ++
       "#error wrong\n#endif\n"),
    elabOk "an embedder builtin of a libc builtin's name is not rejected"
      { env [.libcBuiltin] with
        builtins := #[{ name := "__builtin_strlen", params := #[], result := .typed (.int .ulong) }] }
      "unsigned long f(void) { return __builtin_strlen(); }",
    rejected .memcpyNonConstant "void f(void *d, void *s, int n) { __builtin_memcpy(d, s, n); }",
    rejected .alloca "void g(void *); void f(unsigned long n) { g(__builtin_alloca(n)); }",
    rejected .alloca "void *f(unsigned long n) { return __builtin_alloca_with_align(n, 64); }",
    rejected .alloca "void *f(unsigned long n) { return __builtin_alloca_with_align_and_max(n, 64, 8); }",
    elabFails "the alloca spelling is rejected in the GNU dialects" (env [.alloca])
      "void *alloca(unsigned long); void *f(unsigned long n) { return alloca(n); }" "profile.alloca",
    elabFails "so are its calls through & and *" (env [.alloca])
      "void *alloca(unsigned long); void *f(unsigned long n) { return (&alloca)(n); }" "profile.alloca",
    elabFails "and an implicitly declared alloca with -fpermissive" { env [.alloca] with permissive := true }
      "void *f(unsigned long n) { return alloca(n); }" "profile.alloca",
    elabOk "an alloca of another type is an ordinary function" (env [.alloca])
      "int alloca(int n) { return n; } int f(void) { return alloca(1); }",
    elabOk "in the ISO dialects alloca is an ordinary function"
      { env [.alloca] with dialect := ⟨.c17, false⟩ }
      "void *alloca(unsigned long); void *f(unsigned long n) { return alloca(n); }",
    elabOk "__has_builtin is 0 for the alloca builtins under the profile" (env [.alloca])
      ("#if __has_builtin(__builtin_alloca) || __has_builtin(__builtin_alloca_with_align) || " ++
       "__has_builtin(__builtin_alloca_with_align_and_max) || !__has_builtin(__builtin_memcpy)\n" ++
       "#error wrong\n#endif\n"),
    elabOk "__has_builtin is 1 for the alloca builtins otherwise" (env [])
      ("#if !__has_builtin(__builtin_alloca) || !__has_builtin(__builtin_alloca_with_align) || " ++
       "!__has_builtin(__builtin_alloca_with_align_and_max)\n#error wrong\n#endif\n"),
    elabFails "a statement expression in the type of a compound literal used as a list"
      (env [.stmtExpr]) "int f(void) { int x = (__typeof__(({ 1; }))){2}; return x; }" "profile.stmt-expr",
    elabFails "a bound of the --emit=c form" (env [.vla])
      "int f(int n) { unsigned long __vla_bound0; __vla_bound0 = n; return 0; }" "profile.vla",
    elabFails "a memcpy size whose evaluation overflows" (env [.memcpyNonConstant])
      "void f(void *d, void *s) { __builtin_memcpy(d, s, 2147483647 + 1); }" "profile.memcpy",
    elabOk "a constant memcpy size" (env [.memcpyNonConstant])
      "void f(void *d, void *s) { __builtin_memcpy(d, s, sizeof(int) * 2); }",
    elabOk "a #pragma before the body of a switch" (env [.unstructuredSwitch])
      "int f(int x) { switch (x)\n#pragma GCC diagnostic ignored \"-Wunused\"\n{ case 1: return 2; default: return 3; } }",
    elabFails "an atomic builtin that lowering refuses" (env [.atomics])
      "int f(int *p) { return __sync_fetch_and_add(p, 1, p); }" "profile.atomics",
    elabFails "an imaginary long double constant" (env [.complex])
      "long double f(void) { return __imag__ (2.0Li); }" "profile.complex",
    elabFails "an imaginary integer constant" (env [.complex])
      "int f(void) { return __imag__ (2i); }" "profile.complex",
    { name := "one error per class in a system header, across rollbacks", run := pure <|
        let e := { envWith [("/sys/h.h", "int a = __builtin_constant_p((__int128)1);\n" ++
            "int b = __builtin_constant_p((__int128)1);\n")] with profile := Profile.ofList [.int128] }
        let n := (ids (elaborate e "#include <h.h>\n")).filter (· == "profile.int128") |>.length
        if n == 1 then none else some s!"{n} errors" },
    elabOk "__GCC_IEC_559_COMPLEX is 0 when complex types are rejected" (env [.complex])
      "#if __GCC_IEC_559_COMPLEX != 0\n#error wrong\n#endif\n",
    elabOk "__GCC_IEC_559_COMPLEX is 2 otherwise" (env [])
      "#if __GCC_IEC_559_COMPLEX != 2\n#error wrong\n#endif\n",
    elabOk "no Annex F claim when annex-f is rejected" (env [.annexF])
      ("#if defined(__STDC_IEC_559__) || __GCC_IEC_559 != 0 || __GCC_IEC_559_COMPLEX != 0 || " ++
       "defined(__STDC_IEC_559_COMPLEX__)\n#error wrong\n#endif\n" ++
       "double d = 1e300 * 1e300; int f(double x) { return (int)x; }\n"),
    elabOk "no C23 Annex F macros when annex-f is rejected"
      { env [.annexF] with dialect := ⟨.c23, false⟩ }
      ("#if defined(__STDC_IEC_559__) || defined(__STDC_IEC_60559_BFP__) || " ++
       "defined(__STDC_IEC_60559_COMPLEX__) || __GCC_IEC_559 != 0\n#error wrong\n#endif\n"),
    elabOk "the Annex F claim by default" (env [])
      "#if __STDC_IEC_559__ != 1 || __GCC_IEC_559 != 2\n#error wrong\n#endif\n",
    check "the annex-f class" ((Profile.parseNames "annex-f").toOption == some [.annexF]),
    check "the nested-tag-body class"
      ((Profile.parseNames "nested-tag-body").toOption == some [.nestedTagBody]),
    check "the array-self-init class"
      ((Profile.parseNames "array-self-init").toOption == some [.arraySelfInit]),
    elabOk "an array of inferred length whose initialiser names another object" (env [.arraySelfInit])
      "int n = 2; int a[] = { 1, 2 }; int f(void) { int b[] = { n, sizeof a }; return b[0]; }",
    elabOk "a tag body in one of several array bounds under nested-tag-body (since #347)"
      (env [.nestedTagBody]) "int a[sizeof(struct S { int x; })][2];",
    elabOk "a tag body in an aligned attribute's argument under nested-tag-body (since #347)"
      (env [.nestedTagBody]) "__attribute__((aligned(sizeof(struct S { int x; })))) char c;",
    elabFails "a tag body in an atomic builtin's argument under nested-tag-body" (env [.nestedTagBody])
      "int x; int f(void) { return __atomic_fetch_add(&x, sizeof(struct S { int a; }), 0); }"
      "profile.nested-tag-body",
    elabOk "a designator naming the array under array-self-init (no longer rejected, #347)"
      (env [.arraySelfInit])
      "int a[4]; int f(void) { static char a[] = { [sizeof a[0]] = 1 }; return sizeof a; }",
    elabOk "a tag body in an array bound without the profile" (env [])
      "int a[sizeof(struct S { int x; })][2];",
    elabOk "a tag body in a single array bound under nested-tag-body" (env [.nestedTagBody])
      "int a[sizeof(struct S { int x; })];",
    elabOk "tag bodies in declarations under nested-tag-body" (env [.nestedTagBody])
      "__attribute__((aligned(16))) struct S { enum { A } e; } s; int n = sizeof(struct S);",
    elabOk "a tag body in the argument of __builtin_expect under nested-tag-body"
      (env [.nestedTagBody])
      "int f(void) { return __builtin_expect(({ struct R { int x; } r = {1}; r.x; }), 1); }",
    elabOk "a tag body in the operand of __builtin_add_overflow_p under nested-tag-body"
      (env [.nestedTagBody])
      "int f(void) { return __builtin_add_overflow_p(({ struct S { int x; } s = {1}; s.x; }), 2, 0); }",
    elabOk "a body after an attribute the elaborator does not evaluate under nested-tag-body"
      (env [.nestedTagBody])
      "__attribute__((format(printf, 1, 2))) enum E { OK } log_message(const char *, ...);",
    elabOk "a body after _Alignas under nested-tag-body" (env [.nestedTagBody])
      "_Alignas(int) struct S { int x; } s;",
    elabOk "a shadowing name in an array of inferred length under array-self-init"
      (env [.arraySelfInit])
      "int f(void) { int a[] = { ({ int a = 3; a; }) }; return sizeof a; }",
    elabOk "a self-reference in a value, not a designator, under array-self-init"
      (env [.arraySelfInit])
      "int f(void) { static long a[] = { 1, sizeof a[0] }; return sizeof a; }",
    elabOk "va_start's second operand before C23 under nested-tag-body" (env [.nestedTagBody])
      "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return n; }",
    { name := "one nested-tag-body error in a system header", run := pure <|
        let e := { envWith [("/sys/h.h",
            "static inline int h1(int *x) { return __atomic_fetch_add(x, sizeof(struct A { int x; }), 0); }\n" ++
            "static inline int h2(int *x) { return __atomic_fetch_add(x, sizeof(enum { B }), 0); }\n")] with
            profile := Profile.ofList [.nestedTagBody] }
        let n := (ids (elaborate e "#include <h.h>\n")).filter (· == "profile.nested-tag-body") |>.length
        if n == 1 then none else some s!"{n} errors" },
    elabOk "a profile rejects only its classes" (env (ProfileFeature.all.toList.filter (· != .vla)))
      "void f(int n) { int a[n]; (void)a; }",
    elabOk "the profile's macros"
      (env [.vla, .atomics, .complex, .int128])
      ("#if !defined(__STDC_NO_VLA__) || !defined(__STDC_NO_ATOMICS__) || " ++
       "!defined(__STDC_NO_COMPLEX__) || defined(__SIZEOF_INT128__) || defined(__STDC_NO_THREADS__)\n" ++
       "#error wrong\n#endif\n"),
    elabOk "no profile macros by default" (env [])
      ("#if defined(__STDC_NO_VLA__) || defined(__STDC_NO_ATOMICS__) || " ++
       "defined(__STDC_NO_COMPLEX__) || !defined(__SIZEOF_INT128__)\n#error wrong\n#endif\n"),
    -- #330: what a program can detect of atomics follows the class.
    elabOk "the atomics class withdraws the atomics feature tests" (env [.atomics])
      ("#if __has_extension(c_atomic) || __has_feature(c_atomic) || " ++
       "defined(__GCC_ATOMIC_INT_LOCK_FREE) || defined(__GCC_ATOMIC_POINTER_LOCK_FREE) || " ++
       "defined(__GCC_ATOMIC_TEST_AND_SET_TRUEVAL) || defined(__GCC_HAVE_SYNC_COMPARE_AND_SWAP_4) || " ++
       "!defined(__ATOMIC_SEQ_CST)\n#error wrong\n#endif\n"),
    elabOk "the atomics feature tests by default" (env [])
      ("#if !__has_extension(c_atomic) || __has_feature(c_atomic) || " ++
       "__GCC_ATOMIC_INT_LOCK_FREE != 2 || __GCC_ATOMIC_POINTER_LOCK_FREE != 2 || " ++
       "!defined(__GCC_ATOMIC_TEST_AND_SET_TRUEVAL) || !defined(__GCC_HAVE_SYNC_COMPARE_AND_SWAP_4) || " ++
       "!defined(__ATOMIC_SEQ_CST)\n#error wrong\n#endif\n"),
    -- The predefined-macro set, and so the record's digest of it, has the
    -- class's macros; the `__has_extension` answer follows the manifest's
    -- `reject` list, which is in its digest.
    check "the atomics class in the predefined-macro set"
      (match (env [.atomics]).predefines, (env []).predefines with
       | .ok a, .ok d =>
         (a.splitOn "#define __GCC_HAVE_SYNC_COMPARE_AND_SWAP_").length == 1 &&
         (a.splitOn "#define __GCC_ATOMIC_").length == 1 &&
         (a.splitOn "#define __STDC_NO_ATOMICS__ 1\n").length == 2 &&
         (a.splitOn "#define __ATOMIC_SEQ_CST 5\n").length == 2 &&
         (d.splitOn "#define __GCC_HAVE_SYNC_COMPARE_AND_SWAP_4 1\n").length == 2 &&
         (d.splitOn "#define __GCC_ATOMIC_INT_LOCK_FREE 2\n").length == 2 &&
         (env [.atomics]).predefinesDigest.toOption != (env []).predefinesDigest.toOption
       | _, _ => false),
    elabOk "rejecting thread-local storage leaves __STDC_NO_THREADS__ undefined" (env [.threadLocal])
      "#ifdef __STDC_NO_THREADS__\n#error wrong\n#endif\n",
    check "--reject= names" ((Profile.parseNames "vla,switch").toOption == some [.vla, .unstructuredSwitch]),
    check "--reject=all" ((Profile.parseNames "all").toOption == some ProfileFeature.all.toList),
    check "an unknown name" (Profile.parseNames "vla,nope").toOption.isNone,
    check "Profile.ofList orders and deduplicates"
      ((Profile.ofList [.memcpyNonConstant, .vla, .vla]).rejected == #[.vla, .memcpyNonConstant]),
    check "every class has a distinct name"
      ((ProfileFeature.all.toList.map (·.name)).eraseDups.length == ProfileFeature.all.size),
    check "names read back" (ProfileFeature.all.all fun f => ProfileFeature.ofName? f.name == some f) ]

/-! ## The feature classes in an elaborated program -/

/-- The feature classes of a type node itself (not of its components). -/
def nodeF : CType → List ProfileFeature
  | .int .int128 | .int .uint128 => [.int128]
  | .int (.bits ..) => [.bitFieldType]
  | .complex _ => [.complex]
  | .atomic .. => [.atomics]
  | .array _ (.variable _) | .array _ .unspecified => [.vla]
  | _ => []

/-- No node of a type, through its pointees, elements, atomic bases, and
return and parameter types (`Check.tyChildren`), has the class `f`:
decided node by node through a memo of the nodes met (`TypeMemo.query`),
so that a type exponentially larger as a tree than in memory (the chains
of tests/emitc/progs/typedef_chains.c, #298) is walked once per node. -/
def featDag (f : ProfileFeature) : TypeMemo.DagProp :=
  { here := fun c => !(nodeF c).contains f, children := Check.tyChildren,
    children_lt := (Check.tyDag Target.x86_64_linux default).children_lt }

/-- Whether a node of `c` has the class `f`. -/
def hasF (f : ProfileFeature) (c : CType) : Bool :=
  !(TypeMemo.query (featDag f) (TypeMemo.Cache.empty _) c).1.1

/-- The feature classes in a type (but GCC's types of bit-field widths,
`bitsF`). -/
def typeF (c : CType) : List ProfileFeature :=
  [ProfileFeature.int128, .complex, .atomics, .vla].filter (hasF · c)

def funF (f : FunType) : List ProfileFeature := typeF (.function f)

/-- GCC's types of bit-field widths (`IntKind.bits`) in a type that is
declared (of an object, member, typedef or function), which only `typeof`
and `__auto_type` give (the type of an expression may be one: the
promotion of a bit-field's value, which the profile does not reject). -/
def bitsF (c : CType) : List ProfileFeature :=
  if hasF .bitFieldType c then [.bitFieldType] else []

/-- A `stmtExpr` that only evaluates the operand of a `typeof` in a
variably modified type name (`(({ (void) y; })), x`, `Elab/Body.lean`,
`afterBounds` and `boundStmts`) is part of the lowering of variable length
arrays, not a statement expression of the source. -/
def boundsOnly (body : Array Stmt) (v : Option Expr) : Bool :=
  v.isNone && body.all fun s => s matches .expr (.mk (.conv .toVoid _ _ _ _) _ _ _)

/-- A `stmtExpr` that is the compare-exchange loop of a read-modify-write
of an atomic object that is not lock-free (a `libatomic` call, then
`do ... while (!call)`, `Elab/Body.lean`, `casLoop`), or of a
`__sync_val_compare_and_swap` on one (perhaps a store of a constant, a
`libatomic` call, then `while (v == e && !call);`, `syncValCasLoop`), is
part of the lowering of atomics, not a statement expression of the
source. -/
def casLoopOnly (body : Array Stmt) : Bool :=
  let callOf (g : String) (x : Expr) : Bool := match x.node with
    | .call (.mk (.conv .functionDecay (.mk (.var (.global f _)) _ _ _) _ _ _) _ _ _) _ _ _ => f == g
    | _ => false
  let loadAt (i : Nat) : Bool := match body[i]? with
    | some (.expr x) => callOf "__atomic_load" x
    | _ => false
  let rmw := body.size == 2 && loadAt 0 &&
    (match body[1]! with
     | .doWhile _ (.mk (.logNot x) _ _ _) => callOf "__atomic_compare_exchange" x
     | _ => false)
  let syncVal := (body.size == 2 || body.size == 3) &&
    (body.size == 2 || body[0]! matches .expr (.mk (.assign ..) _ _ _)) &&
    loadAt (body.size - 2) &&
    (match body[body.size - 1]! with
     | .while (.mk (.logAnd (.mk (.cmp .eq ..) _ _ _) (.mk (.logNot x) _ _ _)) _ _ _) .null =>
       callOf "__atomic_compare_exchange" x
     | _ => false)
  rmw || syncVal

mutual
partial def exprF (x : Expr) : List ProfileFeature :=
  typeF x.ty.ty ++ match x.node with
    | .complexConst .. => [.complex]
    | .conv .cast a true _ _ => (if x.ty.ty matches .composite _ then [.nonscalarCast] else []) ++ exprF a
    | .stmtExpr _ body v =>
      (if boundsOnly body v then [] else if casLoopOnly body then [.atomics] else [.stmtExpr]) ++
        body.toList.flatMap stmtF ++ v.toList.flatMap exprF
    | .atomicLoad a _ _ => .atomics :: exprF a
    | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _ => .atomics :: exprF a ++ exprF b
    | .atomicCompareExchange a b c .. => .atomics :: exprF a ++ exprF b ++ exprF c
    | .atomicFence _ | .atomicSignalFence _ => [.atomics]
    | .vmPtrAdd a b c _ => .vla :: exprF a ++ exprF b ++ exprF c
    | .vmPtrDiff a b c => .vla :: exprF a ++ exprF b ++ exprF c
    | .vmPtrCompoundAssign a b c _ => .vla :: exprF a ++ exprF b ++ exprF c
    | .vmPtrIncDec _ _ a b | .vlaBoundExpr _ a b => .vla :: exprF a ++ exprF b
    | .conv _ a _ _ _ | .unary _ _ a | .logNot a | .deref a _ | .addrOf a | .member a _ _ | .bitField a _ _
    | .complexPart _ a | .vaArg a | .incDec _ _ a _ _ _ | .ptrIncDec _ _ a _ => exprF a
    | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
    | .comma a b | .assign a b | .compoundAssign _ _ a b .. | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ =>
      exprF a ++ exprF b
    | .cond a b c => exprF a ++ exprF b ++ exprF c
    | .call f args ft _ => exprF f ++ args.toList.flatMap exprF ++ funF ft
    | .builtin b args _ _ => (if b matches .alloca .. then [.alloca] else []) ++ args.toList.flatMap exprF
    | .compoundLit _ init => init.toList.flatMap initF
    | _ => []

partial def initF : InitStep → List ProfileFeature
  | .store _ v => exprF v
  | _ => []

partial def stmtF : Stmt → List ProfileFeature
  | .expr x | .ret (some x) => exprF x
  | .init _ steps => steps.toList.flatMap initF
  | .block _ b => b.toList.flatMap stmtF
  | .ite c a b => exprF c ++ stmtF a ++ stmtF b
  | .while c b | .doWhile b c => exprF c ++ stmtF b
  | .switch c b => exprF c ++ (if structuredSwitch b then [] else [.unstructuredSwitch]) ++ stmtF b
  | .for c s b _ => c.toList.flatMap exprF ++ s.toList.flatMap exprF ++ stmtF b
  | .case _ _ s | .default s | .label _ s => stmtF s
  | .vlaBound _ e | .vlaAlloc _ e _ => .vla :: exprF e
  | .vlaFree _ | .vmDecl _ | .vmStatic .. => [.vla]
  | .vlaExit _ j => .vla :: stmtF j
  | .asm info outs ins =>
    (if info.outputs.any (fun o => machineC o.constraint o.written) ||
        info.inputs.any (fun i => machineC i.constraint i.written) then [.machineConstraint] else []) ++
      outs.toList.flatMap exprF ++ ins.toList.flatMap exprF
  | _ => []

/-- A machine-specific constraint letter (`machine-constraint`): a register
class other than `r`, or `N` as written (the AST has it resolved). -/
partial def machineC (c : AsmConstraint) (written : Option String) : Bool :=
  c.places.any (fun | .reg cls => cls != .r | _ => false) || written.any (·.contains 'N')

/-- Whether every `case` and `default` label of a `switch` body is in its
top-level statement list, possibly after other labels. -/
partial def structuredSwitch (b : Stmt) : Bool :=
  let tops := match b with
    | .block _ ss => ss.toList
    | s => [s]
  tops.all fun s => !hasCase (stripLabels s)

partial def stripLabels : Stmt → Stmt
  | .case _ _ s | .default s | .label _ s => stripLabels s
  | s => s

/-- Whether a statement has a `case` or `default` label outside nested
`switch` statements. -/
partial def hasCase : Stmt → Bool
  | .case .. | .default _ => true
  | .label _ s => hasCase s
  | .block _ b => b.any hasCase
  | .ite _ a b => hasCase a || hasCase b
  | .while _ b | .doWhile b _ | .for _ _ b _ => hasCase b
  | .vlaExit _ j => hasCase j
  | _ => false
end

/-! Assembler names are found in the syntax tree, at the declaration that
writes them (the program keeps only the merged entity's symbol): an
`asm-label` use is a label on a declaration that is not `register` (whose
label names a register: `register-variable`), outside the system headers
(by the include context of the declaration's first token,
`Syntax.systemFiles`). -/

mutual
partial def labelsInDecl (sys : Std.HashSet String) : Syntax.Declaration → Bool
  | .mk _ specs inits =>
    !(specs.any fun | .storage _ .register => true | _ => false) &&
      inits.any fun (.mk l _ _ lbl _ _) => lbl.isSome && !sys.contains l.pos.file
  | .staticAssert .. => false

partial def labelsInStmt (sys : Std.HashSet String) : Syntax.Stmt → Bool
  | .compound _ items => items.any fun
    | .decl d => labelsInDecl sys d
    | .stmt s => labelsInStmt sys s
  | .labeled _ _ _ s | .case _ _ s | .caseRange _ _ _ s | .default _ s | .switch _ _ s
  | .while _ _ s | .doWhile _ s _ | .withPragma _ _ s | .attributed _ _ s => labelsInStmt sys s
  | .if _ _ t e => labelsInStmt sys t || e.any (labelsInStmt sys)
  | .for _ i _ _ b => (match i with | .decl d => labelsInDecl sys d | _ => false) || labelsInStmt sys b
  | _ => false
end

/-- Whether a translation unit has an assembler name that `asm-label`
rejects. -/
def asmLabelsIn (tu : Syntax.TranslationUnit) (sys : Std.HashSet String) : Bool :=
  tu.decls.any fun
    | .decl d => labelsInDecl sys d
    | .func f => labelsInStmt sys f.body
    | _ => false

/-- Whether preprocessed text names a libc builtin (`libc-builtin`), as
an identifier: the AST has a call of the libc function. -/
def libcBuiltinsIn (text : String) : Bool :=
  let identChar (c : Char) := c.isAlphanum || c == '_'
  Ast.libcBuiltinNames.any fun n =>
    let parts := text.splitOn ("__builtin_" ++ n)
    (List.range (parts.length - 1)).any fun i =>
      !((parts[i]!.toList.getLast?).any identChar) && !((parts[i + 1]!.toList.head?).any identChar)

/-- The feature classes that occur in a program, except `asm-label`
(`asmLabelsIn`), `libc-builtin` (`libcBuiltinsIn`), `mode`, which leaves
no trace in the AST but the type it gives, and `nested-tag-body` and
`array-self-init`, which leave none (the elaborator's checks are
themselves a scan of the syntax tree). -/
def featuresIn (p : Program) : List ProfileFeature :=
  let declT (t : CType) := typeF t ++ bitsF t
  let fs := p.composites.toList.flatMap (fun c => c.members.toList.flatMap (declT ·.type.ty)) ++
    -- An enum's compatible type, which is also its constants' type when
    -- they have the enum's type.
    p.enums.toList.flatMap (fun e => typeF (.int e.compatible)) ++
    p.typedefs.toList.flatMap (declT ·.2.ty) ++
    p.globals.toList.flatMap (fun g =>
      (if g.threadLocal then [.threadLocal] else []) ++ declT g.type.ty) ++
    p.functions.toList.flatMap fun f =>
      funF f.type ++ bitsF (.function f.type) ++
      match f.body with
        | some b => b.params.toList.flatMap (fun q => declT q.var.type.ty ++ declT q.incoming.ty) ++
            b.locals.toList.flatMap (fun v =>
              declT v.type.ty ++ if v.asmRegister.isSome then [.registerVariable] else []) ++
            stmtF b.body
        | none => []
  ProfileFeature.all.toList.filter fs.contains

/-- The test programs to scan. -/
def corpus : IO (Array System.FilePath) := do
  let mut out := #[]
  for d in ["tests/elab/ok", "tests/emitc/progs", "tests/profile/fail"] do
    if ← System.FilePath.isDir d then
      for e in ← System.FilePath.readDir d do
        if e.path.extension == some "c" then out := out.push e.path
  return out.qsort (·.toString < ·.toString)

/-- The dialect a test program asks for (`lean-cfront: -std=STD` on its
first line), if any. -/
def dialectOf (src : String) : Option Dialect :=
  match ((src.splitOn "\n").headD "").splitOn "lean-cfront: -std=" with
  | [_, rest] => Dialect.parse? ((rest.splitOn " ").headD "")
  | _ => none

/-- `featuresIn` finds what the corpus uses (so that the completeness test
tests something), and the profile rejecting a class found in a program
rejects it. Every environment is probed once per dialect, and each program
is read with `elaborateIO`, then elaborated again purely for each class. -/
def completeness : TestCase :=
  { name := "the profile rejects every class found in the corpus's programs", run := do
      let files ← corpus
      if files.isEmpty then return some "no corpus (run from the repository root)"
      let mut envs : Std.HashMap String Env := {}
      let mut found : List ProfileFeature := []
      let mut problems : Array String := #[]
      -- Programs are read as bytes: some are not UTF-8 text
      -- (tests/elab/ok/non-utf8-*.c, with such bytes in comments and in
      -- tokens that do not reach the output); one of those must be scanned.
      let mut nonUtf8Found : List ProfileFeature := []
      -- Each program's classes, as tests/staged/profile-classes.txt lists
      -- them (#501).
      let mut classLines : Array String := #[]
      for f in files do
        let src ← IO.FS.readBinFile f
        let d := (dialectOf (String.fromUTF8Lossy src)).getD Dialect.default
        if !envs.contains d.name then
          if let .ok e ← Env.probe { dialect := d } then envs := envs.insert d.name e
        -- A dialect the host compiler lacks is skipped.
        let some env := envs.get? d.name | continue
        let (r, env') ← elaborateBytesIO env src f.toString
        let .ok e := r | continue
        -- The syntax tree, through the built-in preprocessor on the files
        -- elaborateIO read, for the assembler names.
        let pre := InternalCpp.runPure env' f.toString src
        let (tu, _, sys) := Syntax.parseTextFull env'.dialect f.toString pre.text
        -- A libc builtin counts when its call survives preprocessing under
        -- the profile, where `__has_builtin` is 0 for it (a program may
        -- guard it with a fallback).
        let preL := InternalCpp.runPure { env' with profile := Profile.ofList [.libcBuiltin] }
          f.toString src
        let fs := featuresIn e.program ++ (if asmLabelsIn tu sys then [.asmLabel] else []) ++
          (if preL.ok && libcBuiltinsIn preL.text then [.libcBuiltin] else [])
        found := found ++ fs
        if (String.fromUTF8? src).isNone then nonUtf8Found := nonUtf8Found ++ fs
        let cs := ProfileFeature.all.filter fs.contains
        if !cs.isEmpty then classLines := classLines.push s!"{f} {",".intercalate (cs.toList.map (·.name))}"
        for c in fs do
          match elaborateBytes { env' with profile := Profile.ofList [c] } src f.toString with
          | .ok _ => problems := problems.push s!"{f}: {c} is not rejected"
          | .error ds =>
            if !ds.any (·.id == c.diagId) then
              problems := problems.push s!"{f}: {c} fails without [{c.diagId}]: {ds.toList.take 2 |>.map (·.render)}"
      let missing := [ProfileFeature.stmtExpr, .unstructuredSwitch, .vla, .atomics, .threadLocal,
        .complex, .int128, .asmLabel, .registerVariable, .nonscalarCast, .bitFieldType,
        .machineConstraint, .libcBuiltin, .alloca].filter
        (!found.contains ·)
      if !missing.isEmpty then problems := problems.push s!"the corpus has no program with {missing}"
      if !nonUtf8Found.contains .threadLocal then
        problems := problems.push "tests/elab/ok/non-utf8-not-output.c (thread-local) was not scanned"
      -- The staged oracle records each program again under each class
      -- found in it, as this test elaborates it (tests/staged/configs.py
      -- reads the classes from tests/staged/profile-classes.txt, #501),
      -- so the list must be the classes found here. They depend on the
      -- host's headers, as the oracle's entries do: the list's first line
      -- is the host's fingerprint (tests/staged/run.sh --fingerprints), and
      -- on another host it is not compared. With
      -- CFRONTEND_RECORD_PROFILE_CLASSES=1, this test writes it.
      let listed := "tests/staged/profile-classes.txt"
      let fp ← try
          let o ← IO.Process.output { cmd := "bash", args := #["tests/staged/run.sh", "--fingerprints"] }
          pure (if o.exitCode == 0 then (o.stdout.splitOn "\n").headD "" else "")
        catch _ => pure ""
      let want := String.join (classLines.toList.map (· ++ "\n"))
      if !fp.startsWith "native: " then
        problems := problems.push s!"no fingerprint of the host for {listed} (tests/staged/run.sh --fingerprints)"
      else if (← IO.getEnv "CFRONTEND_RECORD_PROFILE_CLASSES") == some "1" then
        IO.FS.writeFile listed s!"# {fp}\n{want}"
      else
        let cur ← try IO.FS.readFile listed catch _ => pure ""
        let (head, rest) := match cur.splitOn "\n" with
          | h :: r => (h, "\n".intercalate r)
          | [] => ("", "")
        if head == s!"# {fp}" && rest != want then
          let hs := rest.splitOn "\n"; let ws := want.splitOn "\n"
          let extra := hs.filter (!ws.contains ·); let lacking := ws.filter (!hs.contains ·)
          problems := problems.push s!"{listed} is not the classes found (CFRONTEND_RECORD_PROFILE_CLASSES=1 writes it, and the staged oracle then records the new entries): it lacks {lacking.take 3}, and has {extra.take 3}"
        else if !head.startsWith "# native: " then
          problems := problems.push s!"{listed} has no recording header"
      return if problems.isEmpty then none else some ("; ".intercalate (problems.toList.take 5)) }

/-- Run `x` in a fresh temporary directory (under `TMPDIR`, else the
working directory's `.lake`), which is removed afterwards. -/
def withTmpDir (x : System.FilePath → IO α) : IO α := do
  let base := (← IO.getEnv "TMPDIR").getD ".lake"
  let d : System.FilePath := base / s!"cfrontend-api-{← IO.monoNanosNow}"
  IO.FS.createDirAll d
  try x d finally try IO.FS.removeDirAll d catch _ => pure ()

/-- `Env.probe` and `elaborateIO`: the returned environment holds the files
read, and reproduces the result purely; its JSON form does too. -/
def ioCases : List TestCase := [
  { name := "elaborateIO, then elaborate on the environment it returns", run := do
      let .ok env ← Env.probe {} | return some "probe failed"
      let src := "#include <stdio.h>\n#include <stdlib.h>\n" ++
        "int main(void) { printf(\"%d\\n\", abs(-3)); return 0; }\n"
      let (r, env') ← elaborateIO env src "t.c"
      let .ok a := r | return some s!"elaborateIO failed: {ids r}"
      if env'.files.isEmpty then return some "no files recorded"
      let .ok env'' := env'.render >>= Env.parse | return some "the JSON form does not read back"
      match elaborate env' src "t.c", elaborate env'' src "t.c" with
      | .ok b, .ok c =>
        return if a.program == b.program && b.program == c.program then none else some "the programs differ"
      | r, _ => return some s!"pure elaboration failed: {ids r}" },
  -- The typed source tree, not only the program: lowering drops what the
  -- tree keeps (parentheses, spans, typedef names), so the replay of the
  -- typing forms is checked on the tree's exact encoding and the warnings.
  { name := "typeSourceIO, then typeSource on the environment it returns", run := do
      let .ok env ← Env.probe {} | return some "probe failed"
      let src := "#include <stdio.h>\n#include <stdlib.h>\ntypedef int myint;\n" ++
        "int main(void) { myint x = (abs((-3))); printf(\"%d\\n\", (x)); return 0; }\n"
      let (r, env') ← typeSourceIO env src "t.c"
      let .ok a := r | return some "typeSourceIO failed"
      if env'.files.isEmpty then return some "no files recorded"
      let .ok env'' := env'.render >>= Env.parse | return some "the JSON form does not read back"
      let enc (t : Typed) := TypedSource.JsonCodec.encodeString t.program
      match typeSource env' src "t.c", typeSource env'' src "t.c" with
      | .ok b, .ok c =>
        return if enc a == enc b && enc b == enc c && a.diagnostics == b.diagnostics &&
            b.diagnostics == c.diagnostics then none else some "the typed source trees differ"
      | _, _ => return some "pure typing failed" },
  { name := "typeSourceBytesIO with a header from the disk, then typeSourceBytes", run := withTmpDir fun dir => do
      IO.FS.writeFile (dir / "h.h") "#define TWICE(x) ((x) + (x))\ntypedef long hl;\nstatic hl h = TWICE(2);\n"
      let src := "#include \"h.h\"\nint f(void) { return (int)(sizeof (h)) + (TWICE(1)); }\n".toUTF8
      let main := (dir / "m.c").toString
      let (r, env') ← typeSourceBytesIO (Env.x86_64LinuxGlibc #[]) src main
      let .ok a := r | return some "typeSourceBytesIO failed"
      if !env'.files.toList.any (·.1.endsWith "/h.h") then return some "the header is not recorded"
      let enc (t : Typed) := TypedSource.JsonCodec.encodeString t.program
      match typeSourceBytes env' src main with
      | .ok b => return if enc a == enc b && a.diagnostics == b.diagnostics then none
                  else some "the typed source trees differ"
      | .error _ => return some "pure typing failed" },
  { name := "Env.probe gives the options' search list, profile and macros", run := do
      let opts : Options := { profile := Profile.ofList [.vla], macros := #[.define "Z"], includeDirs := #["."] }
      let .ok env ← Env.probe opts | return some "probe failed"
      return if env.profile == opts.profile && env.macros == opts.macros &&
          env.searchDirs.any (fun d => d.path == "." && !d.sys) &&
          env.searchDirs.any (fun d => d.path == env.frontendIncludeDir && d.sys) &&
          env.searchDirs.any (·.sys)
        then none else some s!"unexpected environment {env.searchDirs.map (·.path)}" },
  { name := "CheckedEnv.toEnv refuses options of another dialect", run := do
      let .ok checked ← ExternalCpp.probeChecked {} | return some "probe failed"
      match ← checked.toEnv { dialect := ⟨.c11, false⟩ } with
      | .error d => return if d.id == "cpp.dialect" then none else some d.id
      | .ok _ => return some "accepted" },
  { name := "elaborateIO records a file found only by __has_include", run := do
      let .ok env ← Env.probe {} | return some "probe failed"
      let src := "#if __has_include(<stdint.h>)\nint yes;\n#endif\n"
      let (_, env') ← elaborateIO env src
      return if env'.files.toList.any (·.1.endsWith "/stdint.h") then none else some "not recorded" },
  { name := "elaborateIO records the main file's timestamp and canonical name", run := withTmpDir fun dir => do
      let real := dir / "main.c"
      let link := dir / "link.c"
      let src := "const char *p = __TIMESTAMP__;\n#pragma once\n#include \"link.c\"\n"
      IO.FS.writeFile real "#pragma once\n"
      let _ ← IO.Process.output { cmd := "ln", args := #["-s", "main.c", link.toString] }
      let (r, env') ← elaborateIO (Env.x86_64LinuxGlibc #[]) src link.toString
      let .ok a := r | return some s!"elaborateIO failed: {ids r}"
      let some e := env'.files.get? link.toString | return some "the main file is not recorded"
      if e.timestamp.isNone || e.realPath.isNone then return some "no metadata"
      match elaborate env' src link.toString with
      | .ok b => return if a.program == b.program then none else some "the programs differ"
      | r => return some s!"pure elaboration failed: {ids r}" },
  { name := "elaborateIO records a file that exists but cannot be read", run := withTmpDir fun dir => do
      let u := dir / "unreadable.h"
      IO.FS.writeFile u "int x;\n"
      let _ ← IO.Process.output { cmd := "chmod", args := #["000", u.toString] }
      -- Skipped where permissions do not stop reading (as root).
      if (← (try some <$> IO.FS.readFile u catch _ => pure none)).isSome then return none
      let src := "#if __has_include(\"unreadable.h\")\nint found;\n#else\nint missing;\n#endif\n"
      let main := (dir / "m.c").toString
      let (r, env') ← elaborateIO (Env.x86_64LinuxGlibc #[]) src main
      let .ok a := r | return some s!"elaborateIO failed: {ids r}"
      if !a.program.globals.any (·.name == "found") then return some "not found by __has_include"
      if (env'.files.get? u.toString).map (·.readable) != some false then return some "not recorded as unreadable"
      let .ok env'' := env'.render >>= Env.parse | return some "the JSON form does not read back"
      match elaborate env' src main, elaborate env'' src main with
      | .ok b, .ok c => return if a.program == b.program && b.program == c.program then none
                         else some "the programs differ"
      | r, _ => return some s!"pure elaboration failed: {ids r}" },
  -- lean-c-frontend#125: the main file as bytes that are not UTF-8 (Latin-1
  -- comments), read as a header's bytes are, and the recorded environment
  -- reproducing the result through `elaborateBytes`, also after JSON.
  { name := "elaborateBytesIO on a main file that is not UTF-8", run := withTmpDir fun dir => do
      let latin1 (s : String) : ByteArray :=
        ⟨s.toList.toArray.map fun c => c.toNat.toUInt8⟩
      let hdr := latin1 "/* caf\xe9 */\nstatic const char hs[] = \"h\";\n"
      IO.FS.writeBinFile (dir / "h.h") hdr
      let src := latin1 ("/* \xe9t\xe9 \xff */\n#include \"h.h\"\n// na\xefve\n" ++
        "const char *s = hs; /* \xe9 */ int n = sizeof hs;\n")
      if (String.fromUTF8? src).isSome then return some "the source is UTF-8"
      let main := (dir / "m.c").toString
      let (r, env') ← elaborateBytesIO (Env.x86_64LinuxGlibc #[]) src main
      let .ok a := r | return some s!"elaborateBytesIO failed: {ids r}"
      if !a.program.globals.any (·.name == "s") then return some "no s"
      -- The bytes themselves: the header as recorded, and the digests of
      -- the declarations' provenance, against the original bytes.
      let some (_, he) := env'.files.toList.find? (·.1.endsWith "/h.h") | return some "the header is not recorded"
      if he.contents != hdr then return some "the recorded header differs from its bytes"
      let digestOf (n : String) := (a.program.globals.find? (·.name == n)).bind fun g =>
        g.declLocs[0]?.bind (·.provenance) |>.bind (·.sha256)
      if digestOf "s" != some (Sha256.hexDigest src) then
        return some s!"the main file's digest {digestOf "s"} is not that of its bytes"
      if digestOf "hs" != some (Sha256.hexDigest hdr) then
        return some s!"the header's digest {digestOf "hs"} is not that of its bytes"
      let .ok env'' := env'.render >>= Env.parse | return some "the JSON form does not read back"
      match elaborateBytes env' src main, elaborateBytes env'' src main with
      | .ok b, .ok c => return if a.program == b.program && b.program == c.program then none
                         else some "the programs differ"
      | r, _ => return some s!"pure elaboration failed: {ids r}" },
  completeness,
  { name := "a source statement expression shaped like a compare-exchange loop is a statement expression",
    run := do
      let src := "int f(void); int g(void);\nvoid h(void) { ({ f(); do {} while (!g()); }); }\n"
      let (tu, _, sys) := Syntax.parseTextFull Dialect.default "t.c" src
      let (p, ds) := Elab.elaborate {} sys tu
      if !ds.isEmpty then return some s!"diagnostics: {ds.toList.map (·.message)}"
      let fs := featuresIn p
      return if fs.contains .stmtExpr && !fs.contains .atomics then none else some s!"features {fs}" }
]

/-- One host-compiler run of the probe, as a `ProbeRunner` is asked for it:
the command, the arguments and the standard input. -/
abbrev ProbeCall := String × Array String × Option String

/-- Whether `t` occurs in `s` (the empty string occurs in every string). -/
def hasSub (s t : String) : Bool := t.isEmpty || (s.splitOn t).length > 1

/-- A runner that runs the host compiler as the default one does
(`ExternalCpp.ProbeRunner.default`) and records each run with its output. -/
def recordingRunner (log : IO.Ref (Array (ProbeCall × IO.Process.Output))) :
    ExternalCpp.ProbeRunner := fun cmd args input? => do
  let r ← ExternalCpp.ProbeRunner.default cmd args input?
  if let .ok out := r then log.modify (·.push ((cmd, args, input?), out))
  return r

/-- A runner that starts no process: it records each request in `asked`
and answers it with `answer`, given the arguments without the first `drop`
(the target's flags), from the output recorded for the same arguments and
standard input (any input unless `sameInput`; `none` when there is no
record). -/
def replayRunner (log : Array (ProbeCall × IO.Process.Output)) (asked : IO.Ref (Array ProbeCall))
    (drop : Nat := 0) (sameInput := true)
    (answer : Array String → Option IO.Process.Output → IO (Except String IO.Process.Output) :=
      fun args o => pure (match o with
        | some o => .ok o
        | none => .error s!"no recorded run for {args}")) :
    ExternalCpp.ProbeRunner :=
  fun cmd args input? => do
    asked.modify (·.push (cmd, args, input?))
    let args := args.extract drop args.size
    answer args ((log.find? fun ((_, a, i), _) => a == args && (!sameInput || i == input?)).map (·.2))

/-- A probe's runs and the environment it checked (`recordProbe`). -/
abbrev Recorded := ExternalCpp.CheckedEnv × Array (ProbeCall × IO.Process.Output)

/-- The probe recorded by the first `recordProbe`. -/
initialize recordedProbe : IO.Ref (Option Recorded) ← IO.mkRef none

/-- The probe's runs, recorded from the host compiler (`recordingRunner`),
with the environment that probe checked: recorded once, by the first call,
and reused by the others, so that the suite starts the host compiler for
two probes only (this and the default runner's). -/
def recordProbe : IO (Except String Recorded) := do
  if let some r ← recordedProbe.get then return .ok r
  let log ← IO.mkRef #[]
  match ← ExternalCpp.probeChecked {} (recordingRunner log) with
  | .ok c =>
    let r := (c, ← log.get)
    recordedProbe.set (some r)
    return .ok r
  | .error d => return .error s!"recording probe failed: {d.message} [{d.id}]"

/-- A command that names no host compiler, so that a probe of it that
succeeds started no process of it. -/
def noCC : String := "/nonexistent/lean-cfront-no-cc"

/-- The requests `asked` of a probe for `opts`, checked: nine, with
distinct arguments (the default dialect's runs, which `probe` starts at
once), each for the command `opts.hostCC` with the target's flags
(`Target.ccFlags`) first, and a standard input given to the `-undef` run
alone, one that holds the probe's marker (`probeMarker`). -/
def checkRequests (opts : Options) (asked : Array ProbeCall) : Option String := Id.run do
  let flags := opts.target.ccFlags.toArray
  if asked.size != 9 then return some s!"{asked.size} runs went through the runner, not 9"
  for (cmd, args, input?) in asked do
    if cmd != opts.hostCC then return some s!"a run of '{cmd}', not of '{opts.hostCC}'"
    if args.extract 0 flags.size != flags then return some s!"a run without the target's flags first: {args}"
    let undef := args.contains "-undef" && args.back? == some "-"
    match input? with
    | some i => if !undef || !hasSub i ExternalCpp.probeMarker then
        return some s!"standard input {i.take 40} for {args}"
    | none => if undef then return some "the -undef run had no standard input"
  let distinct := asked.foldl (fun (acc : Array (Array String)) (_, a, _) =>
    if acc.contains a then acc else acc.push a) #[]
  if distinct.size != 9 then return some "a run was asked for twice"
  return none

/-- `ExternalCpp.probe` and `probeChecked` with a runner of the caller's
(`ExternalCpp.ProbeRunner`): every host-compiler run goes through it, and
the target is checked on what it returns. -/
def runnerCases : List TestCase := [
  { name := "probeChecked with a recording runner gives the default runner's environment", run := do
      let plain ← match ← ExternalCpp.probeChecked {} with
        | .ok c => pure c
        | .error d => return some s!"probe failed: {d.message} [{d.id}]"
      let (c, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      if c.env != plain.env then return some "the environments differ"
      return checkRequests {} (log.map (·.1)) },
  { name := "probeChecked with a replaying runner starts no process", run := do
      let (c, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let opts : Options := { hostCC := noCC }
      match ← ExternalCpp.probeChecked opts (replayRunner log asked) with
      | .error d => return some s!"replayed probe failed: {d.message} [{d.id}]"
      | .ok r =>
        if let some e := checkRequests opts (← asked.get) then return some e
        return if r.env == { c.env with compiler := noCC } then none
          else some "the replayed environment differs" },
  { name := "probe runs through the runner with the target's flags first", run := do
      -- A target with flags of its own (`x86_64-linux-ldbl64`), answered
      -- from the default target's runs: the probe completes (the check
      -- would refuse its answers), and every request has the flags first.
      -- The target's probe text names its own macros, so any input is
      -- answered.
      let some t := Target.all.find? (!·.ccFlags.isEmpty) | return some "no target with flags"
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let opts : Options := { hostCC := noCC, target := t }
      match ← ExternalCpp.probe opts (replayRunner log asked (drop := t.ccFlags.length) (sameInput := false)) with
      | .error e => return some s!"probe failed: {e}"
      | .ok _ => return checkRequests opts (← asked.get) },
  { name := "probe tries the dialect's next flag through the runner", run := do
      -- gnu23's first flag refused, its second (`-std=gnu2x`) accepted: the
      -- flag check and the two macro probes for it go through the runner,
      -- with the probe text as the `-undef` run's input. Answered from the
      -- default dialect's runs (gnu17), whatever the input.
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let gnu23 : Dialect := ⟨.c23, true⟩
      let some f1 := gnu23.hostStdFlags[1]? | return some "gnu23 has one flag"
      let f0 := gnu23.hostStdFlags.headD ""
      let sub (args : Array String) := args.map fun a => if a == f0 || a == f1 then "-std=gnu17" else a
      let answer (args : Array String) (_ : Option IO.Process.Output) :
          IO (Except String IO.Process.Output) :=
        if args.contains f0 && args.contains "/dev/null" && !args.contains "-dM" then
          pure (.ok { exitCode := 1, stdout := "", stderr := "unknown standard" })
        else pure (match log.find? (fun ((_, a, _), _) => a == sub args) with
          | some (_, o) => .ok o
          | none => .error s!"no recorded run for {args}")
      match ← ExternalCpp.probe { hostCC := noCC, dialect := gnu23 } (replayRunner log asked (answer := answer)) with
      | .error e => return some s!"probe failed: {e}"
      | .ok env =>
        if env.stdFlag != f1 then return some s!"probed flag {env.stdFlag}"
        let calls ← asked.get
        let has (p : ProbeCall → Bool) := calls.any p
        if !has (fun (_, a, i) => a.contains f1 && a.contains "-o" && i.isNone) then return some "no flag check"
        if !has (fun (_, a, i) => a.contains f1 && a.contains "-undef" && a.back? == some "-" &&
            (i.map (hasSub · ExternalCpp.probeMarker)).getD false) then return some "no -undef run"
        if !has (fun (_, a, i) => a.contains f1 && a.contains "-dM" && i.isNone) then return some "no -dM run"
        return none },
  { name := "probeChecked checks the target on what the runner returns (cpp.target)", run := do
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let native := #["-dM", "-E", "-x", "c", "/dev/null"]
      let asked ← IO.mkRef #[]
      let edited ← IO.mkRef false
      let answer (args : Array String) (o : Option IO.Process.Output) :
          IO (Except String IO.Process.Output) := do
        let some o := o | return .error s!"no recorded run for {args}"
        if args == native then
          let s := o.stdout.replace "#define __SIZEOF_LONG__ 8" "#define __SIZEOF_LONG__ 4"
          if s != o.stdout then edited.set true
          return .ok { o with stdout := s }
        return .ok o
      match ← ExternalCpp.probeChecked { hostCC := noCC } (replayRunner log asked (answer := answer)) with
      | .ok _ => return some "accepted a host that answers for another ABI"
      | .error d =>
        if !(← edited.get) then return some "the native macros were not edited"
        return if d.id == "cpp.target" && hasSub d.message "__SIZEOF_LONG__" then none
          else some s!"{d.id}: {d.message}" },
  { name := "probeChecked reports a run the runner cannot make (cpp.probe)", run := do
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let answer (args : Array String) (o : Option IO.Process.Output) :
          IO (Except String IO.Process.Output) :=
        if args == #["--version"] then pure (.error "runner-cannot-run-this")
        else pure (match o with | some o => .ok o | none => .error s!"no recorded run for {args}")
      match ← ExternalCpp.probeChecked { hostCC := noCC } (replayRunner log asked (answer := answer)) with
      | .ok _ => return some "accepted"
      | .error d =>
        return if d.id == "cpp.probe" && hasSub d.message "runner-cannot-run-this" then none
          else some s!"{d.id}: {d.message}" },
  { name := "probeChecked reports a runner's exception (cpp.probe)", run := do
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let answer (args : Array String) (o : Option IO.Process.Output) :
          IO (Except String IO.Process.Output) := do
        if args == #["--version"] then throw (IO.userError "runner-threw-this")
        return match o with | some o => .ok o | none => .error s!"no recorded run for {args}"
      match ← ExternalCpp.probeChecked { hostCC := noCC } (replayRunner log asked (answer := answer)) with
      | .ok _ => return some "accepted"
      | .error d =>
        return if d.id == "cpp.probe" && hasSub d.message "runner-threw-this" then none
          else some s!"{d.id}: {d.message}" },
  { name := "probeChecked reports a run the runner says failed (cpp.probe)", run := do
      let (_, log) ← match ← recordProbe with | .ok r => pure r | .error e => return some e
      let asked ← IO.mkRef #[]
      let answer (args : Array String) (o : Option IO.Process.Output) :
          IO (Except String IO.Process.Output) :=
        match o with
        | none => pure (.error s!"no recorded run for {args}")
        | some o => pure (.ok (if args == #["-dumpmachine"] then
            { o with exitCode := 1, stderr := "machine-refused-here" } else o))
      match ← ExternalCpp.probeChecked { hostCC := noCC } (replayRunner log asked (answer := answer)) with
      | .ok _ => return some "accepted"
      | .error d =>
        return if d.id == "cpp.probe" && hasSub d.message "-dumpmachine" &&
            hasSub d.message "machine-refused-here" then none
          else some s!"{d.id}: {d.message}" }
]

def suites : List (String × List TestCase) :=
  [("api: pure elaborate", pureCases), ("api: environment JSON", jsonCases),
   ("api: profiles", profileCases), ("api: probe and elaborateIO", ioCases),
   ("api: probe runner", runnerCases)]

end LeanCFrontendTests.ApiTests
