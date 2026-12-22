/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for the minimal variant of the frontend's `<math.h>` (#296;
`Env.minimalMath`, `--minimal-math`):

* the setting, in the options, the environment and its JSON form, the CLI,
  and the predefined macro; the header sets and their directories;
* the header's text in that variant, preprocessed over a stand-in for
  glibc's `<math.h>`: only `isnan` and `signbit` are replaced, on functions
  with no pragma and no builtin, and the stand-in's other macros are left;
* elaboration on the three targets and under a profile that rejects
  `long double`, with no pragma in the program;
* `isnan` and `signbit` through the interpreter on `x86_64-linux` (x87
  `long double`) and `aarch64-linux` (binary128): zeros, denormals, normal
  numbers, infinities and x87 pseudo-denormals, and `signbit` of NaNs and
  of x87 unnormals; `isnan` of a NaN, which reads its payload bytes, on
  the four formats (binary64 `long double` on `x86_64-linux-ldbl64`).

The manifest's member and the record are in `PinnedTests`; GCC's builtins
are compared with the variant in `tests/interp/progs/minimal_math.c` and
`tests/emitc/progs/minimal_math_nan.c`, and `lean.h` is elaborated in it by
`tests/headers/minimal-math.sh` and `tests/embed/run.sh`.
-/

namespace LeanCFrontendTests.MinimalMathTests

open LeanCFrontend LeanCFrontend.Ast

def has (s frag : String) : Bool := (s.splitOn frag).length > 1

/-- A stand-in for glibc's `<math.h>`, which the frontend's includes with
`#include_next`: its own `isnan`, `signbit` and `isinf`. -/
def glibcStub : String :=
  "#define FP_NAN 0\n#define isnan(x) __stub_isnan (x)\n#define signbit(x) __stub_signbit (x)\n" ++
  "#define isinf(x) __stub_isinf (x)\nint __stub_isnan (double);\nint __stub_signbit (double);\n" ++
  "int __stub_isinf (double);\n"

/-- An environment for `t` whose system directory `/sys` holds the stand-in. -/
def envFor (t : Target) (minimal : Bool) (profile : Profile := {}) : Env :=
  { (Env.forTarget t #["/sys"]).addTextFile "/sys/math.h" glibcStub with
    minimalMath := minimal, profile }

def cpp (env : Env) (src : String) : InternalCpp.Result := InternalCpp.runPure env "t.c" src.toUTF8

/-- The names of the frontend's functions the text has, without repeats,
sorted. -/
def frontendNames (s : String) : List String :=
  let parts := (s.splitOn "__lean_cfront_").drop 1
  let names := parts.map fun p => "__lean_cfront_" ++ String.ofList (p.toList.takeWhile fun c => c.isAlphanum || c == '_')
  (names.eraseDups.toArray.qsort (· < ·)).toList

/-- The text without line markers and white space. -/
def squash (s : String) : String :=
  let ls := (s.splitOn "\n").filter (!·.startsWith "#")
  String.ofList (ls.flatMap fun l => l.toList.filter fun c => !c.isWhitespace)

def macroBody (env : Env) (n : String) : Option String :=
  (env.predefined.find? (·.name == n)).map (·.body)

/-- A probed host environment, for the external preprocessor's command. -/
def hostEnv : ExternalCpp.CppEnv :=
  { compiler := "cc", triple := "x86_64-linux-gnu", builtinIncludeDir := "/i",
    systemIncludeDirs := #[], stdFlag := "-std=gnu17", frontendIncludeDir := "/fe" }

def setting : List TestCase :=
  let on := envFor Target.x86_64_linux true
  let off := envFor Target.x86_64_linux false
  [checkEq "the setting predefines the macro, as 1" (macroBody on minimalMathMacro) (some "1"),
   checkEq "without it, the macro is not predefined" (macroBody off minimalMathMacro) none,
   check "the predefined macros differ by that macro alone"
     (((on.predefined.filter fun m => !(off.predefined.any (·.name == m.name))).map (·.name)) ==
       [minimalMathMacro] && off.predefined.all fun m => on.predefined.any (·.name == m.name)),
   check "the setting round-trips through the environment's JSON"
     ((on.render.toOption.bind fun s => (Env.parse s).toOption).map (·.minimalMath) == some true &&
      (off.render.toOption.bind fun s => (Env.parse s).toOption).map (·.minimalMath) == some false),
   check "an environment written before the setting reads as without it"
     (let s := on.render.toOption.getD ""
      let old := s.replace ",\"minimalMath\":true" ""
      old != s && (Env.parse old).toOption.map (·.minimalMath) == some false),
   check "a setting that is not a boolean is refused"
     (let s := on.render.toOption.getD ""
      (Env.parse (s.replace "\"minimalMath\":true" "\"minimalMath\":\"yes\"")).toOption.isNone),
   check "the setting goes from the options to the environment and back"
     ((Env.ofOptions { minimalMath := true }).minimalMath && on.toOptions.minimalMath &&
      !off.toOptions.minimalMath),
   check "the CLI option" (match Cli.parseArgs ["--minimal-math", "a.c"] with
     | .ok cfg => cfg.opts.minimalMath
     | .error _ => false),
   check "the CLI's default is the full header" (match Cli.parseArgs ["a.c"] with
     | .ok cfg => !cfg.opts.minimalMath
     | .error _ => false),
   check "the external preprocessor gets the macro as a -D with the setting only"
     (let a := ExternalCpp.cppArgs hostEnv { minimalMath := true } "t.c"
      let b := ExternalCpp.cppArgs hostEnv {} "t.c"
      a.contains ("-D" ++ minimalMathMacro ++ "=1") && !b.any (has · minimalMathMacro)),
   check "the probe asks the host about the macro too"
     (ExternalCpp.profileMacroNames.contains minimalMathMacro)]

/-- A unit that uses the two macros on every type, and the stand-in's
`isinf`. -/
def useSrc (longDouble : Bool := true) : String :=
  "#include <math.h>\n" ++
  "int a(float f, double d) { return isnan (f) + isnan (d) + !!signbit (f) + !!signbit (d) + isnan (1); }\n" ++
  (if longDouble then "int b(long double l) { return isnan (l) + !!signbit (l); }\n" else "") ++
  "int c(double d) { return isinf (d); }\n"

def header : List TestCase :=
  let t := Target.x86_64_linux
  let rOn := cpp (envFor t true) (useSrc)
  let rOff := cpp (envFor t false) (useSrc)
  [check "preprocessing in the minimal variant succeeds" rOn.ok
     s!"{rOn.diagnostics.toList.map (·.render)}",
   check "it has no pragma, no FENV and no builtin" (!has rOn.text "#pragma" &&
     !has rOn.text "_Pragma" && !has rOn.text "FENV" && !has rOn.text "__builtin")
     rOn.text,
   checkEq "its only functions are isnan and signbit, for each type" (frontendNames rOn.text)
     ["__lean_cfront_isnan", "__lean_cfront_isnanf", "__lean_cfront_isnanl",
      "__lean_cfront_signbit", "__lean_cfront_signbitf", "__lean_cfront_signbitl"],
   check "glibc's isinf is left, and its isnan and signbit are replaced"
     (let sq := squash rOn.text
      has sq "return__stub_isinf(d);" && !has sq "__stub_isnan((" && !has sq "__stub_signbit((" &&
        !has sq "__stub_isnan(f" && !has sq "__stub_signbit(f"),
   check "the full header, by contrast, has the pragmas and builtins" (rOff.ok && has rOff.text "FENV_ACCESS" &&
     has rOff.text "__builtin_inf" && has rOff.text "__lean_cfront_isinf"),
   check "the minimal header's text has no pragma and no builtin"
     (let part := Headers.mathMinimal
      !has part "#pragma" && !has part "__builtin" && has part "#define isnan(x)" &&
        has part "#define signbit(x)" && !has part "#define isinf" && !has part "#define fpclassify"),
   check "the full header does not depend on the setting's macro"
     (!has Headers.math minimalMathMacro),
   check "the minimal set is the full one with math.h replaced"
     (Headers.headersFor false == Headers.headers &&
      (Headers.headersFor true).map (·.1) == Headers.headers.map (·.1) &&
      ((Headers.headersFor true).zip Headers.headers).all fun ((n, a), (_, b)) =>
        if n == "math.h" then a == Headers.mathMinimal && b == Headers.math else a == b),
   check "the two sets have their own directory names, the full one's unchanged"
     (Headers.dirNameFor false == Headers.dirName && Headers.dirNameFor true != Headers.dirName &&
      (Headers.dirNameFor true).startsWith "include-"),
   checkEq "the minimal directory is the sibling of the full one"
     [Headers.minimalSibling "/c/cfrontend/x", Headers.minimalSibling "/c/cfrontend/x/",
      Headers.minimalSibling "x"]
     ["/c/cfrontend/" ++ Headers.dirNameFor true, "/c/cfrontend/" ++ Headers.dirNameFor true,
      Headers.dirNameFor true],
   check "the environment serves the minimal math.h with the setting, and the full one without"
     (let file (e : Env) := (e.lookup (e.frontendIncludeDir ++ "/math.h")).map (·.contents)
      let e := Env.forTarget Target.x86_64_linux #[]
      file { e with minimalMath := true } == some Headers.mathMinimal.toUTF8 &&
        file e == some Headers.math.toUTF8 &&
        file { e with minimalMath := true } != file e),
   { name := "a run with the setting uses the minimal directory, written, and checked as such"
     run := do
       let base ← IO.FS.createTempDir
       try
         let full := (base / Headers.dirName).toString
         let .ok _ ← Headers.materialiseIn full | return some "cannot write the full headers"
         let env : ExternalCpp.CppEnv := { hostEnv with frontendIncludeDir := full }
         let .ok off ← env.forRunWith false (write := true) | return some "refused without the setting"
         if off.frontendIncludeDir != full then return some s!"without the setting: {off.frontendIncludeDir}"
         if ← System.FilePath.pathExists (base / Headers.dirNameFor true) then
           return some "the minimal directory is written without the setting"
         let .ok on ← env.forRunWith true | return some "refused with the setting"
         let want := (base / Headers.dirNameFor true).toString
         if on.frontendIncludeDir != want then return some s!"with the setting: {on.frontendIncludeDir}"
         if ← System.FilePath.pathExists want then return some "written without write"
         let .ok on ← env.forRunWith true (write := true) | return some "refused with write"
         if on.frontendIncludeDir != want then return some s!"with write: {on.frontendIncludeDir}"
         if (← IO.FS.readFile (want ++ "/math.h")) != Headers.mathMinimal then
           return some "the minimal directory's math.h is not the minimal header"
         if (← IO.FS.readFile (full ++ "/math.h")) != Headers.math then
           return some "the full directory's math.h changed"
         if (← ExternalCpp.frontendHeadersCheck want true).isSome then
           return some "the minimal directory is refused as the minimal set"
         if (← ExternalCpp.frontendHeadersCheck want).isNone then
           return some "the minimal directory is accepted as the full set"
         if (← ExternalCpp.frontendHeadersCheck full true).isNone then
           return some "the full directory is accepted as the minimal set"
         let args := ExternalCpp.cppArgs on { minimalMath := true } "t.c"
         unless args.contains want && !args.contains full do
           return some s!"the command line does not search the minimal directory alone: {args}"
         return none
       finally
         IO.FS.removeDirAll base }]

def programOf (env : Env) (src : String) : Except String Program :=
  match elaborate env src with
  | .ok e => .ok e.program
  | .error ds => .error s!"{ds.toList.map (·.render)}"

def elaboration : List TestCase :=
  let cases : List (String × Env × String) :=
    [("x86_64-linux", envFor Target.x86_64_linux true, useSrc),
     ("aarch64-linux", envFor Target.aarch64_linux true, useSrc),
     ("x86_64-linux-ldbl64", envFor Target.x86_64_linux_ldbl64 true, useSrc),
     ("a profile that rejects long double", envFor Target.x86_64_linux true (Profile.ofList [.longDouble]),
       useSrc (longDouble := false))]
  cases.map fun (n, env, src) =>
    { name := s!"elaboration on {n}: no pragma in the program, and the checker accepts it"
      run := pure <| match programOf env src with
        | .error e => some e
        | .ok p =>
          let j := JsonCodec.encodeString p
          if has j "\"kind\":\"pragma\"" || has j "FENV" then some "a pragma in the program"
          else if !(Check.checkWellTyped env.target p matches .ok ()) then some "the checker refuses it"
          else none }

/-! ## The interpreter -/

/-- Lines `isnan signbit` of values built from their bits, then `signbit`
of NaNs; `lv` are the `long double` values, as `{lo, hi}` byte halves,
and `ln` the `long double` NaNs. -/
def interpSrc (lv ln : String) : String :=
  "int printf(const char *, ...);\n#include <math.h>\n" ++
  "static float fb(unsigned int u) { union { unsigned int u; float f; } v = { u }; return v.f; }\n" ++
  "static double db(unsigned long long u) { union { unsigned long long u; double d; } v = { u }; return v.d; }\n" ++
  "static long double lb(unsigned long long lo, unsigned long long hi) {\n" ++
  "  union { long double f; unsigned char c[sizeof(long double)]; } v;\n" ++
  "  for (unsigned i = 0; i < sizeof v.c; i++) v.c[i] = (unsigned char)(i < 8 ? lo >> (8 * i) : hi >> (8 * (i - 8)));\n" ++
  "  return v.f; }\n" ++
  "static const unsigned int fv[] = { 0, 0x80000000u, 1, 0x807fffffu, 0x00800000u, 0x7f7fffffu, 0x7f800000u, 0xff800000u };\n" ++
  "static const unsigned int fn[] = { 0x7fc00000u, 0xffc00001u, 0x7f800001u, 0xff800001u };\n" ++
  "static const unsigned long long dv[] = { 0, 0x8000000000000000ull, 1, 0x800fffffffffffffull, 0x0010000000000000ull,\n" ++
  "  0x7fefffffffffffffull, 0x7ff0000000000000ull, 0xfff0000000000000ull };\n" ++
  "static const unsigned long long dn[] = { 0x7ff8000000000000ull, 0xfff8000000000001ull, 0x7ff0000000000001ull, 0xfff0000000000001ull };\n" ++
  s!"static const unsigned long long lv[][2] = \{ {lv} };\n" ++
  s!"static const unsigned long long ln[][2] = \{ {ln} };\n" ++
  "int main(void) {\n" ++
  "  for (unsigned i = 0; i < 8; i++) { volatile float x = fb(fv[i]); printf(\"%d%d \", isnan(x), signbit(x)); }\n" ++
  "  for (unsigned i = 0; i < 4; i++) { volatile float x = fb(fn[i]); printf(\"s%d \", signbit(x)); }\n" ++
  "  for (unsigned i = 0; i < 8; i++) { volatile double x = db(dv[i]); printf(\"%d%d \", isnan(x), signbit(x)); }\n" ++
  "  for (unsigned i = 0; i < 4; i++) { volatile double x = db(dn[i]); printf(\"s%d \", signbit(x)); }\n" ++
  "  for (unsigned i = 0; i < sizeof lv / sizeof lv[0]; i++) { volatile long double x = lb(lv[i][0], lv[i][1]); printf(\"%d%d \", isnan(x), signbit(x)); }\n" ++
  "  for (unsigned i = 0; i < sizeof ln / sizeof ln[0]; i++) { volatile long double x = lb(ln[i][0], ln[i][1]); printf(\"s%d \", signbit(x)); }\n" ++
  "  return 0; }\n"

/-- The float and double part of the expected output. -/
def fdWant : String := "00 01 00 01 00 00 00 01 s0 s1 s0 s1 00 01 00 01 00 00 00 01 s0 s1 s0 s1 "

/-- The observations of `src` on `t`, rendered as `outcome|stdout`. -/
def observe (t : Target) (src : String) : List String :=
  match programOf (envFor t true) src with
  | .error e => [s!"does not elaborate: {e}"]
  | .ok p => (Interp.run p t {}).observations.toList.map fun o =>
      o.outcome.render ++ "|" ++ String.fromUTF8! o.stdout

/-- `isnan` of a NaN of type `ty` built from the bits `init`. -/
def nanSrc (ty init : String) : String :=
  "#include <math.h>\n" ++
  s!"int main(void) \{ union \{ {ty} f; unsigned char c[sizeof({ty})]; } v; {init} volatile {ty} x = v.f; return isnan(x) != 0; }\n"

def interp : List TestCase :=
  [checkEq "x86-64: isnan and signbit of numbers, signbit of NaNs (x87 long double)"
     (observe Target.x86_64_linux (interpSrc
       ("{0, 0}, {0, 0x8000}, {1, 0}, {0x8000000000000000ull, 0x3fff}, {0xffffffffffffffffull, 0xfffe}, " ++
        "{0x8000000000000000ull, 0x7fff}, {0x8000000000000000ull, 0xffff}, {0x8000000000000000ull, 0}, " ++
        "{0xffffffffffffffffull, 0x8000}")
       ("{0xc000000000000000ull, 0xffff}, {0xc000000000000001ull, 0x7fff}, {0x4000000000000000ull, 0x3fff}, " ++
        "{0, 0xffff}")))
     ["exit 0|" ++ fdWant ++ "00 01 00 00 01 00 01 00 01 s1 s0 s0 s1 "],
   checkEq "AArch64: isnan and signbit of numbers, signbit of NaNs (binary128 long double)"
     (observe Target.aarch64_linux (interpSrc
       ("{0, 0}, {0, 0x8000000000000000ull}, {1, 0}, {0, 0x3fff000000000000ull}, " ++
        "{0xffffffffffffffffull, 0xfffeffffffffffffull}, {0, 0x7fff000000000000ull}, {0, 0xffff000000000000ull}")
       "{1, 0xffff000000000000ull}, {0, 0x7fff800000000000ull}, {0, 0xffff000000000001ull}"))
     ["exit 0|" ++ fdWant ++ "00 01 00 00 01 00 01 s1 s0 s1 "],
   checkEq "x86_64-linux-ldbl64: binary64 long double"
     (observe Target.x86_64_linux_ldbl64 (interpSrc
       "{0, 0}, {0x8000000000000000ull, 0}, {1, 0}, {0x7ff0000000000000ull, 0}, {0xfff0000000000000ull, 0}"
       "{0x7ff8000000000000ull, 0}, {0xfff0000000000001ull, 0}"))
     ["exit 0|" ++ fdWant ++ "00 01 00 00 01 s0 s1 "]] ++
  ([("float", "float", "v.c[0] = 1; v.c[1] = 0; v.c[2] = 0xc0; v.c[3] = 0x7f;"),
    ("double", "double", "for (int i = 0; i < 6; i++) v.c[i] = 0; v.c[6] = 0xf8; v.c[7] = 0x7f;"),
    ("x87 long double", "long double", "for (int i = 0; i < 16; i++) v.c[i] = 0; v.c[7] = 0xc0; v.c[8] = 0xff; v.c[9] = 0x7f;")].map
    fun (n, ty, init) =>
      checkEq s!"isnan of a {n} NaN reads its payload bytes"
        (observe Target.x86_64_linux (nanSrc ty init)) ["exit 1|"]) ++
  [checkEq "isnan of a binary128 NaN reads its payload bytes"
     (observe Target.aarch64_linux (nanSrc "long double"
        "for (int i = 0; i < 16; i++) v.c[i] = 0; v.c[0] = 1; v.c[14] = 0xff; v.c[15] = 0x7f;")) ["exit 1|"],
   checkEq "isnan of a binary64 long double NaN reads its payload bytes (x86_64-linux-ldbl64)"
     (observe Target.x86_64_linux_ldbl64 (nanSrc "long double"
        "for (int i = 0; i < 8; i++) v.c[i] = 0; v.c[0] = 1; v.c[6] = 0xf0; v.c[7] = 0xff;")) ["exit 1|"]]

def suites : List (String × List TestCase) :=
  [("minimal math.h", setting ++ header ++ elaboration ++ interp)]

end LeanCFrontendTests.MinimalMathTests
