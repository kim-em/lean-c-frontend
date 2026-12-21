/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend
import LeanCFrontendTests.Harness

/-! Unit tests for the milestone-1 skeleton. -/

namespace LeanCFrontendTests.Skeleton
open LeanCFrontend

def t := Target.x86_64_linux

def find (d : Dialect) (n : String) : Option String :=
  (predefinedMacros t d).find? (·.name == n) |>.map (·.body)

def dialectTests : List TestCase :=
  Dialect.all.map (fun d => checkEq s!"parse (name {d})" (Dialect.parse? d.name) (some d)) ++
  [checkEq "default is gnu17" Dialect.default.name "gnu17",
   checkEq "c18 synonym" (Dialect.parse? "c18") (some ⟨.c17, false⟩),
   checkEq "gnu2x synonym" (Dialect.parse? "gnu2x") (some ⟨.c23, true⟩),
   checkEq "unknown" (Dialect.parse? "c89") none,
   checkEq "c9x synonym" (Dialect.parse? "c9x") (some ⟨.c99, false⟩),
   checkEq "gnu99" (Dialect.parse? "gnu99") (some ⟨.c99, true⟩),
   checkEq "C99 version" (Dialect.stdcVersion ⟨.c99, false⟩) 199901,
   checkEq "host flags c99" (Dialect.hostStdFlags ⟨.c99, false⟩) ["-std=c99"],
   checkEq "no __STDC_UTF_16__ in c99"
     ((standardMacros ⟨.c99, false⟩).find? (·.name == "__STDC_UTF_16__") |>.map (·.body)) none,
   checkEq "__STDC_UTF_16__ in gnu99, as GCC"
     ((standardMacros ⟨.c99, true⟩).find? (·.name == "__STDC_UTF_16__") |>.map (·.body)) (some "1"),
   checkEq "C11 version" (Dialect.stdcVersion ⟨.c11, true⟩) 201112,
   checkEq "C17 version" (Dialect.stdcVersion ⟨.c17, false⟩) 201710,
   checkEq "C23 version" (Dialect.stdcVersion ⟨.c23, false⟩) 202311,
   checkEq "host flags c23" (Dialect.hostStdFlags ⟨.c23, false⟩) ["-std=c23", "-std=c2x"],
   checkEq "host flags gnu17" (Dialect.hostStdFlags ⟨.c17, true⟩) ["-std=gnu17"],
   checkEq "standard __STDC_VERSION__ in c23"
     ((standardMacros ⟨.c23, true⟩).find? (·.name == "__STDC_VERSION__") |>.map (·.body))
     (some "202311L")]

def targetTests : List TestCase :=
  [checkEq "int max" (t.intMax .int) 2147483647,
   checkEq "uint max" (t.intMax .uint) 4294967295,
   checkEq "long max" (t.intMax .long) 9223372036854775807,
   checkEq "ullong max" (t.intMax .ullong) 18446744073709551615,
   checkEq "char min (signed)" (t.intMin .char) (-128),
   checkEq "uchar min" (t.intMin .uchar) 0,
   checkEq "bool max" (t.intMax .bool) 1,
   check "LP64" t.isLP64,
   checkEq "long double size" (t.floatLayout .longDouble) ⟨16, 16⟩,
   checkEq "long double format" (t.floatFormat .longDouble) .x87Extended,
   check "lock-free 8" (t.isLockFree 8),
   check "not lock-free 16" (!t.isLockFree 16),
   checkEq "by name" ((Target.byName? "x86_64-linux").map (·.name)) (some "x86_64-linux"),
   checkEq "rank long vs llong" (decide (IntKind.long.rank < IntKind.llong.rank)) true,
   check "same facts as itself" (t.sameFacts t),
   check "a field changed" (!t.sameFacts { t with charSigned := false }),
   check "a function-valued field changed"
     (!t.sameFacts { t with intN := fun n => if n == 8 then .char else t.intN n }),
   check "a renamed copy" (!t.sameFacts { t with name := "other" }),
   check "another array object alignment" (!t.sameFacts { t with arrayObjectAlign := (32, 32) })]

def macroTests : List TestCase :=
  (Dialect.all.map fun d =>
    let names := (predefinedMacros t d).map (·.name)
    check s!"no duplicate macros [{d}]" (names.eraseDups.length == names.length)) ++
  [checkEq "__STRICT_ANSI__ in c17" (find ⟨.c17, false⟩ "__STRICT_ANSI__") (some "1"),
   checkEq "no __STRICT_ANSI__ in gnu17" (find Dialect.default "__STRICT_ANSI__") none,
   checkEq "linux only in GNU modes" (find ⟨.c11, false⟩ "linux") none,
   checkEq "linux in gnu11" (find ⟨.c11, true⟩ "linux") (some "1"),
   checkEq "__STDC_NO_COMPLEX__" (find Dialect.default "__STDC_NO_COMPLEX__") none,
   checkEq "__STDC_NO_VLA__" (find Dialect.default "__STDC_NO_VLA__") none,
   checkEq "__STDC_NO_ATOMICS__" (find Dialect.default "__STDC_NO_ATOMICS__") none,
   checkEq "__STDC_NO_THREADS__" (find Dialect.default "__STDC_NO_THREADS__") none,
   checkEq "__STDC_NO_VLA__ without VLAs"
     ((predefinedMacros t Dialect.default { Features.current with vla := false }).find?
       (·.name == "__STDC_NO_VLA__") |>.isSome) true,
   checkEq "__INT_MAX__" (find Dialect.default "__INT_MAX__") (some "0x7fffffff"),
   checkEq "__SIZE_MAX__" (find Dialect.default "__SIZE_MAX__") (some "0xffffffffffffffffUL"),
   checkEq "__SIZE_TYPE__" (find Dialect.default "__SIZE_TYPE__") (some "long unsigned int"),
   checkEq "__WCHAR_MIN__" (find Dialect.default "__WCHAR_MIN__") (some "(-__WCHAR_MAX__ - 1)"),
   checkEq "__CHAR_UNSIGNED__ absent" (find Dialect.default "__CHAR_UNSIGNED__") none,
   checkEq "__INT64_C" ((predefinedMacros t Dialect.default).find? (·.name == "__INT64_C"))
     (some { name := "__INT64_C", params := some ["c"], body := "c ## L" }),
   checkEq "__UINT16_C" ((predefinedMacros t Dialect.default).find? (·.name == "__UINT16_C")
       |>.map (·.body)) (some "c"),
   checkEq "-D argument" ({ name := "F", params := some ["a", "b"], body := "a+b" } :
       MacroDef).toDefineArg "F(a, b)=a+b",
   checkEq "__DBL_MAX__ is a double constant" (find Dialect.default "__DBL_MAX__")
     (some "1.79769313486231570814527423731704357e+308"),
   checkEq "__FLT_MAX__" (find Dialect.default "__FLT_MAX__")
     (some "3.40282346638528859811704183484516925e+38F"),
   checkEq "__LDBL_MANT_DIG__" (find Dialect.default "__LDBL_MANT_DIG__") (some "64"),
   checkEq "__FLT_MIN_EXP__" (find Dialect.default "__FLT_MIN_EXP__") (some "(-125)"),
   checkEq "bool width" (t.intWidth .bool) 1,
   checkEq "bool max" (t.intMax .bool) 1,
   checkEq "__BOOL_WIDTH__ (Clang's <limits.h>)" (find Dialect.default "__BOOL_WIDTH__") (some "1"),
   checkEq "__LLONG_WIDTH__ (Clang's <limits.h>)" (find ⟨.c23, false⟩ "__LLONG_WIDTH__")
     (some "64"),
   checkEq "__CHAR8_TYPE__ in c23" (find ⟨.c23, false⟩ "__CHAR8_TYPE__") (some "unsigned char"),
   checkEq "no __CHAR8_TYPE__ in c17" (find ⟨.c17, false⟩ "__CHAR8_TYPE__") none]

def sampleSearch : String :=
  String.intercalate "\n" ["ignoring nonexistent directory \"/x\"",
    "#include \"...\" search starts here:", "#include <...> search starts here:",
    " /usr/lib/gcc/x/13/include", " /usr/local/include", " /usr/include",
    "End of search list.", ""]

/-- The native macros of a host compiler for the target: ours, restricted to
the ABI macros that `validateTarget` compares. -/
def nativeOk : Array (String × String) :=
  ((predefinedMacros t Dialect.default).filter fun m =>
    (ExternalCpp.abiMacroNames t).contains m.name).toArray.map fun m => (m.name, m.body)

def env : ExternalCpp.CppEnv :=
  { compiler := "cc", version := "v", triple := "x86_64-linux-gnu",
    builtinIncludeDir := "/b", systemIncludeDirs := #["/b", "/usr/include"],
    nativeMacros := nativeOk, stdFlag := "-std=gnu17",
    -- A host that keeps the standard macros under `-undef`, with our values.
    undefKept := (standardMacros Dialect.default).toArray.map fun m =>
      (m.name, ExternalCpp.stringise m.body) }

/-- What a `-mx32` wrapper reports. -/
def nativeX32 : Array (String × String) :=
  (nativeOk.filter fun (n, _) => n != "__LP64__" && n != "_LP64").map (fun (n, b) =>
    if n == "__SIZEOF_POINTER__" || n == "__SIZEOF_LONG__" then (n, "4") else (n, b)) ++
  #[("__ILP32__", "1"), ("_ILP32", "1")]

def a64 := Target.aarch64_linux

def findA (d : Dialect) (n : String) : Option String :=
  (predefinedMacros a64 d).find? (·.name == n) |>.map (·.body)

/-- The AArch64 native macros that `validateTarget` compares. -/
def nativeA64 : Array (String × String) :=
  ((predefinedMacros a64 Dialect.default).filter fun m =>
    (ExternalCpp.abiMacroNames a64).contains m.name).toArray.map fun m => (m.name, m.body)

/-- A probed AArch64 cross compiler with the given native macros. -/
def envA64 (native : Array (String × String)) : ExternalCpp.CppEnv :=
  { env with triple := "aarch64-linux-gnu", nativeMacros := native }

/-- `struct { char a; int : 0; char b; }`, optionally packed, under an ABI's
rules: (size, align, offset of b). -/
def zeroWidthLayout (abi : Layout.LayoutAbi) (packed : Bool) : Nat × Nat × Nat :=
  let r := Layout.layout { isUnion := false, packed, abi, fields :=
    [{ size := 1, natAlign := 1 }, { size := 4, natAlign := 4, bitWidth := some 0, named := false },
     { size := 1, natAlign := 1 }] }
  (r.size, r.align, (r.placements[2]?.map (·.start / 8)).getD 0)

def aarch64Tests : List TestCase :=
  (Dialect.all.map fun d =>
    let names := (predefinedMacros a64 d).map (·.name)
    check s!"no duplicate aarch64 macros [{d}]" (names.eraseDups.length == names.length)) ++
  [checkEq "by name" ((Target.byName? "aarch64-linux").map (·.name)) (some "aarch64-linux"),
   checkEq "zero-width bit-field, System V" (zeroWidthLayout .sysv false) (5, 1, 4),
   checkEq "zero-width bit-field, AAPCS64" (zeroWidthLayout .aapcs64 false) (8, 4, 4),
   checkEq "zero-width bit-field, packed AAPCS64" (zeroWidthLayout .aapcs64 true) (8, 4, 4),
   check "LP64" a64.isLP64,
   checkEq "char unsigned" (a64.intMin .char) 0,
   checkEq "char max" (a64.intMax .char) 255,
   checkEq "wchar_t unsigned int" a64.wcharT .uint,
   checkEq "long double size" (a64.floatLayout .longDouble) ⟨16, 16⟩,
   checkEq "long double format" (a64.floatFormat .longDouble) .binary128,
   checkEq "va_list" a64.vaList .aapcs64,
   checkEq "layout rules" a64.compositeLayout .aapcs64,
   check "not lock-free 16" (!a64.isLockFree 16),
   checkEq "__aarch64__" (findA Dialect.default "__aarch64__") (some "1"),
   checkEq "no __x86_64__" (findA Dialect.default "__x86_64__") none,
   checkEq "__CHAR_UNSIGNED__" (findA ⟨.c11, false⟩ "__CHAR_UNSIGNED__") (some "1"),
   checkEq "__WCHAR_TYPE__" (findA Dialect.default "__WCHAR_TYPE__") (some "unsigned int"),
   checkEq "__WCHAR_MIN__" (findA Dialect.default "__WCHAR_MIN__") (some "0U"),
   checkEq "__WCHAR_MAX__" (findA Dialect.default "__WCHAR_MAX__") (some "0xffffffffU"),
   checkEq "__LDBL_MANT_DIG__" (findA Dialect.default "__LDBL_MANT_DIG__") (some "113"),
   checkEq "__DECIMAL_DIG__" (findA Dialect.default "__DECIMAL_DIG__") (some "36"),
   checkEq "16-byte __sync CAS with atomics"
     ((predefinedMacros a64 Dialect.default { Features.current with atomics := true }).find?
       (·.name == "__GCC_HAVE_SYNC_COMPARE_AND_SWAP_16") |>.map (·.body)) (some "1"),
   checkEq "no 16-byte __sync CAS on x86-64"
     ((predefinedMacros t Dialect.default { Features.current with atomics := true }).find?
       (·.name == "__GCC_HAVE_SYNC_COMPARE_AND_SWAP_16") |>.isSome) false,
   checkEq "va_list composite"
     ((fun (c, arr) => (c.size, c.align, c.members.size, arr)) (Elab.vaListComposite a64))
     (32, 8, 5, false),
   checkEq "x86-64 va_list composite"
     ((fun (c, arr) => (c.size, c.align, c.members.size, arr)) (Elab.vaListComposite t))
     (24, 8, 4, true),
   checkEq "aarch64 target accepted"
     (ExternalCpp.validateTarget (envA64 nativeA64) a64 |>.isOk) true,
   checkEq "x86-64 compiler rejected for aarch64"
     (ExternalCpp.validateTarget env a64 |>.isOk) false,
   checkEq "signed char rejected for aarch64"
     (ExternalCpp.validateTarget (envA64 (nativeA64.filter (fun m => m.1 != "__CHAR_UNSIGNED__")))
       a64 |>.isOk) false,
   checkEq "x87 long double rejected for aarch64"
     (ExternalCpp.validateTarget (envA64 (nativeA64.map fun (n, b) =>
       if n == "__LDBL_MANT_DIG__" then (n, "64") else (n, b))) a64 |>.isOk) false,
   checkEq "short enums (-fshort-enums) rejected for aarch64"
     (ExternalCpp.validateTarget (envA64 (nativeA64.map fun (n, b) =>
       if n == "__ARM_SIZEOF_MINIMAL_ENUM" then (n, "1") else (n, b))) a64 |>.isOk) false]

def adjacent (args : Array String) (a b : String) : Bool :=
  (List.range args.size).any fun i => args[i]? == some a && args[i+1]? == some b

def idxIn (args : Array String) (s : String) : Nat := (args.findIdx? (· == s)).getD 100000

def diag (l : String) := (ExternalCpp.parseHostDiagnostic l).map
  fun d => (d.id, d.range.map (·.start), d.message)

def cppTests : List TestCase :=
  let args := ExternalCpp.cppArgs env
    { macros := #[.define "A=1", .undef "B"], includeDirs := #["inc"],
      preIncludes := #["pre.h"] } "f.c"
  let idx (s : String) := args.findIdx? (· == s)
  [checkEq "search list" (ExternalCpp.parseSearchList sampleSearch)
     #["/usr/lib/gcc/x/13/include", "/usr/local/include", "/usr/include"],
   checkEq "shell quote plain" (ExternalCpp.shellQuote "-D__X__=1") "-D__X__=1",
   checkEq "shell quote space" (ExternalCpp.shellQuote "-D__T__=long int") "'-D__T__=long int'",
   checkEq "shell quote quote" (ExternalCpp.shellQuote "a'b") "'a'\\''b'",
   checkEq "shell quote empty" (ExternalCpp.shellQuote "") "''",
   checkEq "first args" (args.toList.take 6) ["-E", "-x", "c", "-std=gnu17", "-undef", "-nostdinc"],
   checkEq "file last" args.back? (some "f.c"),
   check "isystem in order" ((idx "/b").getD 0 < (idx "/usr/include").getD 0 && (idx "/b").isSome),
   check "user -D after predefined"
     ((idx "-D__GNUC__=4").getD 1000 < (idx "-DA=1").getD 0),
   check "-D before -U in order" ((idx "-DA=1").getD 1000 < (idx "-UB").getD 0),
   check "-I separate" (adjacent args "-I" "inc"),
   check "caret off" (args.contains "-fno-diagnostics-show-caret"),
   check "no __STDC_VERSION__ when host agrees"
     (!(args.any (·.startsWith "-D__STDC_VERSION__"))),
   check "__STDC_VERSION__ when host lacks it"
     ((ExternalCpp.cppArgs { env with undefKept := #[] } {} "f.c").contains
       "-D__STDC_VERSION__=201710L"),
   check "-include after macros" ((idx "-UB").getD 1000 < (idx "-include").getD 0),
   checkEq "target ok" (ExternalCpp.validateTarget env t |>.isOk) true,
   checkEq "target wrong arch"
     (ExternalCpp.validateTarget { env with triple := "aarch64-linux-gnu" } t |>.isOk) false,
   checkEq "target x32 ABI rejected"
     (ExternalCpp.validateTarget { env with nativeMacros := nativeX32 } t |>.isOk) false,
   checkEq "target unsigned char rejected"
     (ExternalCpp.validateTarget { env with nativeMacros := nativeOk.push ("__CHAR_UNSIGNED__", "1") }
       t |>.isOk) false,
   checkEq "target binary128 long double rejected"
     (ExternalCpp.validateTarget { env with nativeMacros := nativeOk.map fun (n, b) =>
       if n == "__LDBL_MANT_DIG__" then (n, "113") else (n, b) } t |>.isOk) false,
   check "long double format is an ABI macro" (nativeOk.contains ("__LDBL_MANT_DIG__", "64")),
   checkEq "target without native macros rejected"
     (ExternalCpp.validateTarget { env with nativeMacros := #[] } t |>.isOk) false,
   checkEq "search path split" (ExternalCpp.splitSearchPath "/a::/b:") #["/a", ".", "/b", "."],
   checkEq "search path empty" (ExternalCpp.splitSearchPath "") #[],
   checkEq "stringise" (ExternalCpp.stringise "long  unsigned int") "\"long unsigned int\"",
   checkEq "stringise quotes" (ExternalCpp.stringise "\"a\\b\"") "\"\\\"a\\\\b\\\"\"",
   checkEq "undef probe output"
     (ExternalCpp.parseUndefProbe "\n__lean_cfront_probe__ \"__STDC__\" \"1\"\n")
     #[("__STDC__", "\"1\"")],
   checkEq "macro kept when equal"
     (ExternalCpp.macroAction { env with undefKept := #[("__FLT_EVAL_METHOD__", "\"0\"")] }
       { name := "__FLT_EVAL_METHOD__", body := "0" }) .keep,
   checkEq "macro redefined when different"
     (ExternalCpp.macroAction { env with undefKept := #[("__STDC_VERSION__", "\"202000L\"")] }
       { name := "__STDC_VERSION__", body := "202311L" }) .redefine,
   check "redefinition passed with -D (GCC)"
     (let a := ExternalCpp.cppArgs { env with undefKept := #[("__STDC_VERSION__", "\"202000L\"")] }
        { dialect := ⟨.c23, false⟩ } "f.c"
      a.contains "-D__STDC_VERSION__=202311L" && !a.contains "-U__STDC_VERSION__"),
   check "redefinition passed with -U -D (Clang)"
     (let e : ExternalCpp.CppEnv :=
        { env with family := .clang, undefKept := #[("__STDC_VERSION__", "\"202000L\"")] }
      let a := ExternalCpp.cppArgs e { dialect := ⟨.c23, false⟩ } "f.c"
      idxIn a "-U__STDC_VERSION__" + 1 == idxIn a "-D__STDC_VERSION__=202311L" &&
        a.contains "-fno-caret-diagnostics"),
   check "kept macro not passed"
     (!(ExternalCpp.cppArgs { env with undefKept := #[("__FLT_EVAL_METHOD__", "\"0\"")] } {} "f.c"
       |>.any (·.startsWith "-D__FLT_EVAL_METHOD__"))),
   checkEq "@file operand" (ExternalCpp.cppArgs env {} "@x.c").back? (some "./@x.c"),
   checkEq "absolute operand" (ExternalCpp.cppArgs env {} "/t/@x.c").back? (some "/t/@x.c"),
   check "@ include dir and pre-include"
     (let a := ExternalCpp.cppArgs env { includeDirs := #["@d"], preIncludes := #["@p.h"] } "f.c"
      adjacent a "-I" "./@d" && adjacent a "-include" "./@p.h"),
   check "empty -I operand kept"
     (let a := ExternalCpp.cppArgs env { includeDirs := #[""] } "f.c"
      adjacent a "-I" "" && a.back? == some "f.c"),
   check "empty -D operand kept"
     (let a := ExternalCpp.cppArgs env { macros := #[.define ""] } "f.c"
      adjacent a "-D" "" && a.back? == some "f.c"),
   check "CPATH after user -I"
     (let a := ExternalCpp.cppArgs { env with cpathDirs := #["/cp"] } { includeDirs := #["/u"] } "f.c"
      idxIn a "-U_FORTIFY_SOURCE" < idxIn a "/u" && idxIn a "/u" < idxIn a "/cp" &&
        adjacent a "-I" "/cp"),
   check "C_INCLUDE_PATH before system dirs"
     (let a := ExternalCpp.cppArgs { env with cIncludePathDirs := #["/cip"] } {} "f.c"
      adjacent a "-isystem" "/cip" && idxIn a "/cip" < idxIn a "/b"),
   check "frontend headers after C_INCLUDE_PATH, before system dirs"
     (let a := ExternalCpp.cppArgs
        { env with cIncludePathDirs := #["/cip"], frontendIncludeDir := "/own" } {} "f.c"
      adjacent a "-isystem" "/own" && idxIn a "/cip" < idxIn a "/own" && idxIn a "/own" < idxIn a "/b"),
   check "no frontend header dir when there is none"
     (!(ExternalCpp.cppArgs env {} "f.c").contains ""),
   check "operands starting with - are paths"
     (let a := ExternalCpp.cppArgs { env with cpathDirs := #["-"], cIncludePathDirs := #["-c"] }
        { includeDirs := #["-i"], preIncludes := #["-p.h"] } "f.c"
      adjacent a "-I" "./-" && adjacent a "-isystem" "./-c" && adjacent a "-I" "./-i" &&
        adjacent a "-include" "./-p.h" && !a.contains "-"),
   checkEq "standard input operand" (ExternalCpp.cppArgs env {} "-").back? (some "-"),
   check "printed command with = in the compiler"
     (((ExternalCpp.cppCommandLine { env with compiler := "./cc=local" } {} "f.c").splitOn
       "LC_ALL=C sh -c 'exec \"$@\"' sh ./cc=local -E ").length == 2),
   check "printed command without = in the compiler"
     (((ExternalCpp.cppCommandLine env {} "f.c").splitOn "LC_ALL=C cc -E ").length == 2),
   check "child env" (ExternalCpp.childEnv.contains ("LC_ALL", some "C") &&
     ["LANG", "LANGUAGE", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH"].all
       fun v => ExternalCpp.childEnv.contains (v, none)),
   check "printed command has the environment"
     ((ExternalCpp.cppCommandLine env {} "f.c").startsWith "env -u LANG -u LANGUAGE -u CPATH"),
   check "line marker" (isLineMarker "# 1 \"a.c\"" && isLineMarker "# 12 \"<built-in>\" 1 3"),
   check "line marker without file" (isLineMarker "# 7"),
   check "line marker with escaped quote" (isLineMarker "# 3 \"a\\\"b.c\" 2"),
   check "expanded # is not a marker" (!isLineMarker " # 123 foo" && !isLineMarker "# 123 foo"),
   check "unquoted name is not a marker" (!isLineMarker "# 3 a.c"),
   check "bad flags" (!isLineMarker "# 3 \"a.c\" x"),
   check "macro-expanded marker look-alike is not empty" (!isEmptyTranslationUnit " # 123 foo\n"),
   checkEq "host diagnostic"
     ((ExternalCpp.parseHostDiagnostic "a.c:3:9: error: #error boom").map
       fun d => (d.id, d.severity, d.range.map (·.start), d.message))
     (some ("cpp.error", .error, some ⟨"a.c", 3, 9, 0⟩, "#error boom")),
   checkEq "host diagnostic, context line" (ExternalCpp.parseHostDiagnostic "   62 | # error") none,
   checkEq "excerpt with severity words" (diag "    2 | #warning Note: error: example") none,
   checkEq "excerpt with a location" (diag "    1 | #error a.c:1:2: error: b") none,
   checkEq "clang excerpt" (diag "#warning Note: error: example") none,
   checkEq "include context" (diag "In file included from /usr/include/stdio.h:27,") none,
   checkEq "count line" (diag "1 warning generated.") none,
   checkEq "severity words in message"
     (diag "w.c:1:2: warning: #warning Note: error: example")
     (some ("cpp.warning", some ⟨"w.c", 1, 2, 0⟩, "#warning Note: error: example")),
   checkEq "file name containing ': '" (diag "a: error: b.c:2:3: error: #error x")
     (some ("cpp.error", some ⟨"a: error: b.c", 2, 3, 0⟩, "#error x")),
   checkEq "line without column" (diag "f.c:7: warning: w")
     (some ("cpp.warning", some ⟨"f.c", 7, 0, 0⟩, "w")),
   checkEq "fatal error" (diag "f.c:1:10: fatal error: x.h: No such file or directory")
     (some ("cpp.error", some ⟨"f.c", 1, 10, 0⟩, "x.h: No such file or directory")),
   checkEq "driver warning naming a location"
     (diag "cc1: warning: not-a-dir:3: error: huh: not a directory")
     (some ("cpp.warning", none, "cc1: not-a-dir:3: error: huh: not a directory")),
   checkEq "driver line of the host compiler's own name"
     ((ExternalCpp.parseHostDiagnostic "x32cc: warning: a.c:1:2: error: b" "x32cc").map
       fun d => (d.id, d.range.map (·.start), d.message))
     (some ("cpp.warning", none, "x32cc: a.c:1:2: error: b")),
   checkEq "empty message" (diag "f.c:1:2: error:")
     (some ("cpp.error", some ⟨"f.c", 1, 2, 0⟩, "")),
   checkEq "empty message with trailing space" (diag "f.c:1:2: error: ")
     (some ("cpp.error", some ⟨"f.c", 1, 2, 0⟩, "")),
   checkEq "file name starting with a space" (diag " leading.c:2:2: error: #error x")
     (some ("cpp.error", some ⟨" leading.c", 2, 2, 0⟩, "#error x")),
   checkEq "context line ending in a colon" (diag "In file included from a.c:1:") none,
   checkEq "driver line" (diag "cc1: error: bad option")
     (some ("cpp.error", none, "cc1: bad option")),
   checkEq "command-line line" (diag "<command-line>: warning: \"X\" redefined")
     (some ("cpp.warning", none, "<command-line>: \"X\" redefined")),
   checkEq "bare severity" (diag "error: invalid value 'c23' in '-std=c23'")
     (some ("cpp.error", none, "invalid value 'c23' in '-std=c23'")),
   checkEq "file name starting with a severity word"
     (diag "warning: generated.c:20:2: error: #error x")
     (some ("cpp.error", some ⟨"warning: generated.c", 20, 2, 0⟩, "#error x")),
   checkEq "file name starting with 'note'" (diag "note: n.c:3:1: warning: w")
     (some ("cpp.warning", some ⟨"note: n.c", 3, 1, 0⟩, "w")),
   checkEq "located in a known file whose name looks like a driver prefix"
     ((ExternalCpp.parseHostDiagnostic "cc: error: generated.c:20:2: warning: #warning x [-Wcpp]"
         "cc" #["a.c", "cc: error: generated.c"]).map
       fun d => (d.id, d.range.map (·.start), d.message))
     (some ("cpp.warning", some ⟨"cc: error: generated.c", 20, 2, 0⟩, "#warning x [-Wcpp]")),
   checkEq "driver prefix when the file is not known"
     ((ExternalCpp.parseHostDiagnostic "cc: error: generated.c:20:2: warning: #warning x"
         "cc" #["a.c"]).map fun d => (d.id, d.range.map (·.start)))
     (some ("cpp.error", none)),
   checkEq "driver warning with known files"
     ((ExternalCpp.parseHostDiagnostic "cc1: warning: not-a-dir:3: error: huh: not a directory"
         "cc" #["a.c", "<built-in>", "<command-line>"]).map fun d => (d.id, d.range.map (·.start)))
     (some ("cpp.warning", none)),
   checkEq "located in a known file whose name looks like a source excerpt"
     ((ExternalCpp.parseHostDiagnostic "  27 | warn.c:1:2: error: #error hello" "cc"
         #["  27 | warn.c"]).map fun d => (d.id, d.range.map (·.start), d.message))
     (some ("cpp.error", some ⟨"  27 | warn.c", 1, 2, 0⟩, "#error hello")),
   checkEq "excerpt-like name when the file is not known"
     (ExternalCpp.parseHostDiagnostic "  27 | warn.c:1:2: error: #error hello" "cc" #["a.c"]) none,
   checkEq "line marker file" (ExternalCpp.lineMarkerFile? "# 20 \"cc: error: generated.c\"")
     (some "cc: error: generated.c"),
   checkEq "line marker file with flags and escapes"
     (ExternalCpp.lineMarkerFile? "# 5 \"q\\\"x\\\\y\\tz.c\" 1 3") (some "q\"x\\y\tz.c"),
   checkEq "line marker file with octal escapes"
     (ExternalCpp.lineMarkerFile? "# 1 \"\\344\\270\\255.c\"") (some "中.c"),
   checkEq "line marker file with a newline (GCC's \\n)"
     (ExternalCpp.lineMarkerFile? "# 1 \"a\\n.c\"") (some "a\n.c"),
   -- A diagnostic in a file whose name has a line break, which the host
   -- prints over two lines, keeps its location (lean-c-frontend#345).
   checkEq "split file names are joined"
     (ExternalCpp.joinSplitNames #["a\nb\nc.c", "x.c"]
       ["a", "b", "c.c:6:2: warning: #warning hi", "a", "x.c:1:1: error: e", "c.c:1:1: note: n"])
     ["a\nb\nc.c:6:2: warning: #warning hi", "a", "x.c:1:1: error: e", "c.c:1:1: note: n"],
   -- Joined only when the result is a diagnostic in that file (the review
   -- of lean-c-frontend#345): `b:more` merely starts with `b:`.
   checkEq "split names are joined only into a located header"
     (ExternalCpp.joinSplitNames #["a\nb", "a\nb:more\nc"] ["a", "b:more", "c:7:2: warning: w"]
       "cc" #["a\nb", "a\nb:more\nc"])
     ["a\nb:more\nc:7:2: warning: w"],
   checkEq "a known empty file name is a location"
     ((ExternalCpp.parseHostDiagnostic ":5:2: warning: w" "cc" #[""]).bind
       (·.range.map (·.start))) (some { file := "", line := 5, col := 2 }),
   checkEq "a marker name that an escape makes not UTF-8 (Clang's octal)"
     ((ExternalCpp.nonUtf8Diagnostics "# 1 \"m.c\"\nint a;\n# 5 \"f\\351.c\"\nint x;\n".toUTF8).map
       fun d => (d.message, d.range.map (·.start)))
     #[(Str.nonUtf8Message 0xE9, some { file := "m.c", line := 2, col := 6 })],
   checkEq "marker bytes" (ExternalCpp.lineMarkerBytes? "# 5 \"f\\351.c\"") (some (ByteArray.mk #[102, 0xE9, 46, 99])),
   checkEq "a joined line keeps its location"
     ((ExternalCpp.parseHostDiagnostic "a\n.c:6:2: warning: hi" "cc" #["a\n.c"]).bind
       (·.range.map (·.start))) (some { file := "a\n.c", line := 6, col := 2 }),
   checkEq "not a line marker" (ExternalCpp.lineMarkerFile? " # 1 \"a.c\"") none,
   -- Bytes that are not UTF-8 (lean-c-frontend#264): the first one, as
   -- `String.fromUTF8?` decodes (stray, truncated, overlong, surrogate).
   checkEq "first non-UTF-8 byte"
     ([[0x61, 0xC3, 0xA9, 0x62], [0x61, 0xE9, 0xFF], [0x80], [0xC3], [0xC0, 0x80],
       [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80], [0xF0, 0x9F, 0x98, 0x80, 0xBF]].map
       fun l => Str.firstNonUtf8 ⟨l.toArray⟩ 0 l.length)
     [none, some 1, some 0, some 0, some 0, some 0, some 0, some 4],
   checkEq "first non-UTF-8 byte in a range"
     (Str.firstNonUtf8 ⟨#[0xE9, 0x61, 0xC3, 0xA9]⟩ 1 3) (some 2),
   checkEq "non-UTF-8 output located by its line markers"
     ((ExternalCpp.nonUtf8Diagnostics ("# 1 \"a.c\"\nint x;\n# 1 \"h.h\" 1\n\nchar *s = \"".toUTF8
         ++ ⟨#[0xE9, 0x22, 0xFF, 0x3B, 0x0A]⟩ ++ "# 3 \"a.c\" 2\nint y = 'x".toUTF8 ++ ⟨#[0xFF, 0x27]⟩)).map
       fun d => (d.id, d.range.map (·.start)))
     #[("unsupported.non-utf8", some ⟨"h.h", 2, 12, 0⟩),
       ("unsupported.non-utf8", some ⟨"a.c", 3, 11, 0⟩)],
   -- A line marker whose file name is not UTF-8 is such a line, where it is.
   checkEq "non-UTF-8 line marker"
     ((ExternalCpp.nonUtf8Diagnostics ("# 1 \"a.c\"\nint x;\n# 7 \"".toUTF8 ++ ⟨#[0xE9]⟩ ++
         ".c\"\nchar c = '".toUTF8 ++ ⟨#[0xFF, 0x27, 0x0A]⟩)).map
       fun d => (d.id, d.range.map (·.start)))
     #[("unsupported.non-utf8", some ⟨"a.c", 2, 6, 0⟩),
       ("unsupported.non-utf8", some ⟨"\uFFFD.c", 7, 11, 0⟩)],
   -- Lines inside a GNU raw string literal are not line markers.
   checkEq "non-UTF-8 output in a raw string literal"
     ((ExternalCpp.nonUtf8Diagnostics ("# 1 \"a.c\"\nconst char *r = R\"x(\n# 123 \"fake.c\"\n".toUTF8
         ++ ⟨#[0xE9]⟩ ++ ")x\";\n# 9 \"b.c\"\nchar *s = \"R\\\"x(\";\n# 20 \"c.c\"\n".toUTF8
         ++ ⟨#[0xE9, 0x0A]⟩)).map
       fun d => (d.id, d.range.map (·.start)))
     #[("unsupported.non-utf8", some ⟨"a.c", 3, 1, 0⟩),
       ("unsupported.non-utf8", some ⟨"c.c", 20, 1, 0⟩)],
   checkEq "at most nonUtf8Limit errors from the external output"
     (let ds := ExternalCpp.nonUtf8Diagnostics
        ((List.replicate 150 (ByteArray.mk #[0xE9, 0x0A])).foldl (· ++ ·) .empty)
      (ds.size, ds.back?.map (·.notes.map (·.message))))
     (Str.nonUtf8Limit, some [Str.nonUtf8LimitNote]),
   checkEq "line marker files"
     (ExternalCpp.lineMarkerFiles "# 1 \"a.c\"\nint x;\n# 1 \"<built-in>\"\n# 3 \"a.c\" 2\n")
     #["a.c", "<built-in>"],
   checkEq "redefinition pair filtered"
     (ExternalCpp.filterRedefinitions ["__STDC_VERSION__"]
       ["<command-line>: warning: \"__STDC_VERSION__\" redefined",
        "<built-in>: note: this is the location of the previous definition", "x"]) ["x"],
   checkEq "redefinition pair filtered (GCC 15 quotes)"
     (ExternalCpp.filterRedefinitions ["__STDC_VERSION__"]
       ["<command-line>: warning: '__STDC_VERSION__' redefined",
        "<built-in>: note: this is the location of the previous definition"]) [],
   checkEq "other redefinitions kept"
     (ExternalCpp.filterRedefinitions ["__STDC_VERSION__"]
       ["<command-line>: warning: \"FOO\" redefined",
        "<built-in>: note: this is the location of the previous definition"]).length 2,
   checkEq "lone warning kept"
     (ExternalCpp.filterRedefinitions ["__STDC_VERSION__"]
       ["<command-line>: warning: \"__STDC_VERSION__\" redefined", "x"]).length 2,
   -- lean-c-frontend#237: a host crash, recognised even after a located
   -- error, and only in the shapes the host prints.
   check "crash: confused after an error"
     (ExternalCpp.isHostCrashLine "x.c:3: confused by earlier errors, bailing out"),
   check "crash: located ICE"
     (ExternalCpp.isHostCrashLine "x.c:1:2: internal compiler error: Segmentation fault"),
   check "crash: driver ICE"
     (ExternalCpp.isHostCrashLine "cc1: internal compiler error: in f, at g.c:12"),
   check "crash: driver signal"
     (ExternalCpp.isHostCrashLine "gcc: fatal error: program cc1 got fatal signal 11"),
   check "crash: Clang notice"
     (ExternalCpp.isHostCrashLine "PLEASE submit a bug report to somewhere"),
   check "not a crash: excerpt"
     (!ExternalCpp.isHostCrashLine "    1 | #error a: internal compiler error: b"),
   check "not a crash: diagnostic message"
     (!ExternalCpp.isHostCrashLine "x.c:1:2: error: #error a: internal compiler error"),
   check "not a crash: confused in a message"
     (!ExternalCpp.isHostCrashLine "x.c:1:2: error: #error confused by earlier errors, bailing out"),
   check "not a crash: a location and a marker inside a diagnostic's message"
     (!ExternalCpp.isHostCrashLine
       "detail.c:1:2: error: #error detail.c:1: internal compiler error: not a crash"),
   check "not a crash: a marker after an arbitrary program prefix"
     (!ExternalCpp.isHostCrashLine "label: internal compiler error: x"),
   check "crash: in a known file whose name looks like an excerpt"
     (ExternalCpp.isHostCrashLine "  27 | warn.c:3: confused by earlier errors, bailing out" "cc"
       #["  27 | warn.c"]),
   check "not a crash: an excerpt-like name that is not a known file"
     (!ExternalCpp.isHostCrashLine "  27 | warn.c:3: confused by earlier errors, bailing out"),
   check "crash: Clang's frontend failure"
     (ExternalCpp.isHostCrashLine "clang: error: clang frontend command failed with exit code 139" "clang"),
   -- Linear in the line's length: many marker fragments after a prefix that
   -- is not a location (quadratic before the fix: minutes for this line).
   check "a long line of marker fragments is scanned in linear time"
     (!ExternalCpp.isHostCrashLine
       ("  1 | a.c:1" ++ String.join (List.replicate 40000 ": internal compiler error: a.c:1"))),
   checkEq "crash line"
     (ExternalCpp.hostCrashLine? ["x.c:1:2: error: #error boom", "    1 | #error boom",
       "x.c:3: confused by earlier errors, bailing out"])
     (some "x.c:3: confused by earlier errors, bailing out"),
   check "empty TU" (isEmptyTranslationUnit "# 1 \"a.c\"\n# 1 \"<built-in>\" 1\n\n  \n# 3 \"a.c\" 2\n"),
   check "non-empty TU" (!isEmptyTranslationUnit "# 1 \"a.c\"\nint x;\n"),
   check "pragma is not empty" (!isEmptyTranslationUnit "#pragma once\n")]

def cliTests : List TestCase :=
  let p (xs : List String) := Cli.parseArgs xs
  let w (s : Severity) (m : String) : Diagnostic := { id := "x", severity := s, message := m }
  let ds := #[w .warning "w1", w .note "n1", w .note "n2", w .error "e", w .note "n3",
    w .note "n0"]
  [checkEq "-w drops warnings and their notes"
     ((Cli.shownDiagnostics true ds).map (·.message)) #["e", "n3", "n0"],
   checkEq "-w keeps a note before any warning"
     ((Cli.shownDiagnostics true #[w .note "n", w .warning "w", w .note "m"]).map (·.message))
     #["n"],
   checkEq "without -w all are shown" (Cli.shownDiagnostics false ds).size ds.size,
   check "--max-preprocessed-size"
     ((p ["--max-preprocessed-size=100"]).toOption.map (·.opts.maxPreprocessedBytes) == some 100),
   check "bad --max-preprocessed-size" (p ["--max-preprocessed-size=x"]).toOption.isNone,
   check "files" ((p ["a.c"]).toOption.map (·.files) == some #["a.c"]),
   check "stdin" ((p ["-"]).toOption.map (·.files) == some #["-"]),
   check "-E" ((p ["-E", "a.c"]).toOption.map (·.action == .preprocess) == some true),
   check "-I joined and separate"
     ((p ["-Ia", "-I", "b"]).toOption.map (·.opts.includeDirs) == some #["a", "b"]),
   check "-D/-U order"
     ((p ["-DX", "-U", "Y", "-DZ=1"]).toOption.map (·.opts.macros) ==
       some #[.define "X", .undef "Y", .define "Z=1"]),
   check "-std" ((p ["-std=c23"]).toOption.map (·.opts.dialect) == some ⟨.c23, false⟩),
   check "bad -std" (p ["-std=c89"]).toOption.isNone,
   check "unknown option" (p ["--frobnicate"]).toOption.isNone,
   check "missing argument" (p ["-o"]).toOption.isNone,
   check "emit json" ((p ["--emit=json"]).toOption.map (·.emit == .json) == some true),
   check "permissive" ((p ["-fpermissive"]).toOption.map (·.opts.permissive) == some true),
   check "-fcommon is off by default" ((p []).toOption.map (·.opts.fcommon) == some false),
   check "-fcommon" ((p ["-fcommon"]).toOption.map (·.opts.fcommon) == some true),
   check "-fno-common after -fcommon" ((p ["-fcommon", "-fno-common"]).toOption.map (·.opts.fcommon) == some false),
   check "-fcommon after -fno-common" ((p ["-fno-common", "-fcommon"]).toOption.map (·.opts.fcommon) == some true),
   check "--empty-params-as-void is off by default" ((p []).toOption.map (·.opts.emptyParamsAsVoid) == some false),
   check "--empty-params-as-void" ((p ["--empty-params-as-void"]).toOption.map (·.opts.emptyParamsAsVoid) == some true),
   check "--capabilities" ((p ["--capabilities"]).toOption.map (·.action == .capabilities) == some true),
   check "the capability empty-ident-list-as-void" (frontendCapabilities.contains "empty-ident-list-as-void"),
   check "the capability warning-options" (frontendCapabilities.contains "warning-options"),
   check "--warning-names" ((p ["--warning-names"]).toOption.map (·.action == .warningNames) == some true),
   check "warning options, in order (#473)"
     ((p ["-Werror=int-conversion", "-Wno-error=pointer-sign", "-Wall", "-Wno-foo", "-Werror", "-pedantic-errors"]).toOption.map (·.opts.warnings) ==
       some #[.error "int-conversion", .noError "pointer-sign", .enable "all", .disable "foo", .allErrors, .pedanticErrors]),
   check "-Wl, is not a warning option" ((p ["-Wl,foo"]).toOption.isNone),
   check "the state of a warning (#473)"
     (let st := warningState #[.error "int-conversion", .disable "int-conversion", .enable "int-conversion"] .intConversion
      st.enabled && st.asError == some true),
   check "-Wno-error=NAME does not enable NAME"
     (let st := warningState #[.disable "pointer-sign", .noError "pointer-sign"] .pointerSign
      !st.enabled && st.asError == some false),
   check "-w suppresses only what is not an error both ways"
     (({ asError := some true } : WarningState).outcome false true == none &&
      ({ asError := some true } : WarningState).outcome true true == some true &&
      ({ asError := some false } : WarningState).outcome true true == none),
   check "target" ((p ["--target=x86_64-linux"]).toOption.isSome),
   check "bad target" ((p ["--target=vax"]).toOption.isNone)]

/-- Concurrent `Headers.materialiseIn` calls on a cold cache, in one
process: every call succeeds, and the headers have their text. -/
def concurrentMaterialise : TestCase :=
  { name := "concurrent materialise on a cold cache", run := do
      let base := System.FilePath.mk "/tmp" / s!"lcf-headers-test-{← Headers.uniqueSuffix}"
      try
        let mut failure : Option String := none
        for round in [0:20] do
          let dir := base / toString round
          let tasks ← (List.range 16).mapM fun _ =>
            IO.asTask (prio := .dedicated) (Headers.materialiseIn dir)
          for t in tasks do
            match t.get with
            | .ok (.ok _) => pure ()
            | .ok (.error e) => failure := failure <|> some e
            | .error e => failure := failure <|> some (toString e)
          for (name, text) in Headers.headers do
            if (← IO.FS.readFile (dir / name)) != text then
              failure := failure <|> some s!"{name} has the wrong text"
          let left := (← dir.readDir).filter fun e => (e.fileName.splitOn ".tmp-").length > 1
          if !left.isEmpty then failure := failure <|> some "a temporary file is left"
          let leftTmp := (← (Headers.tmpDirOf dir).readDir).filter fun e => (e.fileName.splitOn ".tmp-").length > 1
          if !leftTmp.isEmpty then failure := failure <|> some "a temporary file is left in the sibling directory"
        return failure
      finally
        try IO.FS.removeDirAll base catch _ => pure () }

/-- The directory of the frontend's own headers is exclusive (#243): a file
placed there, a directory of an older layout (`host/`) and a symbolic link
in place of a header are refused or replaced by `Headers.materialiseIn`
(for the external preprocessor, which searches the directory), and the
built-in preprocessor finds only the bundled headers in it, by their names,
whatever the disk holds. -/
def exclusiveHeaderCache : TestCase :=
  { name := "the frontend's header directory holds only the bundled headers (#243)", run := do
      let base ← IO.FS.createTempDir
      try
        let dir := base / "include"
        let .ok _ ← Headers.materialiseIn dir | return some "a fresh directory is refused"
        let .ok _ ← Headers.materialiseIn dir | return some "a second materialise is refused"
        -- A placed file: refused, naming it, for the external preprocessor.
        IO.FS.writeFile (dir / "site-length.h") "int site_length = sizeof __FILE__;\n"
        match ← Headers.materialiseIn dir with
        | .ok _ => return some "a placed file is accepted"
        | .error e => unless (e.splitOn "'site-length.h'").length > 1 do return some s!"the error does not name the file: {e}"
        -- The built-in preprocessor never finds it, nor anything else there
        -- but the bundled headers (`<./stddef.h>` is the bundled one).
        IO.FS.createDirAll (dir / "host" / "sys")
        IO.FS.writeFile (dir / "host" / "sys" / "socket.h") "int stale;\n"
        let env : Env := { searchDirs := #[{ path := dir.toString, sys := true }], frontendIncludeDir := dir.toString }
        let probe := "#if __has_include(<site-length.h>) || __has_include(<host/sys/socket.h>) || \
          __has_include(<./site-length.h>) || __has_include(<x/../site-length.h>)\n#error found\n#endif\n\
          #if !__has_include(<./stddef.h>) || !__has_include(<stddef.h>)\n#error lost\n#endif\nint ok;\n"
        match (← elaborateIO env probe "t.c").1 with
        | .error ds => return some s!"the probe fails: {ds.map (·.message)}"
        | .ok _ => pure ()
        -- Each source is valid if its header is found: the failure must be
        -- that it is not.
        let notFound (env : Env) (src : String) : IO Bool := do
          match (← elaborateIO env src "t.c").1 with
          | .ok _ => return false
          | .error ds => return ds.any (·.id == "cpp.include-not-found")
        unless ← notFound env "#include <site-length.h>\nint x;\n" do
          return some "the built-in preprocessor includes the placed file"
        unless ← notFound env "#include <host/sys/socket.h>\nint y;\n" do
          return some "the built-in preprocessor includes the stale file"
        -- Nor through another spelling of the directory, or a symbolic link
        -- to it, on the search list (the disk fallback checks the resolved
        -- location).
        let ln ← IO.Process.output { cmd := "ln", args := #["-s", dir.toString, (base / "alias").toString] }
        if ln.exitCode != 0 then return some "ln -s failed"
        for d in [(base / "alias").toString, (base / "." / "include").toString] do
          let env2 : Env := { env with searchDirs := #[{ path := d, sys := true }] }
          unless ← notFound env2 "#include <site-length.h>\nint x;\n" do
            return some s!"the built-in preprocessor includes the placed file through '{d}'"
          unless ← notFound env2 "#include <stddef.h>\nint x;\n" do
            return some s!"the built-in preprocessor reads a header from the disk through '{d}'"
        -- The external preprocessor's check before and after each run.
        match ← ExternalCpp.frontendHeadersCheck dir.toString with
        | some d => unless d.id == "cpp.frontend-headers" && (d.message.splitOn "'site-length.h'").length > 1 do
            return some s!"the run check: {d.message}"
        | none => return some "the run check accepts a placed file"
        -- The returned environment records nothing of the directory.
        let (_, env') ← elaborateIO env "#if __has_include(<site-length.h>)\n#endif\nint z;\n" "t.c"
        if env'.files.size != 0 then return some s!"files recorded: {env'.files.toList.map (·.1)}"
        match ← Headers.materialiseIn dir with
        | .ok _ => return some "a stale directory is accepted"
        | .error e => unless (e.splitOn "'host'").length > 1 do return some s!"the error does not name 'host': {e}"
        IO.FS.removeFile (dir / "site-length.h"); IO.FS.removeDirAll (dir / "host")
        if let some d ← ExternalCpp.frontendHeadersCheck dir.toString then return some s!"the run check refuses: {d.message}"
        -- A header with other bytes, too.
        IO.FS.writeFile (dir / "float.h") "#define FLT_ROUNDS 0\n"
        if (← ExternalCpp.frontendHeadersCheck dir.toString).isNone then return some "the run check accepts a changed header"
        let .ok _ ← Headers.materialiseIn dir | return some "a changed header is not repaired"
        -- A directory spelled with a trailing slash: its temporary files'
        -- directory is still a sibling.
        let slashed := (base / "slashed").toString ++ "/"
        let .ok _ ← Headers.materialiseIn slashed | return some "a directory with a trailing slash is refused"
        let .ok _ ← Headers.materialiseIn slashed | return some "a second materialise with a trailing slash is refused"
        unless ← (base / "slashed.tmp").isDir do return some "the temporary directory is not a sibling"
        -- A header that is a symbolic link, even to the right text, is replaced.
        IO.FS.writeFile (base / "elsewhere.h") (Headers.headers.lookup "stddef.h").get!
        IO.FS.removeFile (dir / "stddef.h")
        let ln ← IO.Process.output { cmd := "ln", args := #["-s", (base / "elsewhere.h").toString, (dir / "stddef.h").toString] }
        if ln.exitCode != 0 then return some "ln -s failed"
        let .ok _ ← Headers.materialiseIn dir | return some "a symbolic link is not replaced"
        if (← (dir / "stddef.h").symlinkMetadata).type != .file then return some "the link is still there"
        return none
      finally
        try IO.FS.removeDirAll base catch _ => pure () }

/-- Another name for the directory of the frontend's own headers on the
search list (#288): a symbolic link to it, before the directory's own entry
(`C_INCLUDE_PATH`, `CPATH`) or after it (the host's list), a spelling with
`..` or `.`, its own name again ahead of a directory that must come first,
and the real path when the directory's own name goes through a symbolic
link. The search list of the built-in preprocessor (`envOf`) has the
directory once, under its own name and at its own place, and a run
(`runEnvIO`) finds the bundled headers there: after the directories before
it, before the host's headers of the same names, and their `#include_next`
goes on after it. The probed environment keeps the variables' directories
as written, and each run filters them against the working directory and
the links of that moment (`CppEnv.forRun`); a directory spelled with `=`
is the literal path, as GCC reads the variables. -/
def headerCacheAliases : TestCase :=
  { name := "another name for the header cache on the search list (#288)", run := do
      let base ← IO.FS.createTempDir
      let cwd ← IO.currentDir
      try
        let base := (← IO.FS.realPath base).toString
        let real := s!"{base}/include"
        let .ok _ ← Headers.materialiseIn real | return some "cannot write the headers"
        -- The host's headers of the same names: found first, they fail.
        IO.FS.createDirAll s!"{base}/host"
        IO.FS.writeFile s!"{base}/host/tgmath.h" "#error host tgmath.h\n"
        IO.FS.writeFile s!"{base}/host/float.h" "int host_float;\n"
        IO.FS.writeFile s!"{base}/host/math.h" "int host_math;\n"
        IO.FS.writeFile s!"{base}/host/complex.h" "int host_complex;\n"
        IO.FS.createDirAll s!"{base}/cip"
        -- A directory searched before the frontend's: its <float.h> comes
        -- first and goes on to the bundled one.
        IO.FS.createDirAll s!"{base}/over"
        IO.FS.writeFile s!"{base}/over/float.h" "int over_float;\n#include_next <float.h>\n"
        let ln (target name : String) : IO Bool := do
          return (← IO.Process.output { cmd := "ln", args := #["-sfn", target, s!"{base}/{name}"] }).exitCode == 0
        unless ← ln real "alias" do return some "ln -s failed"
        -- A cache directory whose own name has a symbolic link in it.
        unless ← ln base "up" do return some "ln -s failed"
        let viaLink := s!"{base}/up/include"
        let alias := s!"{base}/alias"
        let host := s!"{base}/host"
        let cip := s!"{base}/cip"
        let over := s!"{base}/over"
        let main := "#include <tgmath.h>\n#include <float.h>\n".toUTF8
        -- The search list of `cenv`, and the order of the files of a run.
        let check (label own : String) (cenv : ExternalCpp.CppEnv) (want : Array String)
            (first : Option String) : IO (Option String) := do
          let e ← InternalCpp.envOf cenv {}
          let got := e.searchDirs.map (·.path)
          if got != want then return some s!"{label}: search list {got}, expected {want}"
          let r ← InternalCpp.runEnvIO e "t.c" (some main)
          unless r.ok do return some s!"{label}: {r.diagnostics.map (·.message)}"
          let at? (needle : String) : Option Nat :=
            let parts := r.text.splitOn needle
            if parts.length == 2 then some parts.head!.length else none
          -- Found under `own`, a bundled header is presumed to be in
          -- `Headers.presumedDir` (#290); under another spelling it would
          -- keep that spelling.
          let shown := Headers.presumedDir
          for h in ["tgmath.h", "float.h"] do
            if (at? s!"# 1 \"{shown}/{h}\"").isNone then
              return some s!"{label}: the bundled {h} is not found once under '{own}'"
          if (r.text.splitOn s!"\"{own}/").length > 1 then
            return some s!"{label}: a line marker names the directory '{own}' of the bundled headers"
          let bundled := (at? s!"# 1 \"{shown}/float.h\"").get!
          let some hostAt := at? "host_float" | return some s!"{label}: host_float is not found once"
          unless bundled < hostAt do return some s!"{label}: the host's float.h comes before the bundled one"
          match first with
          | some m =>
            let some a := at? m | return some s!"{label}: {m} is not found once"
            unless a < bundled do return some s!"{label}: the bundled float.h comes before {m}"
          | none =>
            if (r.text.splitOn "over_float").length > 1 then return some s!"{label}: over_float is found"
          return none
        let cenvOf (own : String) (cpath cipDirs hostDirs : Array String) : ExternalCpp.CppEnv :=
          { env with systemIncludeDirs := hostDirs, cpathDirs := cpath, cIncludePathDirs := cipDirs,
                     frontendIncludeDir := own }
        -- (label, own name, CPATH, C_INCLUDE_PATH, host list, expected search list, first file)
        let cases : List (String × String × Array String × Array String × Array String × Array String ×
            Option String) := [
          ("a link before", real, #[], #[alias], #[host], #[real, host], none),
          ("a link and another directory before", real, #[], #[alias, cip], #[host], #[cip, real, host], none),
          ("the own name, then a link, before", real, #[], #[real, alias], #[host], #[real, host], none),
          ("the own name before a directory with a float.h", real, #[], #[real, over], #[host],
            #[over, real, host], some "over_float"),
          ("own/. before a directory with a float.h", real, #[], #[s!"{real}/.", over], #[host],
            #[over, real, host], some "over_float"),
          ("a link before a directory with a float.h", real, #[], #[alias, over], #[host],
            #[over, real, host], some "over_float"),
          ("a link after", real, #[], #[], #[alias, host], #[real, host], none),
          ("a link as CPATH", real, #[alias], #[], #[host], #[real, host], none),
          ("a spelling with ..", real, #[], #[s!"{alias}/../include"], #[host], #[real, host], none),
          ("the real path of a linked name", viaLink, #[], #[real], #[host], #[viaLink, host], none),
          ("a link, for a linked name", viaLink, #[], #[alias, cip], #[host], #[cip, viaLink, host], none)]
        for (label, own, cpath, cipDirs, hostDirs, want, first) in cases do
          if let some m ← check label own (cenvOf own cpath cipDirs hostDirs) want first then return some m
          -- The external command line has the same directories.
          let fr ← (cenvOf own cpath cipDirs hostDirs).forRun
          let kept := fr.cpathDirs ++ fr.cIncludePathDirs
          if kept != (cpath ++ cipDirs).filter (fun d => d == cip || d == over) then
            return some s!"{label}: forRun kept {kept}"
        -- A reused environment: a relative directory is resolved in the
        -- working directory of each run, and a symbolic link where it points
        -- then; the environment keeps the directory as written.
        IO.FS.createDirAll s!"{base}/a"
        IO.FS.createDirAll s!"{base}/b/hdr"
        IO.FS.writeFile s!"{base}/b/hdr/float.h" "int b_float;\n#include_next <float.h>\n"
        unless ← ln real "a/hdr" do return some "ln -s failed"
        let reused := cenvOf real #[] #["hdr"] #[host]
        IO.Process.setCurrentDir s!"{base}/a"
        if let some m ← check "hdr, the cache here" real reused #[real, host] none then return some m
        IO.Process.setCurrentDir s!"{base}/b"
        if let some m ← check "hdr, a directory here" real reused #["hdr", real, host] (some "b_float") then
          return some m
        unless (ExternalCpp.cppArgs (← reused.forRun) {} "f.c").contains "hdr" do
          return some "the command line in b lacks hdr"
        IO.Process.setCurrentDir s!"{base}/a"
        if (ExternalCpp.cppArgs (← reused.forRun) {} "f.c").contains "hdr" then
          return some "the command line in a has hdr"
        unless reused.cIncludePathDirs == #["hdr"] do return some "the environment changed"
        unless ← ln over "moving" do return some "ln -s failed"
        let moving := cenvOf real #[] #[s!"{base}/moving"] #[host]
        if let some m ← check "a link to another directory" real moving #[s!"{base}/moving", real, host]
            (some "over_float") then return some m
        unless ← ln real "moving" do return some "ln -sfn failed"
        if let some m ← check "the link retargeted to the cache" real moving #[real, host] none then
          return some m
        -- `=` is the literal path, for the filter and on the command line.
        IO.Process.setCurrentDir base
        IO.FS.createDirAll s!"{base}/=/plain"
        unless ← ln real "=/own" do return some "ln -s failed"
        let eq := cenvOf real #["=/plain"] #["=/own", "=/plain", "$SYSROOT/x"] #[host]
        let fr ← eq.forRun
        unless fr.cIncludePathDirs == #["=/plain", "$SYSROOT/x"] && fr.cpathDirs == #["=/plain"] do
          return some s!"forRun with =: {fr.cIncludePathDirs} {fr.cpathDirs}"
        let args := ExternalCpp.cppArgs fr {} "f.c"
        unless args.contains "./=/plain" && args.contains "./$SYSROOT/x" && !args.contains "=/plain" do
          return some s!"the command line with =: {args}"
        return none
      finally
        IO.Process.setCurrentDir cwd
        try IO.FS.removeDirAll base catch _ => pure () }

/-- The library path checks the ABI: for a host compiler that adds `-mx32`,
`probeChecked` gives `cpp.target` and no `CheckedEnv`, and `preprocessFile`
and `parseFile` take nothing else (see `LeanCFrontendTests.CheckedEnv`). So
does a target record that is not a built-in one. The plain compiler is
accepted. -/
def libraryAbiCheck : TestCase :=
  { name := "probeChecked rejects an -mx32 wrapper", run := do
      let dir := System.FilePath.mk "/tmp" / s!"lcf-abi-test-{← Headers.uniqueSuffix}"
      try
        IO.FS.createDirAll dir
        let cc := dir / "x32cc"
        IO.FS.writeFile cc "#!/bin/sh\nexec cc -mx32 \"$@\"\n"
        IO.setAccessRights cc { user := { read := true, write := true, execution := true } }
        let check (hostCC : String) : IO (Option String) := do
          match ← ExternalCpp.probeChecked { hostCC } with
          | .error d => return some d.id
          | .ok _ => return none
        -- A modified record that the ABI macros cannot tell apart from the
        -- built-in one: glibc's <stdint.h> still makes int_fast32_t a long.
        let custom : Target := { t with intFastN := fun n => if n == 32 then .int else t.intFastN n }
        let customId ← match ← ExternalCpp.probeChecked { target := custom } with
          | .error d => pure (some d.id)
          | .ok _ => pure none
        match ← check cc.toString, ← check "cc", customId with
        | some "cpp.target", none, some "cpp.target" => return none
        | x32, plain, c => return some s!"x32 wrapper: {x32}, cc: {plain}, custom record: {c}"
      finally
        try IO.FS.removeDirAll dir catch _ => pure () }

/-- `ExternalCpp.run` preprocesses only for the options that the checked
environment was probed and checked for: an environment probed for gnu17
does not preprocess for c11 (whose `-std=` flag and macros differ), and one
checked for `Target.x86_64_linux` does not preprocess for a modified copy
of it with the same name. -/
def libraryMismatch : TestCase :=
  { name := "run rejects options of another dialect or target record", run := do
      let dir := System.FilePath.mk "/tmp" / s!"lcf-mismatch-test-{← Headers.uniqueSuffix}"
      try
        IO.FS.createDirAll dir
        let file := (dir / "t.c").toString
        IO.FS.writeFile file "\n"
        let .ok checked ← ExternalCpp.probeChecked {} | return some "probeChecked failed"
        let ids (r : ExternalCpp.Result) := (r.ok, r.diagnostics.map (·.id))
        let same ← ExternalCpp.run checked {} file
        let dialect ← ExternalCpp.run checked { dialect := ⟨.c11, false⟩ } file
        let target ← ExternalCpp.run checked { target := { t with charSigned := false } } file
        let compiler ← ExternalCpp.run checked { hostCC := "/nonexistent/cc" } file
        if ids same != (true, #[]) then return some s!"same options: {ids same}"
        if ids compiler != (false, #["cpp.compiler"]) then return some s!"compiler: {ids compiler}"
        if ids dialect != (false, #["cpp.dialect"]) then return some s!"c11: {ids dialect}"
        if ids target != (false, #["cpp.target"]) then return some s!"target: {ids target}"
        return none
      finally
        try IO.FS.removeDirAll dir catch _ => pure () }

/-- The built-in preprocessor, through `preprocessFile`, applies the same
check as `ExternalCpp.run` (`CheckedEnv.mismatch?`): another dialect,
another target record with the same name, or another host compiler is
rejected. -/
def libraryMismatchInternal : TestCase :=
  { name := "preprocessFile --cpp=internal rejects options of another dialect or target record",
    run := do
      IO.FS.withTempDir fun dir => do
        let file := (dir / "t.c").toString
        IO.FS.writeFile file "\n"
        let .ok checked ← ExternalCpp.probeChecked {} | return some "probeChecked failed"
        let ids (opts : Options) : IO (Bool × List String) := do
          let (ds, text?) ← preprocessFile checked { opts with cpp := .internal } file
          return (text?.isSome, ds.toList.map (·.id))
        let same ← ids {}
        let dialect ← ids { dialect := ⟨.c11, false⟩ }
        let target ← ids { target := { t with charSigned := false } }
        let compiler ← ids { hostCC := "/nonexistent/cc" }
        if same != (true, []) then return some s!"same options: {same}"
        if compiler != (false, ["cpp.compiler"]) then return some s!"compiler: {compiler}"
        if dialect != (false, ["cpp.dialect"]) then return some s!"c11: {dialect}"
        if target != (false, ["cpp.target"]) then return some s!"target: {target}"
        return none }

/-- `ExternalCpp.runLimited` bounds the standard error as well as the
standard output: a process that floods its standard error is stopped
(`errExceeded`), and one within both limits is read whole. -/
def limitedStderr : TestCase :=
  { name := "runLimited bounds the standard error", run := do
      let flood := "while :; do echo 'x.c:1:2: warning: w'; done >&2"
      let .ok big ← ExternalCpp.runLimited "sh" #["-c", flood] 1000 100000
        | return some "cannot run sh"
      let .ok small ← ExternalCpp.runLimited "sh" #["-c", "echo out; echo err >&2"] 1000 1000
        | return some "cannot run sh"
      if !big.errExceeded || big.exceeded || !big.stderr.isEmpty then
        return some s!"flood: errExceeded {big.errExceeded}, {big.stderr.length} bytes kept"
      if small.errExceeded || small.exceeded || small.stdout != "out\n" || small.stderr != "err\n" then
        return some s!"small: {small.stdout.quote} {small.stderr.quote}"
      return none }

/-- Host diagnostic lines with very many `: ` separators and severity words
parse in time linear in their length (a quadratic parse took seconds for
300 KB). -/
def longDiagnosticLines : TestCase :=
  { name := "long host diagnostic lines parse in linear time", run := do
      let body := String.join (List.replicate 60000 "x:1: error: ")
      let cases : List (String × Array String × Option (String × Option SrcPos)) :=
        [("f.c:1:2: warning: " ++ body, #["f.c"], some ("cpp.warning", some ⟨"f.c", 1, 2, 0⟩)),
         ("f.c:1:2: warning: " ++ body, #[], some ("cpp.warning", some ⟨"f.c", 1, 2, 0⟩)),
         (" 1 | " ++ body, #["g.c"], none),
         ("a: " ++ body, #["a: x"], some ("cpp.error", some ⟨"a: x", 1, 0, 0⟩))]
      let start ← IO.monoMsNow
      for (line, known, want) in cases do
        let got := (ExternalCpp.parseHostDiagnostic line "cc" known).map
          fun d => (d.id, d.range.map (·.start))
        if got != want then return some s!"{line.take 20}: got {repr got}"
      let ms := (← IO.monoMsNow) - start
      return if ms < 3000 then none else some s!"took {ms} ms" }

def headerTests : List TestCase :=
  [concurrentMaterialise, exclusiveHeaderCache, headerCacheAliases, libraryAbiCheck, libraryMismatch, libraryMismatchInternal, limitedStderr,
   longDiagnosticLines,
   { name := "unique suffixes differ", run := do
       let a ← Headers.uniqueSuffix
       let b ← Headers.uniqueSuffix
       return if a != b then none else some s!"two calls gave {a}" }]

def suites : List (String × List TestCase) :=
  [("dialect", dialectTests), ("target", targetTests), ("macros", macroTests),
   ("aarch64", aarch64Tests),
   ("external-cpp", cppTests), ("cli", cliTests), ("headers", headerTests)]

end LeanCFrontendTests.Skeleton
