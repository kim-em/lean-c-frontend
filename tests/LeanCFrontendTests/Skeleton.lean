/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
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
   checkEq "unknown" (Dialect.parse? "c99") none,
   checkEq "C11 version" (Dialect.stdcVersion ⟨.c11, true⟩) 201112,
   checkEq "C17 version" (Dialect.stdcVersion ⟨.c17, false⟩) 201710,
   checkEq "C23 version" (Dialect.stdcVersion ⟨.c23, false⟩) 202311,
   checkEq "host flag c23" (Dialect.hostStdFlag ⟨.c23, false⟩) "-std=c2x"]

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
   checkEq "rank long vs llong" (decide (IntKind.long.rank < IntKind.llong.rank)) true]

def macroTests : List TestCase :=
  (Dialect.all.map fun d =>
    let names := (predefinedMacros t d).map (·.name)
    check s!"no duplicate macros [{d}]" (names.eraseDups.length == names.length)) ++
  [checkEq "__STRICT_ANSI__ in c17" (find ⟨.c17, false⟩ "__STRICT_ANSI__") (some "1"),
   checkEq "no __STRICT_ANSI__ in gnu17" (find Dialect.default "__STRICT_ANSI__") none,
   checkEq "linux only in GNU modes" (find ⟨.c11, false⟩ "linux") none,
   checkEq "linux in gnu11" (find ⟨.c11, true⟩ "linux") (some "1"),
   checkEq "__STDC_NO_COMPLEX__" (find Dialect.default "__STDC_NO_COMPLEX__") (some "1"),
   checkEq "__STDC_NO_VLA__" (find Dialect.default "__STDC_NO_VLA__") (some "1"),
   checkEq "__STDC_NO_ATOMICS__" (find Dialect.default "__STDC_NO_ATOMICS__") (some "1"),
   checkEq "__STDC_NO_THREADS__" (find Dialect.default "__STDC_NO_THREADS__") (some "1"),
   checkEq "no __STDC_NO_VLA__ with VLAs"
     ((predefinedMacros t Dialect.default { Features.current with vla := true }).find?
       (·.name == "__STDC_NO_VLA__") |>.isSome) false,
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
   checkEq "__FLT_MIN_EXP__" (find Dialect.default "__FLT_MIN_EXP__") (some "(-125)")]

def sampleSearch : String :=
  String.intercalate "\n" ["ignoring nonexistent directory \"/x\"",
    "#include \"...\" search starts here:", "#include <...> search starts here:",
    " /usr/lib/gcc/x/13/include", " /usr/local/include", " /usr/include",
    "End of search list.", ""]

def env : ExternalCpp.CppEnv :=
  { compiler := "cc", version := "v", triple := "x86_64-linux-gnu", sysroot := "",
    builtinIncludeDir := "/b", systemIncludeDirs := #["/b", "/usr/include"] }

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
   check "-I present" (args.contains "-Iinc"),
   check "-include after macros" ((idx "-UB").getD 1000 < (idx "-include").getD 0),
   checkEq "target ok" (ExternalCpp.checkTarget env t |>.isOk) true,
   checkEq "target wrong arch"
     (ExternalCpp.checkTarget { env with triple := "aarch64-linux-gnu" } t |>.isOk) false,
   checkEq "host diagnostic"
     ((ExternalCpp.parseHostDiagnostic "a.c:3:9: error: #error boom").map
       fun d => (d.id, d.severity, d.range.map (·.start), d.message))
     (some ("cpp.error", .error, some ⟨"a.c", 3, 9⟩, "#error boom")),
   checkEq "host diagnostic, context line" (ExternalCpp.parseHostDiagnostic "   62 | # error") none,
   check "empty TU" (isEmptyTranslationUnit "# 1 \"a.c\"\n# 1 \"<built-in>\" 1\n\n  \n#  3 \"a.c\" 2\n"),
   check "non-empty TU" (!isEmptyTranslationUnit "# 1 \"a.c\"\nint x;\n"),
   check "pragma is not empty" (!isEmptyTranslationUnit "#pragma once\n")]

def cliTests : List TestCase :=
  let p (xs : List String) := Cli.parseArgs xs
  [check "files" ((p ["a.c"]).toOption.map (·.files) == some #["a.c"]),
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
   check "target" ((p ["--target=x86_64-linux"]).toOption.isSome),
   check "bad target" ((p ["--target=vax"]).toOption.isNone)]

def suites : List (String × List TestCase) :=
  [("dialect", dialectTests), ("target", targetTests), ("macros", macroTests),
   ("external-cpp", cppTests), ("cli", cliTests)]

end LeanCFrontendTests.Skeleton
