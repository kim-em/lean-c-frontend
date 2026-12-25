/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
# Unit tests of the built-in preprocessor

Each test writes its files to a fresh temporary directory, runs the
preprocessor on `main.c` there (with no predefined macros unless it asks for
them, and the frontend's own answers to `__has_*` queries) and checks the
output tokens, the diagnostic identifiers or the token-level interface.
Expected output is given as text and compared token by token, so white space
in it does not matter (except inside string literals).
-/

namespace LeanCFrontendTests.CppTests

open LeanCFrontend LeanCFrontend.InternalCpp

structure Setup where
  dialect : Dialect := Dialect.default
  /-- Other files, relative to the directory. -/
  files : List (String × String) := []
  /-- Subdirectories on the `#include <...>` search list (`sys` marks system
  directories). -/
  dirs : List (String × Bool) := []
  limits : Limits := {}
  userMacros : Array MacroOption := #[]
  preIncludes : Array String := #[]
  predefined : Bool := false

/-- Run the preprocessor on `src` as `main.c`. -/
def run (src : String) (s : Setup := {}) : IO Result := do
  IO.FS.withTempDir fun dir => do
    let write (name text : String) : IO Unit := do
      let p := dir / name
      if let some parent := p.parent then IO.FS.createDirAll parent
      -- U+10FF80 to U+10FFFF stand for the bytes 0x80 to 0xFF, so that a
      -- test can write bytes that are not UTF-8 (`Str.decodeNonUtf8`).
      IO.FS.writeBinFile p (Str.decodeNonUtf8 text)
    write "main.c" src
    for (n, t) in s.files do write n t
    for (d, _) in s.dirs do IO.FS.createDirAll (dir / d)
    let cfg : Config :=
      { dialect := s.dialect, target := Target.x86_64_linux,
        dirs := (s.dirs.map fun (d, sys) => { path := (dir / d).toString, sys }).toArray,
        limits := s.limits, collect := true }
    let predefined := if s.predefined then predefinedFor { dialect := s.dialect } else []
    let cwd ← IO.currentDir
    -- Relative names (`main.c`, `-include` files) are found from the
    -- directory.
    IO.Process.setCurrentDir dir
    try
      let (r, _) ← runWith cfg predefined s.userMacros s.preIncludes "main.c"
      return r
    finally IO.Process.setCurrentDir cwd

/-- Run the preprocessor on `src` as `main.c` on a host that serves
`files` from memory (a path with its contents, none for a file that exists
but cannot be read), with the search list `dirs`. Returns the result and
the file queries the host was told of (`Host.onQuery`), in order. -/
def runQueries (src : String) (files : List (String × Option String))
    (dialect : Dialect := Dialect.default) (dirs : Array SearchDir := #[]) :
    IO (Result × Array FileQuery) := do
  let ref ← IO.mkRef (#[] : Array FileQuery)
  let entry (p : String) := files.lookup p
  let host : Host IO.RealWorld :=
    { readFile := fun p => pure ((entry p).bind id |>.map String.toUTF8),
      fileExists := fun p => pure (entry p).isSome,
      realPath := pure, timestamp := fun _ => pure unknownTimestamp,
      onQuery := fun q => ref.modify (·.push q) }
  let cfg : Config := { dialect, target := Target.x86_64_linux, dirs, collect := true }
  let (r, _) ← runCore host cfg [] #[] #[] "main.c" (some src.toUTF8)
  return (r, ← ref.get)

/-- The spellings of tokens, as the built-in lexer splits `text`. -/
def split (text : String) : List String :=
  (lexText text { trigraphs := false, c23 := true, sfile := 0 }).1.toList.map (·.text)

def texts (r : Result) : List String := r.tokens.toList.map (·.text)

def ids (r : Result) : List String := r.diagnostics.toList.map (·.id)

/-- The output must be the tokens of `expected`, without errors. -/
def pp (name src expected : String) (s : Setup := {}) : TestCase :=
  { name, run := do
      let r ← run src s
      if !r.ok then return some s!"failed: {ids r}"
      let got := texts r
      if got == split expected then return none
      return some s!"expected {split expected}, got {got}" }

/-- The diagnostics must have exactly these identifiers, in order. -/
def diags (name src : String) (expected : List String) (s : Setup := {}) : TestCase :=
  { name, run := do
      let r ← run src s
      if ids r == expected then return none
      return some s!"expected diagnostics {expected}, got {ids r}" }

/-- Preprocessing must fail, with errors of exactly these identifiers, in
order, and no other diagnostics. -/
def fails (name src : String) (expected : List String) (s : Setup := {}) : TestCase :=
  { name, run := do
      let r ← run src s
      if r.ok then return some s!"preprocessing succeeded, with diagnostics {ids r}"
      if ids r != expected then return some s!"expected errors {expected}, got {ids r}"
      if r.diagnostics.any (·.severity != .error) then return some "a diagnostic is not an error"
      return none }

/-- A custom check on the result. -/
def custom (name src : String) (f : Result → Option String) (s : Setup := {}) : TestCase :=
  { name, run := do return f (← run src s) }

/-- The output's identifiers other than `int`, each with its presumed file,
line and system-header flag, must be `expected`, with diagnostics of exactly
the identifiers `wantIds` and no error. -/
def located (name src : String) (expected : List (String × String × Nat × Bool))
    (wantIds : List String := []) (s : Setup := {}) : TestCase :=
  { name, run := do
      let r ← run src s
      let got := r.tokens.toList.filterMap fun t =>
        if t.kind == .ident && t.text != "int" then some (t.text, t.file, t.line, t.sysHeader)
        else none
      if r.ok && ids r == wantIds && got == expected then return none
      return some s!"ok {r.ok}, diagnostics {ids r}, got {got}" }

def c23 : Setup := { dialect := ⟨.c23, false⟩ }
def c11 : Setup := { dialect := ⟨.c11, false⟩ }

/-! ## The examples of the standard -/

def standardExamples : List TestCase := [
  -- C11 6.10.3.5 EXAMPLE 3.
  pp "6.10.3.5 EXAMPLE 3" "#define x 3
#define f(a) f(x * (a))
#undef x
#define x 2
#define g f
#define z z[0]
#define h g(~
#define m(a) a(w)
#define w 0,1
#define t(a) a
#define p() int
#define q(x) x
#define r(x,y) x ## y
#define str(x) # x
f(y+1) + f(f(z)) % t(t(g)(0) + t)(1);
g(x+(3,4)-w) | h 5) & m
(f)^m(m);
p() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };
char c[2][6] = { str(hello), str() };
" "f(2 * (y+1)) + f(2 * (f(2 * (z[0])))) % f(2 * (0)) + t(1);
f(2 * (2+(3,4)-0,1)) | f(2 * (~ 5)) & f(2 * (0,1))^m(0,1);
int i[] = { 1, 23, 4, 5, };
char c[2][6] = { \"hello\", \"\" };",
  -- EXAMPLE 4, with the file that `#include xstr(INCFILE(2).h)` names.
  pp "6.10.3.5 EXAMPLE 4" "#define str(s) # s
#define xstr(s) str(s)
#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", \\
 x ## s, x ## t)
#define INCFILE(n) vers ## n
#define glue(a, b) a ## b
#define xglue(a, b) glue(a, b)
#define HIGHLOW \"hello\"
#define LOW LOW \", world\"
debug(1, 2);
fputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away
 == 0) str(: @\\n), s);
#include xstr(INCFILE(2).h)
glue(HIGH, LOW);
xglue(HIGH, LOW)
" "printf(\"x\" \"1\" \"= %d, x\" \"2\" \"= %s\", x1, x2);
fputs(\"strncmp(\\\"abc\\\\0d\\\", \\\"abc\\\", '\\\\4') == 0\" \": @\\n\", s);
vers2_h_was_included
\"hello\";
\"hello\" \", world\""
    { files := [("vers2.h", "vers2_h_was_included\n")] },
  -- EXAMPLE 5.
  pp "6.10.3.5 EXAMPLE 5" "#define t(x,y,z) x ## y ## z
int j[] = { t(1,2,3), t(,4,5), t(6,,7), t(8,9,),
 t(10,,), t(,11,), t(,,12), t(,,) };
" "int j[] = { 123, 45, 67, 89, 10, 11, 12, };",
  -- EXAMPLE 6: valid redefinitions, then invalid ones.
  diags "6.10.3.5 EXAMPLE 6 (valid)" "#define OBJ_LIKE (1-1)
#define OBJ_LIKE /* white space */ (1-1) /* other */
#define FUNC_LIKE(a) ( a )
#define FUNC_LIKE( a )( /* note the white space */ \\
 a /* other stuff on this line
 */ )
" [],
  diags "6.10.3.5 EXAMPLE 6 (invalid)" "#define OBJ_LIKE (1-1)
#define FUNC_LIKE(a) ( a )
#define OBJ_LIKE (0) // different token sequence
#define OBJ_LIKE (1 - 1) // different white space
#define FUNC_LIKE(b) ( a ) // different parameter usage
#define FUNC_LIKE(b) ( b ) // different parameter spelling
" ["cpp.macro-redefined", "cpp.macro-redefined", "cpp.macro-redefined", "cpp.macro-redefined"],
  -- EXAMPLE 7.
  pp "6.10.3.5 EXAMPLE 7" "#define debug(...) fprintf(stderr, __VA_ARGS__)
#define showlist(...) puts(#__VA_ARGS__)
#define report(test, ...) ((test)?puts(#test):\\
 printf(__VA_ARGS__))
debug(\"Flag\");
debug(\"X = %d\\n\", x);
showlist(The first, second, and third items.);
report(x>y, \"x is %d but y is %d\", x, y);
" "fprintf(stderr, \"Flag\");
fprintf(stderr, \"X = %d\\n\", x);
puts(\"The first, second, and third items.\");
((x>y)?puts(\"x>y\"): printf(\"x is %d but y is %d\", x, y));",
  -- 6.10.3.3p4 EXAMPLE.
  pp "6.10.3.3 hash_hash" "#define hash_hash # ## #
#define mkstr(a) # a
#define in_between(a) mkstr(a)
#define join(c, d) in_between(c hash_hash d)
char p[] = join(x, y);
" "char p[] = \"x ## y\";",
  -- 6.10.3.4p4 EXAMPLE: either result is allowed; GCC and Clang give this.
  pp "6.10.3.4 f(2)(9)" "#define f(a) a*g
#define g(a) f(a)
f(2)(9)
" "2*9*g",
  -- C23 6.10.5.1 EXAMPLE (__VA_OPT__).
  pp "C23 __VA_OPT__ examples" "#define F(...) f(0 __VA_OPT__(,) __VA_ARGS__)
#define G(X, ...) f(0, X __VA_OPT__(,) __VA_ARGS__)
#define SDEF(sname, ...) S sname __VA_OPT__(= { __VA_ARGS__ })
#define EMP
F(a,b,c) F() F(EMP)
G(a,b,c) G(a,) G(a)
SDEF(foo); SDEF(bar, 1, 2);
#define H2(X, Y, ...) __VA_OPT__(X ## Y,) __VA_ARGS__
H2(a, b, c, d)
#define H3(X, ...) #__VA_OPT__(X##X X##X)
H3(, 0)
#define H4(X, ...) __VA_OPT__(a X ## X) ## b
H4(, 1)
#define H5A(...) __VA_OPT__()/**/__VA_OPT__()
#define H5B(X) a ## X ## b
#define H5C(X) H5B(X)
H5C(H5A())
" "f(0, a, b, c) f(0) f(0)
f(0, a, b, c) f(0, a) f(0, a)
S foo; S bar = { 1, 2 };
ab, c, d
\"\"
a b
ab" c23,
  -- C23 6.10.5.1: `__VA_OPT__` in the replacement of a macro whose
  -- arguments are empty.
  pp "__VA_OPT__ with an empty argument" "#define F(a, ...) [a __VA_OPT__(x)]
F(1) F(1,) F(1, 2)
" "[1] [1] [1 x]" c23
]

/-! ## Macro replacement -/

def replacement : List TestCase := [
  pp "object-like" "#define A 1 + 2\nA" "1 + 2",
  pp "function-like" "#define f(x, y) (x * y)\nf(1 + 2, 3)" "(1 + 2 * 3)",
  pp "not followed by (" "#define f(x) x\nf + f(1)" "f + 1",
  pp "( on a later line" "#define f(x) <x>\nf\n\n(2)" "<2>",
  pp "self-reference" "#define foo foo\nfoo" "foo",
  pp "indirect self-reference" "#define a a b\n#define b a\na" "a a",
  pp "mutual reference" "#define AA BB\n#define BB AA\nAA BB" "AA BB",
  pp "painted token stays painted" "#define f(x) x g\n#define g f\nf(1)(2)" "1 f(2)",
  pp "empty argument" "#define EMPTY\n#define g(x) [x]\ng(EMPTY) g()" "[] []",
  pp "parentheses in arguments" "#define f(x, y) x|y\nf((a, b), (c))" "(a, b)|(c)",
  pp "argument pre-expansion" "#define ONE 1\n#define f(x) x #x\nf(ONE)" "1 \"ONE\"",
  pp "stringify spacing" "#define s(x) #x\ns(  a   +\n b  ) s(\"\\n\" '\\'')"
    "\"a + b\" \"\\\"\\\\n\\\" '\\\\''\"",
  pp "paste forms a new token" "#define cat(a, b) a ## b\ncat(+, =) cat(x, 1) cat(<<, =)" "+= x1 <<=",
  pp "paste with a placemarker" "#define cat(a, b) a ## b\ncat(, y) cat(x, )" "y x",
  diags "invalid paste" "#define cat(a, b) a ## b\ncat(+, -)" ["cpp.invalid-paste"],
  pp "GNU comma deletion" "#define e(fmt, ...) f(fmt, ## __VA_ARGS__)\ne(1) e(1, 2)" "f(1) f(1, 2)",
  pp "named variadic parameter" "#define e(args...) f(args)\ne(1, 2)" "f(1, 2)",
  pp "a macro name from an argument" "#define f(x) x(1)\n#define g(y) [y]\nf(g)" "[1]",
  pp "a macro defined to its own name in an argument" "#define f(x) x\n#define a a\nf(a)" "a",
  pp "-D and -U in order" "A B C"
    "1 B 3" { userMacros := #[.define "A", .define "B=2", .undef "B", .define "C=3"] },
  -- As with the external preprocessor's features header, __has_builtin,
  -- __has_feature and __has_extension are defined after -D and -U.
  pp "-U and -D do not remove the feature queries"
    "#if defined __has_builtin && defined __has_feature && __has_builtin(__builtin_expect)\nyes\n#endif"
    "yes" { userMacros := #[.undef "__has_builtin", .define "__has_feature=0"] },
  pp "-include" "X" "1" { files := [("pre.h", "#define X 1\n")], preIncludes := #["pre.h"] },
  diags "macro arguments" "#define f(x) x\nf(1, 2) f()" ["cpp.macro-arguments"],
  diags "unterminated arguments" "#define f(x) x\nf(1" ["cpp.unterminated-arguments"],
  diags "# not followed by a parameter" "#define f(x) # y" ["cpp.stringify"],
  diags "## at the edge" "#define f(x) ## x\n#define g(x) x ##" ["cpp.paste-position", "cpp.paste-position"],
  diags "__VA_ARGS__ outside a variadic macro" "#define f(x) __VA_ARGS__" ["cpp.va-args"],
  diags "defined as a macro name" "#define defined 1" ["cpp.bad-macro-name"],
  diags "a redefined built-in" "#define __LINE__ 1" ["cpp.builtin-redefined"],
  -- An argument is macro-replaced once, however often it is used, and
  -- whatever white space precedes each use (GCC gives `{0, 0}, 1`).
  pp "an argument is replaced once" "#define DUP(x) x, x\n{DUP(__COUNTER__)}, __COUNTER__"
    "{0, 0}, 1",
  pp "__VA_OPT__ does not replace the arguments again"
    "#define V(...) __VA_OPT__(a) __VA_ARGS__\nV(__COUNTER__) __COUNTER__" "a 0 1" c23,
  pp "100000 empty macros" ("#define E\n" ++ String.join (List.replicate 100000 "E ") ++ "x") "x"
]

/-! ## Built-in macros -/

def builtins : List TestCase := [
  pp "__LINE__ and __FILE__" "__LINE__\n__LINE__ __FILE__" "1 2 \"main.c\"",
  -- The line of the macro name (as GCC; the standard leaves it open).
  pp "__LINE__ in a multi-line invocation" "#define f(x) x __LINE__\nf(a\n\n)" "a 2",
  pp "#line" "#line 100 \"foo.c\"\n__LINE__ __FILE__\n__LINE__" "100 \"foo.c\" 101",
  -- C11 6.10.4p5: the operands are macro-replaced even when the line number
  -- is written as a number (and, as in GCC, in a line marker too).
  pp "#line with a macro file name" "#define F \"mapped.c\"\n#define N 30\n#line 20 F\n__FILE__ __LINE__\n#line N\n__LINE__\n# 40 F\n__LINE__"
    "\"mapped.c\" 20 30 40",
  -- The escapes of a #line file name are interpreted as GCC 14 does
  -- (lean-c-frontend#345): hexadecimal with any number of digits, octal,
  -- the simple escapes, GNU \e and universal character names.
  pp "#line with a hexadecimal escape" "#line 1 \"a\\x41.c\"\n__FILE__" "\"aA.c\"",
  pp "#line with leading zeros in a hexadecimal escape" "#line 1 \"a\\x0041\\x00b.c\"\n__FILE__"
    "\"aA\u000b.c\"",
  pp "#line with octal and simple escapes"
    "#line 1 \"\\101\\\\\\\"\\'\\?\\n\\t\\e.c\"\n__FILE__" "\"A\\\\\\\"'?\\n\t\u001b.c\"",
  pp "#line with universal character names" "#line 1 \"\\u00e9\\U0001F600$.c\"\n__FILE__"
    "\"é😀$.c\"",
  pp "#line: the name ends at a NUL byte" "#line 1 \"a\\0b.c\"\n__FILE__" "\"a\"",
  custom "#line: escapes above 0xFF keep their low bits, with a warning"
    "#line 1 \"a\\x141\\x00000000000000000042\\503.c\"\n__FILE__" fun r =>
      if r.ok && texts r == ["\"aABC.c\""] && ids r == ["cpp.line", "cpp.line"] then none
      else some s!"{texts r} {ids r}",
  custom "#line: an unknown escape is its character, with a warning"
    "#line 1 \"a\\qb.c\"\n__FILE__" fun r =>
      if r.ok && texts r == ["\"aqb.c\""] && ids r == ["cpp.line"] then none
      else some s!"{texts r} {ids r}",
  fails "#line: \\x without hexadecimal digits" "#line 1 \"a\\xg.c\"\n__FILE__" ["cpp.line"],
  fails "#line: an incomplete universal character name" "#line 1 \"a\\u12.c\"" ["cpp.line"],
  fails "#line: a universal character name that is not valid" "#line 1 \"a\\u0041.c\""
    ["cpp.line"],
  -- A name made not UTF-8 by an escape is refused, at the marker's line,
  -- and so is `__FILE__` there, as with the external preprocessor.
  fails "#line: an escape that is not UTF-8" "#line 1 \"a\\xE9.c\"\nint x;"
    ["unsupported.non-utf8"],
  fails "#line: __FILE__ that is not UTF-8" "#line 1 \"a\\351.c\"\n__FILE__\n__FILE_NAME__"
    ["unsupported.non-utf8", "unsupported.non-utf8", "unsupported.non-utf8"],
  custom "#line: the name is in the diagnostics" "#line 7 \"a\\x41.c\"\n#warning w" fun r =>
    match r.diagnostics.toList.map (·.range.map (·.start)) with
    | [some p] => if p.file == "aA.c" && p.line == 7 then none else some s!"{p.file}:{p.line}"
    | ds => some s!"{ds.length} diagnostics",
  -- Every #line gives a line marker, as with GCC, even one that names the
  -- line the text is already on: the next token starts a line of its own.
  custom "#line to the same line" "a b;\n#line 1\nc;\n#line 1\n" fun r =>
    if r.text.endsWith "a b;\n# 1 \"main.c\"\nc;\n# 1 \"main.c\"\n" then none else some r.text,
  -- Line markers with flags 1 and 2 (#538), as GCC 14 and 15 read them:
  -- flag 1 enters a presumed file, flag 2 returns to the presumed includer
  -- only if it names that includer's file, and is otherwise ignored (with
  -- a warning, outside a system header), and the end of an included file
  -- resumes the includer where the chain of presumed includers ends.
  located "line marker: flag 2 naming another file than the includer is ignored"
    "# 1 \"v.h\" 1 3\nint a;\n# 6 \"other.c\" 2\nint b;\n"
    [("a", "v.h", 1, true), ("b", "v.h", 3, true)],
  located "line marker: flag 2 without an includer is ignored, with a warning"
    "int a;\n# 6 \"main.c\" 2\nint b;\n"
    [("a", "main.c", 1, false), ("b", "main.c", 3, false)] ["cpp.line"],
  located "line marker: flag 2 naming the includer returns to it"
    "# 1 \"v.h\" 1 3\nint a;\n# 6 \"main.c\" 2\nint b;\n"
    [("a", "v.h", 1, true), ("b", "main.c", 6, false)],
  located "line marker: flag 2 returns one entered file at a time"
    "# 1 \"a.h\" 1\nint a;\n# 1 \"b.h\" 1 3\nint b;\n# 7 \"main.c\" 2\nint d;\n# 5 \"a.h\" 2\nint e;\n"
    [("a", "a.h", 1, false), ("b", "b.h", 1, true), ("d", "b.h", 3, true), ("e", "a.h", 5, false)],
  located "line marker: the includer's name is its presumed name"
    "#line 10 \"ren.c\"\nint z;\n# 1 \"v.h\" 1 3\nint a;\n# 5 \"ren.c\" 2\nint b;\n"
    [("z", "ren.c", 10, false), ("a", "v.h", 1, true), ("b", "ren.c", 5, false)],
  located "line marker: an included file that ends in an entered file"
    "#include \"kh.h\"\nint m;\nint n;\n" [("k", "kh.h", 1, false), ("x", "x.h", 1, false),
      ("m", "kh.h", 3, false), ("n", "kh.h", 4, false)]
    (s := { files := [("kh.h", "int k;\n# 1 \"x.h\" 1\nint x;\n")] }),
  located "line marker: an included file that returns to its includer's file"
    "int pre;\n\n#include \"mh.h\"\nint m;\nint n;\n"
    [("pre", "main.c", 1, false), ("h1", "mh.h", 1, false), ("h2", "main.c", 30, true),
      ("h3", "main.c", 34, true), ("m", "main.c", 34, true), ("n", "main.c", 35, true)]
    (s := { files := [("mh.h", "int h1;\n# 30 \"main.c\" 2 3\nint h2;\n\n\n\nint h3;\n")] }),
  located "line marker: an included file that returns to its includer's file on its last line"
    "#include \"uh.h\"\nint m;\n" [("h1", "uh.h", 1, false), ("m", "main.c", 30, false)]
    (s := { files := [("uh.h", "int h1;\n# 30 \"main.c\" 2\n")] }),
  located "line marker: an included file without a final new-line that returns to its includer's file"
    "#include \"sh.h\"\nint m;\n"
    [("h1", "sh.h", 1, false), ("h2", "main.c", 30, false), ("m", "main.c", 30, false)]
    (s := { files := [("sh.h", "int h1;\n# 30 \"main.c\" 2\nint h2;")] }),
  located "line marker: flags 1, 3 and 4" "# 5 \"x.c\" 1 3 4\nint b;\n" [("b", "x.c", 5, true)],
  located "line marker: tokens after flag 4" "# 5 \"x.c\" 3 4 4\nint b;\n" [("b", "x.c", 5, true)]
    ["cpp.extra-tokens"],
  fails "line marker: flag 1 after 3" "# 5 \"x.c\" 3 1\nint b;\n" ["cpp.line"],
  fails "line marker: flag 4 without 3" "# 5 \"x.c\" 4\nint b;\n" ["cpp.line"],
  fails "line marker: flag 3 twice" "# 5 \"x.c\" 3 3\nint b;\n" ["cpp.line"],
  fails "line marker: flags 1 and 2" "# 1 \"v.h\" 1\n# 6 \"main.c\" 1 2\nint b;\n" ["cpp.line"],
  fails "line marker: flag 5" "# 5 \"x.c\" 5\nint b;\n" ["cpp.line"],
  -- A header ending in CR LF returns to the line after its last line, as an
  -- LF ending does not (GCC 15).
  located "line marker: an included file ending in CR LF that returns to its includer's file"
    "#include \"ch.h\"\nint m;\n"
    [("h1", "ch.h", 1, false), ("h2", "main.c", 30, false), ("m", "main.c", 31, false)]
    (s := { files := [("ch.h", "int h1;\r\n# 30 \"main.c\" 2\r\nint h2;\r\n")] }),
  -- The presumed includer of an `-include` file is `<command-line>`, not
  -- the main file.
  located "line marker: flag 2 naming the main file in an -include file is ignored"
    "int m;\n" [("a", "fh.h", 1, false), ("b", "fh.h", 3, false), ("m", "main.c", 1, false)]
    ["cpp.line"]
    (s := { files := [("fh.h", "int a;\n# 40 \"main.c\" 2\nint b;\n")], preIncludes := #["fh.h"] }),
  located "line marker: flag 2 naming <command-line> in an -include file"
    "int m;\n" [("a", "gh.h", 1, false), ("m", "main.c", 1, false)]
    (s := { files := [("gh.h", "int a;\n# 1 \"<command-line>\" 2\n")], preIncludes := #["gh.h"] }),
  -- The file name of a line marker is macro-replaced, its flags are not.
  located "line marker: a macro file name" "#define F \"v.h\"\n# 40 F 1 3\nint b;\n"
    [("b", "v.h", 40, true)],
  fails "line marker: a macro flag" "#define M 3\n# 40 \"v.h\" 1 M\nint b;\n" ["cpp.line"],
  -- The end of an included file after a line marker with flag 2 returned
  -- past its includer (#556): the includer goes on at the first line of the
  -- file's last logical line, or at the line after it when that line has a
  -- splice (with either new-line, and without a final new-line) or ends in
  -- CR LF, as GCC 14 and 15 count.
  pp "line marker: __LINE__ after a return from a file ending in a splice"
    "#line 12 \"top.c\"\n#include \"generated.h\"\n__LINE__\n" "int d; 47"
    (s := { files := [("generated.h", "# 45 \"top.c\" 2\nint \\\nd;\n")] }),
  located "line marker: the end of a file whose last line has a splice"
    "#include \"e1.h\"\nint m;\n" [("d", "main.c", 46, false), ("m", "main.c", 47, false)]
    (s := { files := [("e1.h", "# 45 \"main.c\" 2\nint \\\nd;\n")] }),
  located "line marker: the end of a file whose last line has a splice, in CR LF"
    "#include \"e2.h\"\nint m;\n" [("d", "main.c", 46, false), ("m", "main.c", 47, false)]
    (s := { files := [("e2.h", "# 45 \"main.c\" 2\r\nint \\\r\nd;\r\n")] }),
  located "line marker: the end of a file whose last line has a splice, without a new-line"
    "#include \"e3.h\"\nint m;\n" [("d", "main.c", 46, false), ("m", "main.c", 47, false)]
    (s := { files := [("e3.h", "# 45 \"main.c\" 2\nint \\\nd;")] }),
  located "line marker: the end of a file whose last line has two splices"
    "#include \"e4.h\"\nint m;\n" [("d", "main.c", 47, false), ("m", "main.c", 48, false)]
    (s := { files := [("e4.h", "# 45 \"main.c\" 2\nint \\\n\\\nd;\n")] }),
  located "line marker: the end of a file whose last line is spliced to a blank line"
    "#include \"e5.h\"\nint m;\n" [("d", "main.c", 45, false), ("m", "main.c", 47, false)]
    (s := { files := [("e5.h", "# 45 \"main.c\" 2\nint d; \\\n\n")] }),
  located "line marker: the end of a file whose last line is a continued // comment"
    "#include \"e6.h\"\nint m;\n" [("d", "main.c", 45, false), ("m", "main.c", 47, false)]
    (s := { files := [("e6.h", "# 45 \"main.c\" 2\nint d; // c \\\n x\n")] }),
  located "line marker: the end of a file whose last line ends in a splice"
    "#include \"e7.h\"\nint m;\n" [("d", "main.c", 45, false), ("m", "main.c", 47, false)]
    (s := { files := [("e7.h", "# 45 \"main.c\" 2\nint d;\\\n")] }),
  located "line marker: the end of a file with a splice before its last line"
    "#include \"e8.h\"\nint m;\n"
    [("d", "main.c", 46, false), ("e", "main.c", 47, false), ("m", "main.c", 47, false)]
    (s := { files := [("e8.h", "# 45 \"main.c\" 2\nint \\\nd;\nint e;\n")] }),
  located "line marker: the end of a file with a splice before its last line, in CR LF"
    "#include \"e9.h\"\nint m;\n"
    [("d", "main.c", 46, false), ("e", "main.c", 47, false), ("m", "main.c", 48, false)]
    (s := { files := [("e9.h", "# 45 \"main.c\" 2\r\nint \\\r\nd;\r\nint e;\r\n")] }),
  located "line marker: the end of a file without splices, in LF"
    "#include \"ea.h\"\nint m;\n" [("d", "main.c", 45, false), ("m", "main.c", 45, false)]
    (s := { files := [("ea.h", "# 45 \"main.c\" 2\nint d;\n")] }),
  located "line marker: the end of a file without splices, in CR LF"
    "#include \"eb.h\"\nint m;\n" [("d", "main.c", 45, false), ("m", "main.c", 46, false)]
    (s := { files := [("eb.h", "# 45 \"main.c\" 2\r\nint d;\r\n")] }),
  located "line marker: the end of a file whose splice is before the line marker"
    "#include \"ec.h\"\nint m;\n"
    [("q", "ec.h", 2, false), ("d", "main.c", 45, false), ("m", "main.c", 45, false)]
    (s := { files := [("ec.h", "int \\\nq;\n# 45 \"main.c\" 2\nint d;\n")] }),
  -- (Codex review) A line marker that is the file's last logical line goes
  -- on at the line it names, a splice in it aside; a last line made of
  -- splices only is a spliced last line; and a line after a line ending
  -- that starts with a splice is the next physical line.
  located "line marker: the end of a file whose last line is a spliced line marker"
    "#include \"f1.h\"\nint m;\n" [("q", "f1.h", 1, false), ("m", "main.c", 45, false)]
    (s := { files := [("f1.h", "int q;\n# 45 \"main.c\" 2 \\\n")] }),
  located "line marker: the end of a file whose last line is made of splices only"
    "#include \"f2.h\"\nint m;\n" [("k", "main.c", 45, false), ("m", "main.c", 48, false)]
    (s := { files := [("f2.h", "# 45 \"main.c\" 2\nint k;\n\\\n")] }),
  located "line marker: the end of a file whose line after the marker is made of splices only"
    "#include \"f3.h\"\nint m;\n" [("m", "main.c", 47, false)]
    (s := { files := [("f3.h", "# 45 \"main.c\" 2\n\\\n")] }),
  located "line marker: a line that starts with a splice after a line marker"
    "# 45 \"main.c\"\n\\\nint x;\nint y;\n" [("x", "main.c", 46, false), ("y", "main.c", 47, false)],
  -- (Codex review) An empty file name with flag 2 names the presumed
  -- includer, and with flag 1 is `<stdin>`.
  located "line marker: flag 2 with an empty file name returns to the includer"
    "# 1 \"v.h\" 1\nint a;\n# 2 \"\" 2\nint b;\n" [("a", "v.h", 1, false), ("b", "main.c", 2, false)],
  located "line marker: flag 1 with an empty file name enters <stdin>"
    "# 1 \"v.h\" 1\n# 2 \"\" 1\nint b;\n# 3 \"\" 2\nint c;\n"
    [("b", "<stdin>", 2, false), ("c", "v.h", 3, false)],
  located "line marker: flag 2 with an empty file name and no includer is ignored"
    "int a;\n# 7 \"\" 2\nint b;\n" [("a", "main.c", 1, false), ("b", "main.c", 3, false)]
    ["cpp.line"],
  pp "__INCLUDE_LEVEL__ after flag 2 with an empty file name"
    "# 1 \"v.h\" 1\n__INCLUDE_LEVEL__\n# 2 \"\" 2\n__INCLUDE_LEVEL__\n" "1 0",
  -- (Codex review) `_Pragma` is not carried out in the operands of a line
  -- marker, `#line`, `#if` or `#include`, as GCC does not.
  fails "line marker: _Pragma in a file name"
    "#define F() _Pragma(\"once\") \"v.h\"\n# 42 F() 1\nint b;\n" ["cpp.line"],
  fails "#line: _Pragma in a file name"
    "#define F _Pragma(\"message(\\\"hi\\\")\") \"v.h\"\n#line 42 F\nint b;\n" ["cpp.line"],
  fails "#if: _Pragma in the expression"
    "#define F _Pragma(\"message(\\\"hi\\\")\") 1\n#if F\n#endif\n" ["cpp.if-syntax"],
  fails "#include: _Pragma in the header name"
    "#define H _Pragma(\"message(\\\"hi\\\")\") \"a.h\"\n#include H\n" ["cpp.include-syntax"]
    (s := { files := [("a.h", "int a;\n")] }),
  -- A line marker's file name is the first token of the replacement of
  -- what follows the number: a function-like macro's invocation is read
  -- whole, the rest of its replacement is dropped, and the flags are the
  -- tokens after the invocation (#557, as GCC 14 and 15).
  located "line marker: a function-like macro file name"
    "#define SRC() \"g.c\"\n# 42 SRC() 1\nint b;\n" [("b", "g.c", 42, false)],
  located "line marker: a function-like macro file name with an argument"
    "#define S(x) x\n# 42 S ( \"g.c\" ) 1 3\nint b;\n" [("b", "g.c", 42, true)],
  located "line marker: a macro file name that names a function-like macro"
    "#define SRC() \"g.c\"\n#define G SRC\n# 42 G() 1\nint b;\n" [("b", "g.c", 42, false)],
  located "line marker: a function-like macro file name that returns to the includer"
    "#define SRC() \"main.c\"\n# 1 \"v.h\" 1\nint a;\n# 42 SRC() 2\nint b;\n"
    [("a", "v.h", 1, false), ("b", "main.c", 42, false)],
  located "line marker: the rest of a file name's replacement is dropped"
    "#define F \"g.c\" 3 x\n# 42 F 1\nint b;\n" [("b", "g.c", 42, false)],
  located "line marker: a file name's argument can hold a flag"
    "#define F(x, y) x\n# 42 F(\"g.c\", 1) 3\nint b;\n" [("b", "g.c", 42, true)],
  located "line marker: an empty replacement before the file name"
    "#define E\n#define S()\n# 42 E S() \"g.c\" 3\nint b;\n" [("b", "g.c", 42, true)],
  fails "line marker: a function-like macro name without arguments as the file name"
    "#define SRC() \"g.c\"\n# 42 SRC 1\nint b;\n" ["cpp.line"],
  fails "line marker: a file name with an unterminated invocation"
    "#define S(x) x\n# 42 S(\"g.c\"\nint b;\n" ["cpp.unterminated-arguments", "cpp.line"],
  diags "line marker: a function-like macro flag"
    "#define T() 3\n# 42 \"g.c\" T()\nint b;\n" ["cpp.line", "cpp.extra-tokens"],
  located "#line with a function-like macro file name"
    "#define SRC() \"g.c\"\n#line 42 SRC()\nint b;\n" [("b", "g.c", 42, false)],
  -- `__INCLUDE_LEVEL__` is the depth of the chain of presumed includers,
  -- which line markers with flags 1 and 2 change (#558); the end of an
  -- included file after a return past its includer counts too, and below 0
  -- GCC writes the count as an `unsigned int` (GCC 13 to 15).
  pp "__INCLUDE_LEVEL__ after line markers with flags 1 and 2"
    "__INCLUDE_LEVEL__\n# 40 \"g.h\" 1\n__INCLUDE_LEVEL__\n# 5 \"main.c\" 2\n__INCLUDE_LEVEL__\n"
    "0 1 0",
  pp "__INCLUDE_LEVEL__ after line markers in an included file"
    "#include \"il.h\"\n__INCLUDE_LEVEL__\n" "1 2 1 0"
    (s := { files := [("il.h",
      "__INCLUDE_LEVEL__\n# 1 \"x.h\" 1\n__INCLUDE_LEVEL__\n# 3 \"il.h\" 2\n__INCLUDE_LEVEL__\n")] }),
  pp "__INCLUDE_LEVEL__ after an included file that leaves an entered file open"
    "#include \"im.h\"\n__INCLUDE_LEVEL__\n" "1 2 1"
    (s := { files := [("im.h", "__INCLUDE_LEVEL__\n# 1 \"x.h\" 1\n__INCLUDE_LEVEL__\n")] }),
  pp "__INCLUDE_LEVEL__ after an ignored line marker with flag 2"
    "#include \"in.h\"\n__INCLUDE_LEVEL__\n" "1 1 0"
    (s := { files := [("in.h", "__INCLUDE_LEVEL__\n# 9 \"nope.c\" 2\n__INCLUDE_LEVEL__\n")] }),
  pp "__INCLUDE_LEVEL__ after a return past the includer"
    "#include \"io.h\"\n__INCLUDE_LEVEL__\n#include \"ip.h\"\n" "1 0 4294967295 0"
    (s := { files := [("io.h", "__INCLUDE_LEVEL__\n# 30 \"main.c\" 2\n__INCLUDE_LEVEL__\n"),
                      ("ip.h", "__INCLUDE_LEVEL__\n")] }),
  -- (Codex review) Below depth 0, an entered or included file has no
  -- includer to return to, and the depth goes up by one; an included file
  -- then ends in its last presumed file.
  pp "__INCLUDE_LEVEL__ after entering a file below depth 0"
    "#include \"ir.h\"\n__INCLUDE_LEVEL__\n# 5 \"virtual.h\" 1\n__INCLUDE_LEVEL__\n# 7 \"main.c\" 2\n__INCLUDE_LEVEL__ __FILE__\n# 5 \"w.h\" 1\n__INCLUDE_LEVEL__\n# 6 \"virtual.h\" 2\n__INCLUDE_LEVEL__\n"
    "4294967295 0 0 \"virtual.h\" 1 0"
    (s := { files := [("ir.h", "# 30 \"main.c\" 2\n")] }),
  pp "__INCLUDE_LEVEL__ after including a file below depth 0"
    "#include \"is.h\"\n#include \"it.h\"\n__INCLUDE_LEVEL__ __FILE__\n" "0 0 4294967295 \"it.h\""
    (s := { files := [("is.h", "# 30 \"main.c\" 2\n"),
                      ("it.h", "__INCLUDE_LEVEL__\n# 9 \"main.c\" 2\n__INCLUDE_LEVEL__\n")] }),
  pp "__INCLUDE_LEVEL__ in an -include file that returns to <command-line>"
    "__INCLUDE_LEVEL__\n" "1 0 4294967295"
    (s := { files := [("iq.h", "__INCLUDE_LEVEL__\n# 1 \"<command-line>\" 2\n__INCLUDE_LEVEL__\n")],
            preIncludes := #["iq.h"] }),
  -- An included file whose last logical line is a line marker with flag 1
  -- returns to the line its end goes on at, as GCC 14 and 15 count it
  -- (#568): the marker's line, or the line after it when it has a splice or
  -- ends in CR LF; an `#include` that is the last line without a final
  -- new-line returns to the line after it, as one with the new-line does.
  located "line marker: an include whose last line is a line marker with flag 1"
    "#include \"g1.h\"\nint m;\n"
    [("x", "g1.h", 1, false), ("m", "g1.h", 2, false)]
    (s := { files := [("g1.h", "int x;\n# 90 \"generated.h\" 1\n")] }),
  located "line marker: an include whose last line is a line marker with flag 1, without a new-line"
    "#include \"g2.h\"\nint m;\n"
    [("x", "g2.h", 1, false), ("m", "g2.h", 2, false)]
    (s := { files := [("g2.h", "int x;\n# 90 \"generated.h\" 1")] }),
  located "line marker: an include whose last line is a line marker with flag 1 and a // comment"
    "#include \"g3.h\"\nint m;\n"
    [("x", "g3.h", 1, false), ("m", "g3.h", 2, false)]
    (s := { files := [("g3.h", "int x;\n# 90 \"generated.h\" 1 // c\n")] }),
  located "line marker: an include whose last line is a line marker with flag 1 and a block comment"
    "#include \"g4.h\"\nint m;\n"
    [("x", "g4.h", 1, false), ("m", "g4.h", 2, false)]
    (s := { files := [("g4.h", "int x;\n# 90 \"generated.h\" 1 /* c */\n")] }),
  located "line marker: an include whose line marker with flag 1 starts a block comment that ends the file"
    "#include \"g5.h\"\nint m;\n"
    [("x", "g5.h", 1, false), ("m", "g5.h", 3, false)]
    (s := { files := [("g5.h", "int x;\n# 90 \"generated.h\" 1 /* c\n d */\n")] }),
  located "line marker: an include that is only a line marker with flag 1"
    "#include \"g6.h\"\nint m;\n"
    [("m", "g6.h", 1, false)]
    (s := { files := [("g6.h", "# 90 \"generated.h\" 1\n")] }),
  located "line marker: an include whose last line is a line marker with flags 1 and 3"
    "#include \"g7.h\"\nint m;\n"
    [("x", "g7.h", 1, false), ("m", "g7.h", 2, false)]
    (s := { files := [("g7.h", "int x;\n# 90 \"generated.h\" 1 3\n")] }),
  located "line marker: an include whose last line is a line marker with flag 1 after #line"
    "#include \"g8.h\"\nint m;\n"
    [("x", "g8.h", 30, false), ("m", "g8.h", 31, false)]
    (s := { files := [("g8.h", "#line 30\nint x;\n# 90 \"generated.h\" 1\n")] }),
  located "line marker: an include whose last line is a line marker with flag 1 after another"
    "#include \"g9.h\"\nint m;\n"
    [("a", "p1.h", 79, false), ("m", "p1.h", 80, false)]
    (s := { files := [("g9.h", "# 79 \"p1.h\" 1\nint a;\n# 50 \"p2.h\" 1\n")] }),
  located "line marker: an include that is two line markers with flag 1"
    "#include \"ga.h\"\nint m;\n"
    [("m", "p1.h", 79, false)]
    (s := { files := [("ga.h", "# 79 \"p1.h\" 1\n# 50 \"p2.h\" 1\n")] }),
  located "line marker: an include whose last line is a line marker with flag 1 after a return past the includer"
    "#include \"gb.h\"\nint m;\n"
    [("x", "gb.h", 1, false), ("y", "main.c", 40, false), ("m", "main.c", 41, false)]
    (s := { files := [("gb.h", "int x;\n# 40 \"main.c\" 2\nint y;\n# 9 \"generated.h\" 1\n")] }),
  located "line marker: a nested include whose last line is a line marker with flag 1"
    "#include \"gc.h\"\nint m;\n"
    [("c", "gc.h", 1, false), ("x", "gd.h", 1, false), ("k", "gd.h", 2, false), ("m", "gc.h", 3, false)]
    (s := { files := [("gc.h", "int c;\n#include \"gd.h\"\nint k;\n"), ("gd.h", "int x;\n# 90 \"generated.h\" 1\n")] }),
  located "line marker: a line marker with flag 1 that ends a spliced last line"
    "#include \"ge.h\"\nint m;\n"
    [("x", "ge.h", 1, false), ("m", "ge.h", 4, false)]
    (s := { files := [("ge.h", "int x;\n# 90 \"generated.h\" 1 \\\n")] }),
  located "line marker: a spliced line marker with flag 1 without a new-line"
    "#include \"gf.h\"\nint m;\n"
    [("x", "gf.h", 1, false), ("m", "gf.h", 4, false)]
    (s := { files := [("gf.h", "int x;\n# 90 \"generated.h\" \\\n1")] }),
  located "line marker: a line marker with flag 1 without a new-line, in CR LF"
    "#include \"gg.h\"\nint m;\n"
    [("x", "gg.h", 1, false), ("m", "gg.h", 2, false)]
    (s := { files := [("gg.h", "int x;\r\n# 90 \"generated.h\" 1")] }),
  located "line marker: a line marker with flag 1 followed by a line of splices only"
    "#include \"gh.h\"\nint m;\n"
    [("x", "gh.h", 1, false), ("m", "gh.h", 3, false)]
    (s := { files := [("gh.h", "int x;\n# 90 \"generated.h\" 1\n\\\n")] }),
  located "line marker: a line marker with flag 1 followed by a blank last line"
    "#include \"gi.h\"\nint m;\n"
    [("x", "gi.h", 1, false), ("m", "gi.h", 3, false)]
    (s := { files := [("gi.h", "int x;\n# 90 \"generated.h\" 1\n\n")] }),
  located "line marker: a last line marker with flag 1, in CR LF"
    "#include \"gj.h\"\nint m;\n"
    [("x", "gj.h", 1, false), ("m", "gj.h", 3, false)]
    (s := { files := [("gj.h", "int x;\r\n# 90 \"generated.h\" 1\r\n")] }),
  located "line marker: a spliced last line marker with flag 1"
    "#include \"gk.h\"\nint m;\n"
    [("x", "gk.h", 1, false), ("m", "gk.h", 4, false)]
    (s := { files := [("gk.h", "int x;\n# 90 \"generated.h\" \\\n1\n")] }),
  located "line marker: a line marker with flag 1 followed by an #include as the last line"
    "#include \"gl.h\"\nint m;\n"
    [("x", "gl.h", 1, false), ("y", "gm.h", 1, false), ("m", "gl.h", 3, false)]
    (s := { files := [("gl.h", "int x;\n# 90 \"generated.h\" 1\n#include \"gm.h\"\n"), ("gm.h", "int y;\n")] }),
  located "line marker: a line marker with flag 1 followed by an #include without a new-line"
    "#include \"gn.h\"\nint m;\n"
    [("x", "gn.h", 1, false), ("y", "go.h", 1, false), ("m", "gn.h", 3, false)]
    (s := { files := [("gn.h", "int x;\n# 90 \"generated.h\" 1\n#include \"go.h\""), ("go.h", "int y;\n")] }),
  located "line marker: a line marker with flag 1 followed by #line as the last line"
    "#include \"gp.h\"\nint m;\n"
    [("x", "generated.h", 9, false), ("m", "gp.h", 2, false)]
    (s := { files := [("gp.h", "# 9 \"generated.h\" 1\nint x;\n#line 90\n")] }),
  located "line marker: a last line marker with flag 1 in an -include file"
    "int m;\n"
    [("x", "gq.h", 1, false), ("m", "gq.h", 2, false)]
    (s := { files := [("gq.h", "int x;\n# 90 \"generated.h\" 1\n")], preIncludes := #["gq.h"] }),
  located "line marker: an #include without a new-line after a return past the includer"
    "#include \"h1.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("h1.h", "# 75 \"main.c\" 2\n#include \"h2.h\""), ("h2.h", "int y;\n")] }),
  located "line marker: an #include with a new-line after a return past the includer"
    "#include \"h3.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("h3.h", "# 75 \"main.c\" 2\n#include \"h2.h\"\n"), ("h2.h", "int y;\n")] }),
  located "line marker: a spliced #include without a new-line after a return past the includer"
    "#include \"h4.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 77, false)]
    (s := { files := [("h4.h", "# 75 \"main.c\" 2\n#include \\\n\"h2.h\""), ("h2.h", "int y;\n")] }),
  located "line marker: an #include ending in a splice after a return past the includer"
    "#include \"h5.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 77, false)]
    (s := { files := [("h5.h", "# 75 \"main.c\" 2\n#include \"h2.h\" \\\n"), ("h2.h", "int y;\n")] }),
  located "line marker: an #include ending in a backslash after a return past the includer"
    "#include \"h6.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 76, false)] ["cpp.extra-tokens"]
    (s := { files := [("h6.h", "# 75 \"main.c\" 2\n#include \"h2.h\" \\"), ("h2.h", "int y;\n")] }),
  located "line marker: an #include and a block comment without a new-line after a return past the includer"
    "#include \"h7.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 77, false)]
    (s := { files := [("h7.h", "# 75 \"main.c\" 2\n#include \"h2.h\" /* c\n d */"), ("h2.h", "int y;\n")] }),
  located "line marker: an #include ending in CR after a return past the includer"
    "#include \"h8.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("h8.h", "# 75 \"main.c\" 2\n#include \"h2.h\"\r"), ("h2.h", "int y;\n")] }),
  located "line marker: an #include without a new-line, in CR LF, after a return past the includer"
    "#include \"h9.h\"\nint m;\n"
    [("y", "h2.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("h9.h", "# 75 \"main.c\" 2\r\n#include \"h2.h\""), ("h2.h", "int y;\n")] }),
  located "line marker: an #include without a new-line of a file ending in a line marker with flag 1"
    "#include \"ha.h\"\nint m;\n"
    [("y", "hb.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("ha.h", "# 75 \"main.c\" 2\n#include \"hb.h\""), ("hb.h", "int y;\n# 5 \"generated.h\" 1\n")] }),
  custom "#include without a new-line: the return to its includer's line after it"
    "#include \"hc.h\"\n" (fun r =>
      if (r.text.splitOn "# 3 \"hc.h\" 2\n").length == 2 then none else some r.text)
    (s := { files := [("hc.h", "int o;\n#include \"h2.h\""), ("h2.h", "int y;\n")] }),
  -- An `#include` that enters no file (`#pragma once`, `#import`, an
  -- include guard) as the last line, after a line marker with flag 2 that
  -- returned past the includer: the end of the file goes on at the line
  -- after the `#include`, as after one that enters a file (#571), with or
  -- without a final new-line; checked against gcc14-gcc -E and GCC 15.
  located "skipped #include: #pragma once as the last line after a return past the includer"
    "#include \"s1.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("m", "main.c", 76, false)]
    (s := { files := [("s1.h", "#include \"so.h\"\n# 75 \"main.c\" 2\n#include \"so.h\"\n"),
                      ("so.h", "#pragma once\nint y;\n")] }),
  located "skipped #include: #pragma once without a new-line after a return past the includer"
    "#include \"s2.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("m", "main.c", 76, false)]
    (s := { files := [("s2.h", "#include \"so.h\"\n# 75 \"main.c\" 2\n#include \"so.h\""),
                      ("so.h", "#pragma once\nint y;\n")] }),
  located "skipped #include: an include guard as the last line after a return past the includer"
    "#include \"s3.h\"\nint m;\n"
    [("y", "sg.h", 3, false), ("m", "main.c", 76, false)]
    (s := { files := [("s3.h", "#include \"sg.h\"\n# 75 \"main.c\" 2\n#include \"sg.h\"\n"),
                      ("sg.h", "#ifndef SG\n#define SG\nint y;\n#endif\n")] }),
  located "skipped #include: an include guard without a new-line after a return past the includer"
    "#include \"s4.h\"\nint m;\n"
    [("y", "sg.h", 3, false), ("m", "main.c", 76, false)]
    (s := { files := [("s4.h", "#include \"sg.h\"\n# 75 \"main.c\" 2\n#include \"sg.h\""),
                      ("sg.h", "#ifndef SG\n#define SG\nint y;\n#endif\n")] }),
  located "skipped #include: #import without a new-line after a return past the includer"
    "#include \"s5.h\"\nint m;\n"
    [("y", "s2.h", 1, false), ("m", "main.c", 76, false)]
    (s := { files := [("s5.h", "#import \"s2.h\"\n# 75 \"main.c\" 2\n#import \"s2.h\""),
                      ("s2.h", "int y;\n")] }),
  located "skipped #include: #include_next and #pragma once as the last line after a return past the includer"
    "#include <s6.h>\nint m;\n"
    [("m", "main.c", 76, false)]
    (s := { files := [("one/s6.h", "#include <sn.h>\n# 75 \"main.c\" 2\n#include_next <sn.h>"),
                      ("one/sn.h", "#include_next <sn.h>\n"), ("two/sn.h", "#pragma once\n")],
            dirs := [("one", false), ("two", false)] }),
  located "skipped #include: an include guard and a block comment after a return past the includer"
    "#include \"s7.h\"\nint m;\n"
    [("y", "sg.h", 3, false), ("m", "main.c", 77, false)]
    (s := { files := [("s7.h", "#include \"sg.h\"\n# 75 \"main.c\" 2\n#include \"sg.h\" /* c\n d */"),
                      ("sg.h", "#ifndef SG\n#define SG\nint y;\n#endif\n")] }),
  located "skipped #include: #pragma once without a new-line, in CR LF, after a return past the includer"
    "#include \"s8.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("m", "main.c", 76, false)]
    (s := { files := [("s8.h", "#include \"so.h\"\r\n# 75 \"main.c\" 2\r\n#include \"so.h\""),
                      ("so.h", "#pragma once\nint y;\n")] }),
  located "skipped #include: #pragma once as the last line after a return below depth 0"
    "#include \"s9.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("b", "main.c", 30, false), ("a", "main.c", 30, false),
     ("m", "main.c", 32, false)]
    (s := { files := [("s9.h", "#include \"so.h\"\n# 75 \"main.c\" 2\n#include \"sb.h\"\nint a;\n#include \"so.h\""),
                      ("sb.h", "# 30 \"main.c\" 2\nint b;\n"), ("so.h", "#pragma once\nint y;\n")] }),
  located "skipped #include: #pragma once as the last line of a nested include"
    "#include \"sw.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("w", "main.c", 81, false), ("m", "main.c", 81, false)]
    (s := { files := [("sw.h", "#include \"st.h\"\nint w;\n"),
                      ("st.h", "#include \"so.h\"\n# 75 \"sw.h\" 2\n# 80 \"main.c\" 2\n#include \"so.h\""),
                      ("so.h", "#pragma once\nint y;\n")] }),
  located "skipped #include: #pragma once as the last line after a return to a nested includer"
    "#include \"sx.h\"\nint m;\n"
    [("y", "so.h", 2, false), ("w", "main.c", 2, false), ("m", "main.c", 2, false)]
    (s := { files := [("sx.h", "#include \"sy.h\"\nint w;\n"),
                      ("sy.h", "#include \"so.h\"\n# 40 \"sx.h\" 2\n#include \"so.h\""),
                      ("so.h", "#pragma once\nint y;\n")] }),
  located "an empty file's #include without a new-line after a return past the includer"
    "#include \"sz.h\"\nint m;\n"
    [("m", "main.c", 76, false)]
    (s := { files := [("sz.h", "# 75 \"main.c\" 2\n#include \"se.h\""), ("se.h", "")] }),
  -- In an unterminated group: the skipped #include of a `__has_include`
  -- group goes on at the line after it; one in a false group is not a
  -- directive (the last line). `m` is not in the output, after the error:
  -- the `#warning` shows the line.
  custom "skipped #include: #pragma once in an unterminated __has_include group after a return"
    "#include \"sh.h\"\n#warning m\n" (fun r =>
      let w := r.diagnostics.toList.filter (·.id == "cpp.warning")
      if ids r == ["cpp.unterminated-conditional", "cpp.warning"] &&
          (w.map (·.range.map (·.start.line))) == [some 77] then none
          else some s!"{ids r} {w.map (·.range.map (·.start.line))}")
    (s := { files := [("sh.h", "#include \"so.h\"\n# 75 \"main.c\" 2\n#if __has_include(\"so.h\")\n#include \"so.h\""),
                      ("so.h", "#pragma once\nint y;\n")] }),
  custom "an #include in an unterminated false group after a return"
    "#include \"sf.h\"\n#warning m\n" (fun r =>
      let w := r.diagnostics.toList.filter (·.id == "cpp.warning")
      if ids r == ["cpp.unterminated-conditional", "cpp.warning"] &&
          (w.map (·.range.map (·.start.line))) == [some 76] then none
          else some s!"{ids r} {w.map (·.range.map (·.start.line))}")
    (s := { files := [("sf.h", "# 75 \"main.c\" 2\n#if 0\n#include \"so.h\""), ("so.h", "int y;\n")] }),
  pp "__COUNTER__" "__COUNTER__ __COUNTER__ __COUNTER__" "0 1 2",
  pp "__INCLUDE_LEVEL__ and __BASE_FILE__" "__INCLUDE_LEVEL__\n#include \"a.h\""
    "0 1 \"main.c\" \"a.h\"" { files := [("a.h", "__INCLUDE_LEVEL__ __BASE_FILE__ __FILE__\n")] },
  custom "__DATE__ and __TIME__" "__DATE__ __TIME__" fun r =>
    if r.tokens.size == 2 && r.tokens.all (·.kind == .string) then none
    else some s!"got {texts r}",
  pp "_Pragma is removed from the tokens" "a _Pragma(\"foo bar\") b" "a b",
  custom "_Pragma becomes a #pragma line" "a _Pragma(\"foo \\\"x\\\"\") b" fun r =>
    if (r.text.splitOn "#pragma foo \"x\"").length == 2 then none else some r.text,
  -- The operand of _Pragma is macro-replaced.
  custom "_Pragma with a macro operand" "#define ARG \"foo bar\"\n_Pragma(ARG) z" fun r =>
    if r.ok && (r.text.splitOn "#pragma foo bar\n").length == 2 && texts r == ["z"] then none
    else some s!"{ids r}: {r.text}",
  -- _Pragma in an argument is carried out where the argument is used: once
  -- before each use here, as GCC does.
  custom "_Pragma in an argument" "#define M(x) x x\nM(_Pragma(\"message \\\"word\\\"\") int a;)" fun r =>
    let ls := (r.text.splitOn "\n").filter fun l => l.startsWith "#pragma" || (l.splitOn "int").length > 1
    if ls.map (·.trimAscii.toString) == ["#pragma message \"word\"", "int a;", "#pragma message \"word\"", "int a;"]
    then none else some r.text,
  -- As in GCC, a directive between a function-like macro name and `(` ends
  -- the search for `(`: the name is not replaced, and a pragma comes after it.
  custom "a directive after a function-like macro name" "#define F(x) [x]\nint F\n#pragma unknown\n;\nF\n#define Q\n(1)" fun r =>
    let ls := (r.text.splitOn "\n").filter fun l => !l.startsWith "# " && !l.trimAscii.isEmpty
    if ls.map (·.trimAscii.toString) == ["int F", "#pragma unknown", ";", "F", "(1)"] then none
    else some r.text,
  -- A poisoned identifier written after the pragma is an error, even when
  -- it names a macro; one that comes from a macro defined before is not
  -- (as GCC).
  diags "#pragma GCC poison" "#define OLD 1\n#define M undefd\n#pragma GCC poison OLD undefd\nM\nOLD\n#ifdef undefd\n#endif\n#if 0\nOLD\n#endif\n#pragma GCC poison OLD"
    ["cpp.poisoned", "cpp.poisoned", "cpp.poisoned"],
  custom "#pragma is passed through" "#pragma weak sym\nx" fun r =>
    if (r.text.splitOn "#pragma weak sym").length == 2 then none else some r.text
]

/-! ## Conditional inclusion -/

def conditionals : List TestCase := [
  pp "#if arithmetic" "#if -1 > 0u && (2 || 1/0) && 1 ? 1 : (1/0)
yes
#endif
#if -1 >> 1 == -1 && 'A' == 65 && '\\377' < 0 && (0x7fffffffffffffff >> 62) == 1
yes2
#endif
#if 18446744073709551615 == -1
yes3
#endif" "yes yes2 yes3",
  pp "#if defined" "#define X\n#if defined X && !defined(Y) && defined ( X )\nok\n#endif" "ok",
  -- GNU extensions in an ISO dialect (#626, #603): a GNU escape in a
  -- character constant and a binary constant before C23 are errors, as
  -- GCC 14's -pedantic-errors, also in an operand not evaluated, but not in
  -- an #elif that is not read, nor in a system header, nor in the GNU
  -- dialects and (binary constants) C23.
  fails "#if '\\x{41}' in c17" "#if '\\x{41}' == 'A'\nx\n#endif" ["lex.bad-escape"] { dialect := ⟨.c17, false⟩ },
  fails "#if '\\e' in c17, not evaluated" "#if 1 ? 1 : '\\e'\nx\n#endif" ["lex.bad-escape"] { dialect := ⟨.c17, false⟩ },
  fails "#if 0b1 in c17" "#if 0b1\nx\n#endif" ["lex.binary-constant"] { dialect := ⟨.c17, false⟩ },
  pp "#if GNU extensions in c17, in an #elif not read" "#if 1\nx\n#elif '\\e' || 0b1\n#endif" "x"
    { dialect := ⟨.c17, false⟩ },
  pp "#if GNU extensions in gnu17" "#if '\\x{41}' == 'A' && '\\e' == 27 && 0b1\nx\n#endif" "x",
  pp "#if 0b1 in c23" "#if 0b1\nx\n#endif" "x" { dialect := ⟨.c23, false⟩ },
  pp "#if GNU extensions in c17 in a system header, and an unknown escape there"
    "#include \"s.h\"\n" "x y"
    { dialect := ⟨.c17, false⟩, files := [("s.h", "#pragma GCC system_header\n#if '\\e' == 27 && 0b1\nx\n#endif\n#if '\\q' == 'q'\ny\n#endif\n")] },
  fails "#if '\\q' outside a system header" "#if '\\q' == 'q'\ny\n#endif" ["lex.bad-escape"],
  -- By where the directive is, not where the tokens were spelled, as GCC
  -- 14: a system header's macro in the program's #if is checked, the
  -- program's macro in a system header's #if is not.
  fails "a system header's macro in the program's #if, in c17" "#include \"s.h\"\n#if SE\n#endif"
    ["lex.bad-escape"] { dialect := ⟨.c17, false⟩, files := [("s.h", "#pragma GCC system_header\n#define SE '\\e'\n")] },
  pp "the program's macro in a system header's #if, in c17" "#define UE '\\e' + 0b1\n#include \"s.h\"\n" "x"
    { dialect := ⟨.c17, false⟩, files := [("s.h", "#pragma GCC system_header\n#if UE\nx\n#endif\n")] },
  pp "#if identifiers are 0" "#if UNDEFINED || 0\nno\n#else\nyes\n#endif" "yes",
  pp "#elif chain" "#define V 2\n#if V == 1\none\n#elif V == 2\ntwo\n#elif 1/0\nbad\n#else\nelse\n#endif" "two",
  pp "#ifdef and #ifndef" "#define X\n#ifdef X\na\n#endif\n#ifndef X\nb\n#endif\n#ifndef Y\nc\n#endif" "a c",
  pp "skipped groups are not lexed" "#if 0\n'unterminated\n#bogus\n#else\nok\n#endif" "ok",
  pp "C23 #elifdef and #elifndef" "#define X\n#if 0\n#elifdef X\na\n#endif\n#if 0\n#elifndef X\nb\n#else\nc\n#endif" "a c" c23,
  pp "C23 true in #if" "#if true && !false\nyes\n#endif" "yes" c23,
  pp "__has_include" "#if __has_include(\"a.h\") && !__has_include(<nonexistent-header.h>)\nyes\n#endif"
    "yes" { files := [("a.h", "")] },
  pp "__has_c_attribute and __has_builtin" "#if __has_c_attribute(nodiscard) == 202311 && __has_builtin(__builtin_expect) && !__has_builtin(__builtin_nonexistent)\nyes\n#endif" "yes" c23,
  diags "tokens after the header name of __has_include"
    "#if __has_include(\"a.h\" xyz)\n#endif\n#if __has_include_next(<a.h> 1)\n#endif"
    ["cpp.has-operator", "cpp.has-operator"] { files := [("a.h", "")], dirs := [("", false)] },
  diags "division by zero" "#if 1/0\n#endif" ["cpp.if-division-by-zero"],
  diags "overflow" "#if 0x7fffffffffffffff + 1\n#endif" ["cpp.if-overflow"],
  diags "syntax" "#if 1 +\n#endif" ["cpp.if-syntax"],
  diags "unterminated conditional" "#if 1\n" ["cpp.unterminated-conditional"],
  diags "#else after #else" "#if 1\n#else\n#else\n#endif" ["cpp.else-after-else", "cpp.else-after-else"],
  diags "#endif without #if" "#endif" ["cpp.endif-without-if"],
  diags "#error" "#error stop here" ["cpp.error"],
  -- GCC accepts #assert, so the agreement test (tests/cpp/agree.sh) keeps
  -- it out of the corpus.
  fails "#assert" "#assert machine(x86_64)\n#unassert machine" ["unsupported.cpp-assert", "unsupported.cpp-assert"],
  -- C23 6.4.4.5p2 (a constraint; GCC only warns): a UTF-16 or UTF-32
  -- character constant is one code unit. Before C23, a warning
  -- (tests/elab/warn/cpp-if-char-too-long.c).
  fails "u'ab', U'ab' and u'😀' in C23 #if" "#if u'ab'\n#endif\n#if U'ab'\n#endif\n#if u'😀'\n#endif"
    ["cpp.if-char", "cpp.if-char", "cpp.if-char"] c23,
  -- The warning about a constant is at the constant, with its expansion.
  custom "a #if constant's warning is at the constant" "#if 1 + u'ab'\n#endif" fun r =>
    match r.diagnostics.toList.map fun d => (d.id, d.severity, d.range.map (·.start.col)) with
    | [("cpp.if-char", Severity.warning, some 9)] => none
    | ds => some s!"expected a warning at column 9, got {repr ds}",
  -- A diagnostic about a character constant's value from a macro is at the
  -- macro name, with the expansion, as GCC 14 reports it and as outside
  -- `#if`; one written in the directive is at the constant; another
  -- diagnostic about a token from a macro is at its spelling (#628).
  custom "a #if character constant's diagnostics, from a macro and written there"
      "#define C 'ab\\x{}'\n#define D 'x' 'y'\n#if 1 + \\\n  C\n#endif\n#if 'a\\q'\n#endif\n#if D\n#endif" fun r =>
    let got := r.diagnostics.toList.map fun d =>
      (d.id, d.range.map (·.start.line), d.range.map (·.start.col), d.expansion.map (·.macro))
    if !r.ok && got == [("lex.bad-escape", some 4, some 3, ["C"]), ("lex.bad-escape", some 6, some 5, []),
        ("cpp.if-syntax", some 2, some 15, ["D"])] then none
    else s!"{r.ok} {got}",
  -- From a function-like macro, at the end of the outermost invocation:
  -- the last closing `)` that it reaches, as GCC 14 places it (#628).
  custom "a #if character constant's diagnostic at the end of an invocation"
      "#define ID(x) x\n#define F ID\n#if ID('a\\q')\n#endif\n#if F( 'a\\q' )\n#endif\n#if 1 + ID(ID('a\\q'))\n#endif"
      fun r =>
    let got := r.diagnostics.toList.map fun d =>
      (d.id, d.range.map (·.start.line), d.range.map (·.start.col))
    if got == [("lex.bad-escape", some 3, some 13), ("lex.bad-escape", some 5, some 14),
        ("lex.bad-escape", some 7, some 21)] then none
    else s!"{got}",
  custom "a #if constant's warning keeps the macro expansion" "#define C u'ab'\n#if C\n#endif" fun r =>
    match r.diagnostics.toList with
    | [d] => if d.id == "cpp.if-char" &&
          d.expansion.map (·.macro) == ["C"] then none
        else some s!"got {d.render} with expansion {d.expansion.map (·.macro)}"
    | ds => some s!"expected one warning, got {ds.map (·.id)}",
  diags "#warning" "#warning careful" ["cpp.warning"],
  diags "deep #if nesting" ("#if " ++ String.join (List.replicate 100000 "(") ++ "1" ++
    String.join (List.replicate 100000 ")") ++ "\n#endif") ["cpp.if-depth"]
]

/-! ## Phases 1 to 3 -/

def phases : List TestCase := [
  pp "trigraphs in ISO C11" "??=define X ??( ??)\nX ??< ??> ??! ??' ??-" "[ ] { } | ^ ~" c11,
  pp "no trigraphs in GNU dialects" "a ??( b" "a ? ? ( b",
  pp "no trigraphs in C23" "a ??( b" "a ? ? ( b" c23,
  pp "a trigraph splice" ("#define X 1 ?" ++ "?/\n+ 2\nX") "1 + 2" c11,
  pp "splices" "#def\\\nine A 1\nin\\\nt A\\\n;" "int 1;",
  pp "a splice with white space before the line ending" "#define A 1 \\  \n+ 2\nA" "1 + 2",
  -- A carriage return alone ends a line (GCC gives `int x = 1;`).
  pp "carriage-return line endings" "#define A 1\rint x = A;\r#define B \\\r2\rB" "int x = 1; 2",
  pp "comments" "a/**/b // c\nd /* multi\nline */ e" "a b d e",
  pp "a line comment continued by a splice" "a // c \\\nd\ne" "a e",
  -- C11 6.4.8, with the expected tokens written out (not lexed by the same
  -- lexer): a sign belongs to a pp-number only after e, E, p or P.
  custom "pp-numbers" "1.2e+3 0x1p-2 1..2 .5x 1_a 0x1e+2 1+2 .e 1.e-x" fun r =>
    let got := r.tokens.toList.map fun t => (t.text, t.kind)
    let want : List (String × TK) :=
      [("1.2e+3", .number), ("0x1p-2", .number), ("1..2", .number), (".5x", .number),
       ("1_a", .number), ("0x1e+2", .number), ("1", .number), ("+", .punct), ("2", .number),
       (".", .punct), ("e", .ident), ("1.e-x", .number)]
    if got == want then none else some s!"{repr got}",
  -- As in GCC 14 (#591): a universal character name continues a pp-number,
  -- and a sign after one whose last hex digit is `e` does too (GCC leaves
  -- `ID` unexpanded in `1\u00ee+ID`); not after `\u00e9`.
  custom "pp-numbers with universal character names" "1\\u00e9 1\\u00ee+2 1\\U000000EE-x 1\\u00e9+2" fun r =>
    let got := r.tokens.toList.map fun t => (t.text, t.kind)
    let want : List (String × TK) :=
      [("1\\u00e9", .number), ("1\\u00ee+2", .number), ("1\\U000000EE-x", .number),
       ("1\\u00e9", .number), ("+", .punct), ("2", .number)]
    if got == want then none else some s!"{repr got}",
  -- GCC 14's delimited universal character names (#600): in the GNU
  -- dialects, part of an identifier, which is the same as with `\u00e9`
  -- (the spelling is kept), and of a pp-number; an empty one is not.
  custom "delimited universal character names in identifiers (GNU)"
      "#define a\\u{e9} 1\n#ifdef aé\nyes\n#endif\n#if defined(\\u{E9}z)\nno\n#else\nyes2\n#endif\n#define s(x) #x\ns(a\\u{e9}) aé a\\u00e9 1\\u{ee}+2 b\\u{}" fun r =>
    let want := ["yes", "yes2", "\"a\\u{e9}\"", "1", "1", "1\\u{ee}", "+", "2", "b", "\\", "u", "{", "}"]
    if r.ok && texts r == want then none else s!"{r.ok} {ids r} {texts r}",
  -- In the ISO dialects, GCC 14 reads `\u{` there as `\` and an identifier.
  custom "no delimited universal character names in c17 identifiers"
      "#define u U\na\\u{e9} 1\\u{e9}" (s := { dialect := ⟨.c17, false⟩ }) fun r =>
    let want := ["a", "\\", "U", "{", "e9", "}", "1", "\\", "U", "{", "e9", "}"]
    if r.ok && texts r == want then none else s!"{r.ok} {ids r} {texts r}",
  -- A named one is refused in an identifier (it needs the names of
  -- Unicode), but not in a skipped group, nor in c17, where it is no part
  -- of one.
  fails "a named universal character in an identifier"
    "int a\\N{LATIN SMALL LETTER E WITH ACUTE};" ["unsupported.named-escape"],
  diags "a named universal character in a skipped group or in c17"
    "#if 0\na\\N{LATIN SMALL LETTER E WITH ACUTE}\n#endif\n" [],
  diags "a named universal character is no identifier's in c17"
    "a\\N{LATIN SMALL LETTER E WITH ACUTE}\n" [] { dialect := ⟨.c17, false⟩ },
  -- One that is not valid in an identifier is an error where it is lexed,
  -- as in GCC 14, before it names a macro (`\u{41}` is no `A`), and so is a
  -- named one where the identifier is read: a skipped group's directive
  -- (whose `#elif` may be evaluated), `_Pragma`'s operand (before `GCC
  -- poison` acts on it) and `-D` (#600).
  fails "a universal character name not valid in a macro name"
    "#define \\u{41} 7\n#define \\u0042 8\nint x = A + B;" ["lex.bad-ucn", "lex.bad-ucn"],
  -- So is one in a pp-number (6.4.3p2), with GCC 14's message and place,
  -- the pp-number's (#626); in c17 `\\u{` is no part of one.
  custom "a universal character name not valid in a pp-number"
      "#define X 1\\u{41}\n#define Y  0x1\\u0041\nint y = 1\\u00e9 + 1\\u0301;" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.message, d.range.map (·.start.line), d.range.map (·.start.col))
    if !r.ok && got == [("lex.bad-ucn", "\\u{41} is not a valid universal character", some 1, some 11),
        ("lex.bad-ucn", "\\u0041 is not a valid universal character", some 2, some 12)] then none
    else s!"{r.ok} {got}",
  -- Each one, as GCC 14 reports each, at the token.
  custom "every universal character name not valid in a pp-number or identifier"
      "#define X 1\\u0041\\u0042\nint a\\u0043\\u00e9\\u0044;" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.message, d.range.map (·.start.col))
    if !r.ok && got == [("\\u0041 is not a valid universal character", some 11),
        ("\\u0042 is not a valid universal character", some 11),
        ("\\u0043 is not a valid universal character in an identifier", some 5),
        ("\\u0044 is not a valid universal character in an identifier", some 5)] then none
    else s!"{r.ok} {got}",
  diags "no universal character name in a c17 pp-number, 1\\u{41}" "#define X 1\\u{41}\n" []
    { dialect := ⟨.c17, false⟩ },
  fails "a universal character name not valid in a pp-number, in -D and _Pragma"
    "_Pragma(\"foo 1\\\\u0041\") int x;" ["lex.bad-ucn", "lex.bad-ucn"]
    { userMacros := #[.define "X=1\\u0041"] },
  -- A combining mark first in an identifier (C11 Annex D.2), written as a
  -- universal character name or in UTF-8, as GCC 14 in every dialect:
  -- where it is lexed, as an invalid one (#626).
  custom "a combining mark first in an identifier"
      "#define \\u0301x 1\nint \\u{301}a;\n#define S(x) #x\nS(\u0301b) a\\u0301 a\u0301" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.message, d.range.map (·.start.line), d.range.map (·.start.col))
    if !r.ok && got == [
        ("lex.bad-ident-start", "universal character \\u0301 is not valid at the start of an identifier", some 1, some 9),
        ("lex.bad-ident-start", "universal character \\u{301} is not valid at the start of an identifier", some 2, some 5),
        ("lex.bad-ident-start", "extended character \u0301 is not valid at the start of an identifier", some 4, some 3)] then none
    else s!"{r.ok} {got}",
  fails "a combining mark first in an identifier, in c17 and in a skipped group's directive"
    "#if 0\n#ifdef \\u0301\n#endif\n#endif\nint \\u20D0;" ["lex.bad-ident-start", "lex.bad-ident-start"]
    { dialect := ⟨.c17, false⟩ },
  -- A character outside C11 Annex D.1 in an identifier (6.4.2.1p3), as
  -- GCC 14 in every dialect (#628): an error as a universal character
  -- name, also in an unused macro, a pp-number and a skipped group (whose
  -- lines are lexed for it: phase 3 precedes conditional inclusion); in
  -- UTF-8, no identifier character, but a token of its own. GCC 14 also
  -- takes U+FD3E and U+FD3F, and `$`.
  custom "a universal character name outside Annex D.1 in an identifier"
      "#define M\\u00a0 9\nint a\\u00d7, \\uFE45b, c\\U0010FFFD, d\\u{a0};\n#define N 1\\u00d7\n#if 0\nx\\u3000\n#endif" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.message, d.range.map (·.start.line), d.range.map (·.start.col))
    if !r.ok && got == [
        ("lex.bad-ucn", "universal character \\u00a0 is not valid in an identifier", some 1, some 9),
        ("lex.bad-ucn", "universal character \\u00d7 is not valid in an identifier", some 2, some 5),
        ("lex.bad-ucn", "universal character \\uFE45 is not valid in an identifier", some 2, some 14),
        ("lex.bad-ucn", "universal character \\U0010FFFD is not valid in an identifier", some 2, some 23),
        ("lex.bad-ucn", "universal character \\u{a0} is not valid in an identifier", some 2, some 36),
        ("lex.bad-ucn", "universal character \\u00d7 is not valid in an identifier", some 3, some 11),
        ("lex.bad-ucn", "universal character \\u3000 is not valid in an identifier", some 5, some 1)] then none
    else s!"{r.ok} {got}",
  pp "the ends of Annex D.1's ranges, U+FD3E and $ in identifiers"
    "a\\u00a8 a\\u00ff \\u2054 \\uFD3E \\uFE47 \\U000EFFFD a\\u0024 a¨ 󯿽"
    "a\\u00a8 a\\u00ff \\u2054 \\uFD3E \\uFE47 \\U000EFFFD a\\u0024 a¨ 󯿽",
  custom "a UTF-8 character outside Annex D.1 is a token of its own"
      "#define S(x) #x\na\u00a0b 1\u00d7 \u00d7c S(a\u00a0b)\n#if 0\nx\u00a0y\n#endif" fun r =>
    let want := ["a", "\u00a0", "b", "1", "\u00d7", "\u00d7", "c", "\"a\u00a0b\""]
    if r.ok && texts r == want && r.diagnostics.isEmpty then none else s!"{r.ok} {ids r} {texts r}",
  -- A character from U+10FF80 is not one either, unlike one standing for a
  -- byte that is not UTF-8 in a paste (`Str.encodeNonUtf8`); written as
  -- itself (`runQueries`, not `run`, which decodes such characters).
  { name := "a source character from U+10FF80 is a token of its own", run := do
      let (r, _) ← runQueries "#define A 1\n#define S(x) #x\n#define X(x) S(x)\nX(A􏿽)" []
      return if r.ok && texts r == ["\"1􏿽\""] then none else some s!"{r.ok} {ids r} {texts r}" },
  -- In a skipped group, GCC 14 does not read literals (nor a named
  -- universal character name, valid where the name is); a combining mark
  -- first is an error there too.
  custom "universal character names on the lines of skipped groups"
      "#if 0\n\"\\u0041\" '\\u0041' \\u0041 1\\u0041 a\\N{LATIN SMALL LETTER A}\n#if 1\nM\\\n\\u0041\n#endif\n\u0301x\n#elif 1\nint x;\n#endif" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.range.map (·.start.line), d.range.map (·.start.col))
    if !r.ok && got == [("lex.bad-ucn", some 2, some 19), ("lex.bad-ucn", some 2, some 26),
        ("lex.bad-ucn", some 4, some 1), ("lex.bad-ident-start", some 7, some 1)] then none
    else s!"{r.ok} {got}",
  -- In C23 a digit separator does not start a character constant there
  -- (`1'000\u0041` is one pp-number, which GCC 14 rejects), nor hides a
  -- comment; before C23 it does, and nothing is rejected.
  custom "a C23 pp-number with a digit separator in a skipped group"
      "#if 0\nL'/*' 1'000\\u0041 u8'\\u0041' x'y'\n#endif\nint x;" (s := c23) fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.range.map (·.start.line), d.range.map (·.start.col))
    if !r.ok && got == [("lex.bad-ucn", some 2, some 7)] then none else s!"{r.ok} {got}",
  diags "a pp-number with an apostrophe in a skipped group before C23"
    "#if 0\n1'000\\u0041\n#endif\nint x;" [] { dialect := ⟨.c17, false⟩ },
  -- The last line of a file, with no line ending, in a skipped group.
  custom "a universal character name on a skipped group's last line"
      "#if 0\n\\u0041" fun r =>
    let got := r.diagnostics.toList.map fun d => (d.id, d.range.map (·.start.line))
    if got == [("lex.bad-ucn", some 2), ("cpp.unterminated-conditional", some 1)] then none
    else s!"{got}",
  fails "a named universal character in an #elif after #if 0"
    "#define aé 1\n#if 0\n#elif !defined(a\\N{LATIN SMALL LETTER E WITH ACUTE})\nno\n#endif"
    ["unsupported.named-escape"],
  fails "a named universal character in _Pragma's operand"
    "_Pragma(\"GCC poison a\\\\N{LATIN SMALL LETTER E WITH ACUTE}\") int aé;" ["unsupported.named-escape"],
  fails "a named universal character in -D" "int x;" ["unsupported.named-escape"]
    { userMacros := #[.define "a\\N{LATIN SMALL LETTER E WITH ACUTE}=1"] },
  -- C11 6.4.3: `\u00E9`, `\U000000E9` and `é` are the same identifier; the
  -- spelling is kept for `#` and the output, as GCC does.
  pp "universal character names in macro names"
    "#define \\u00E9 1\n#ifdef é\nyes\n#endif\n#if defined(\\U000000e9)\nyes2\n#endif\n#define s(x) #x\ns(\\u00E9) \\u00E9 é \\U000000E9\n#define f(\\u00E9) [é]\nf(2)\n#undef é\n\\u00E9"
    "yes yes2 \"\\u00E9\" 1 1 1 [2] \\u00E9",
  pp "digraphs" "x %: %:%: <: :> <% %>\n%:define D 1\nD" "x %: %:%: <: :> <% %> 1",
  pp "C23 digit separators in #if" "#if 1'000 == 1000\nyes\n#endif" "yes" c23,
  diags "misplaced digit separators in #if" "#if 0x'1\n#endif\n#if 0b'1\n#endif\n#if 1'0'u\n#endif"
    ["cpp.if-number", "cpp.if-number", "cpp.if-number"] c23,
  pp "header names only after #include" "#define x <a.h>\nx" "< a . h >",
  diags "unterminated comment" "a /* b" ["cpp.unterminated-comment"],
  -- Comments are recognised before conditional inclusion, so an
  -- unterminated one is an error in a skipped group too (with its place).
  custom "unterminated comment in a skipped group" "#if 0\nx /* y\n#endif\n" fun r =>
    match r.diagnostics.toList.map fun d => (d.id, d.range.map (·.start.line), d.range.map (·.start.col)) with
    | [("cpp.unterminated-comment", some 2, some 3), ("cpp.unterminated-conditional", _, _)] => none
    | l => some s!"{l}",
  diags "unterminated literal" "a 'b\n" ["cpp.unterminated-literal"]
]

/-! ## Source file inclusion -/

/-- The search directories named as GCC names them (`gccDirName`): in an
absolute system directory, `.`, empty components and `d/..` for a
directory `d` that is not a symbolic link are dropped (a cross compiler's
search list has `.../15/../../../../aarch64-linux-gnu/include`), and the
headers found get those names. -/
def searchDirNames : TestCase := { name := "search directories named as GCC names them", run := do
  IO.FS.withTempDir fun dir => do
    let d := dir.toString
    IO.FS.createDirAll (dir / "a" / "b")
    IO.FS.createDirAll (dir / "x")
    IO.FS.createDirAll (dir / "real" / "q")
    IO.FS.createDirAll (dir / "real" / "x")
    IO.FS.writeFile (dir / "x" / "h.h") "in_x\n"
    IO.FS.writeFile (dir / "real" / "x" / "h.h") "in_real_x\n"
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", "real/q", "l"], cwd := dir }
    if ln.exitCode != 0 then return some "cannot make a symbolic link"
    let cases : List (SearchDir × String) := [
      ({ path := s!"{d}/a/b/../../x", sys := true }, s!"{d}/x"),
      ({ path := s!"{d}/./x//", sys := true }, s!"{d}/x"),
      ({ path := s!"{d}/l/../x", sys := true }, s!"{d}/l/../x"),
      ({ path := s!"{d}/a/b/../../x/", sys := false }, s!"{d}/a/b/../../x"),
      ({ path := "a/b/../../x", sys := true }, "a/b/../../x")]
    for (sd, want) in cases do
      let got ← gccDirName sd
      if got != want then return some s!"{sd.path}: {got}, expected {want}"
    let dirs ← dedupeSearchList #[] #[{ path := s!"{d}/a/b/../../x", sys := true }]
    if dirs.map (·.path) != #[s!"{d}/x"] then return some s!"search list {repr dirs}"
    return none }

def inclusion : List TestCase := [
  searchDirNames,
  pp "quoted and angled" "#include \"q.h\"\n#include <s.h>" "q s"
    { files := [("q.h", "q\n"), ("inc/s.h", "s\n")], dirs := [("inc", false)] },
  pp "a quoted include from the includer's directory" "#include \"sub/a.h\""
    "b" { files := [("sub/a.h", "#include \"b.h\"\n"), ("sub/b.h", "b\n")] },
  pp "#include_next" "#include <x.h>" "second first"
    { files := [("one/x.h", "#include_next <x.h>\nfirst\n"), ("two/x.h", "second\n")],
      dirs := [("one", false), ("two", false)] },
  pp "macro-expanded #include" "#define H <x.h>\n#include H" "x"
    { files := [("inc/x.h", "x\n")], dirs := [("inc", false)] },
  pp "macro-expanded #include keeps white space after <" "#define H < x.h>\n#include H" "spaced"
    { files := [("inc/x.h", "x\n"), ("inc/ x.h", "spaced\n")], dirs := [("inc", false)] },
  pp "#pragma once" "#include \"o.h\"\n#include \"o.h\"" "o" { files := [("o.h", "#pragma once\no\n")] },
  pp "include guards" "#include \"g.h\"\n#include \"g.h\"" "g"
    { files := [("g.h", "#ifndef G\n#define G\ng\n#endif\n")] },
  -- A quoted #include in a -include file looks in that file's directory
  -- (only the -include file itself is looked for in the working directory).
  pp "quoted include in a -include file" "main" "fromdir main"
    { files := [("dir/pre.h", "#include \"inner.h\"\n"), ("dir/inner.h", "fromdir\n"),
                ("inner.h", "fromcwd\n")], preIncludes := #["dir/pre.h"] },
  -- -include files are read one after the other, each at include level 1,
  -- and #pragma once in one applies to the next.
  pp "-include files are siblings" "main" "1 a 1 b o main"
    { files := [("a.h", "__INCLUDE_LEVEL__ a\n"), ("b.h", "__INCLUDE_LEVEL__ b\n"),
                ("o.h", "#pragma once\no\n")],
      preIncludes := #["a.h", "b.h", "o.h", "o.h"] },
  -- A file found in its includer's directory continues with the whole
  -- search list: one/sub/b.h's #include_next "b.h" finds one/b.h (GCC).
  pp "quoted #include_next skips the includer's directory" "#include <sub/a.h>" "top sub"
    { files := [("one/sub/a.h", "#include \"b.h\"\n"),
                ("one/sub/b.h", "#include_next \"b.h\"\nsub\n"), ("one/b.h", "top\n")],
      dirs := [("one", false)] },
  -- #594: in the main file `__has_include_next` is `__has_include`, as
  -- `#include_next` is `#include` there: it looks in the main file's
  -- directory (GCC, without a warning). An angled name is not looked for
  -- there.
  pp "__has_include_next in the main file looks in its directory"
    "#if __has_include_next(\"here.h\")\nfound\n#endif\n#if __has_include_next(<here.h>)\nangled\n#endif"
    "found" { files := [("here.h", "")] },
  -- Elsewhere it still skips the includer's directory, as `#include_next`.
  pp "__has_include_next in a header skips the includer's directory" "#include \"sub/a.h\""
    "missing" { files := [("sub/a.h", "#if __has_include_next(\"b.h\")\nfound\n#else\nmissing\n#endif\n"),
                          ("sub/b.h", "")] },
  { name := "__has_include_next in the main file reports the search of its directory", run := do
      let (r, qs) ← runQueries "#if __has_include_next(\"here.h\")\nfound\n#endif" [("here.h", some "")]
      if !r.ok || texts r != ["found"] || !r.diagnostics.isEmpty then
        return some s!"ok {r.ok}, {texts r}, {ids r}"
      if qs != #[.find "__has_include_next" "here.h" true (some "") 0 (some "here.h")] then
        return some s!"{repr qs}"
      return none },
  -- #595: a file that exists but cannot be read is found by `__has_include`
  -- before and after a `__has_embed` failed to read it, and the queries
  -- reported say so.
  { name := "a failed read does not change whether __has_include finds a file", run := do
      let src := "#if __has_include(\"u.h\")\nbefore\n#endif\n#if __has_embed(\"u.h\")\nembed\n#endif\n\
        #if __has_include(\"u.h\")\nafter\n#endif"
      let (r, qs) ← runQueries src [("u.h", none)] (dialect := ⟨.c23, false⟩)
      if !r.ok || texts r != ["before", "after"] then return some s!"ok {r.ok}, {texts r}, {ids r}"
      let find (op : String) : FileQuery := .find op "u.h" true (some "") 0 (some "u.h")
      if qs != #[find "__has_include", find "__has_embed", .embed "__has_embed" "u.h" none true (some 0),
          find "__has_include"] then
        return some s!"{repr qs}"
      return none },
  -- The same on the disk, where permissions allow it (not as root).
  { name := "a failed read on the disk does not change whether __has_include finds a file", run := do
      let src := "#if __has_include(\"u.h\")\nbefore\n#endif\n#if __has_embed(\"u.h\")\nembed\n#endif\n\
        #if __has_include(\"u.h\")\nafter\n#endif"
      let r? ← IO.FS.withTempDir fun dir => do
        let u := dir / "u.h"
        IO.FS.writeFile u "int y;\n"
        let _ ← IO.Process.output { cmd := "chmod", args := #["000", u.toString] }
        if (← (try some <$> IO.FS.readFile u catch _ => pure none)).isSome then return none
        let cfg : Config := { dialect := ⟨.c23, false⟩, target := Target.x86_64_linux, collect := true }
        let main := (dir / "main.c").toString
        let (r, _) ← runCore (ioHost (fun _ => none) none) cfg [] #[] #[] main (some src.toUTF8)
        return some r
      let some r := r? | return none
      return if r.ok && texts r == ["before", "after"] then none else some s!"ok {r.ok}, {texts r}, {ids r}" },
  diags "not found" "#include <nonexistent-header.h>\nafter" ["cpp.include-not-found"],
  diags "include depth" "#include \"main.c\"" ["cpp.include-depth"] { limits := { maxIncludeDepth := 20 } },
  custom "system headers are marked" "#include <s.h>\nu" (fun r =>
    match r.tokens.toList.map (·.sysHeader) with
    | [true, false] => none
    | l => some s!"got {l}")
    { files := [("sys/s.h", "s\n")], dirs := [("sys", true)] },
  pp "#embed" "#embed \"e.bin\"" "65, 66, 10" c23 |> fun t =>
    { t with run := do
        let r ← run "#embed \"e.bin\"\n" { c23 with files := [("e.bin", "AB\n")] }
        let got := texts r
        return if got == split "65,66,10" then none else some s!"got {got}" },
  diags "repeated #embed parameters" "#embed \"e.bin\" limit(1) limit(2)\n#embed \"e.bin\" prefix(a) __prefix__(b)"
    ["cpp.embed", "cpp.embed"] { c23 with files := [("e.bin", "AB")] },
  pp "#embed parameters" "#embed \"e.bin\" limit(1) prefix(p,) suffix(,s)
#embed \"empty.bin\" if_empty(none) prefix(p)
#if __has_embed(\"e.bin\") == __STDC_EMBED_FOUND__ && __has_embed(\"empty.bin\") == 2 && !__has_embed(\"nonexistent.bin\")
yes
#endif" "p, 65, s none yes" { c23 with files := [("e.bin", "AB"), ("empty.bin", "")] }
]

/-! ## Resource limits -/

def limits : List TestCase := [
  diags "expansion limit" "#define A0 x x\n#define A1 A0 A0\n#define A2 A1 A1\n#define A3 A2 A2\n#define A4 A3 A3\nA4"
    ["cpp.expansion-limit"] { limits := { maxExpansionTokens := 20 } },
  diags "output limit" (String.join (List.replicate 1000 "abcdef\n")) ["cpp.output-limit"]
    { limits := { maxOutputBytes := 100 } },
  -- The limit applies to every write: the last token, and pragma lines.
  -- Replacement work beyond 8 tokens per byte of the output limit stops
  -- with the output limit's diagnostic before anything is written.
  diags "output limit on replacement work" "#define A0 0+0\n#define A1 A0+A0\n#define A2 A1+A1\n#define A3 A2+A2\n#define A4 A3+A3\n#define A5 A4+A4\n#define A6 A5+A5\n#if A6\n#endif\n"
    ["cpp.output-limit"] { limits := { maxOutputBytes := 20 } },
  diags "output limit on the last token" (String.mk (List.replicate 300 'a')) ["cpp.output-limit"]
    { limits := { maxOutputBytes := 100 } },
  diags "output limit on pragma lines" (String.join (List.replicate 50 "#pragma foo\n"))
    ["cpp.output-limit"] { limits := { maxOutputBytes := 100 } },
  diags "nested pre-expansion" ("#define f(x) x\n" ++ String.join (List.replicate 5000 "f(") ++ "1" ++
    String.join (List.replicate 5000 ")")) ["cpp.expansion-depth"],
  pp "deep nesting within the limit" ("#define f(x) x\n" ++ String.join (List.replicate 500 "f(") ++ "1" ++
    String.join (List.replicate 500 ")")) "1",
  pp "a long chain of macros" (String.join ((List.range 10000).map fun i => s!"#define M{i} M{i+1}\n") ++ "M0")
    "M10000"
]

/-! ## Locations and the token interface -/

def locations : List TestCase := [
  custom "diagnostic positions" "\n  #error here" fun r =>
    match r.diagnostics.toList with
    | [d] => match d.range with
      | some rg => if rg.start.line == 2 && rg.start.col == 4 then none
        else some s!"at {rg.start.line}:{rg.start.col}"
      | none => some "no position"
    | ds => some s!"{ds.length} diagnostics",
  custom "a note for each macro" "#define cat(a, b) a ## b\n#define outer cat(+, -)\nouter" fun r =>
    match r.diagnostics.toList with
    | [d] => if d.id == "cpp.invalid-paste" && d.notes.length ≥ 1 then none
      else some s!"{d.id} with {d.notes.length} notes"
    | ds => some s!"{ds.length} diagnostics",
  custom "spelling locations and chains" "#define A B\n#define B x\n  A" fun r =>
    match r.tokens.toList with
    | [t] =>
      let names := t.chain.toList.map (·.1)
      if t.text == "x" && t.spelling.line == 2 && t.spelling.col == 11 && t.line == 3 &&
          names == ["B", "A"] then none
      else some s!"{t.text} spelled at {t.spelling.line}:{t.spelling.col}, written at {t.line}, chain {names}"
    | ts => some s!"{ts.length} tokens",
  -- The chain includes the expansions an argument went through before it
  -- was substituted.
  custom "chains through arguments" "#define A B\n#define ID(x) x\nID(A)" fun r =>
    match r.tokens.toList with
    | [t] =>
      let c := t.chain.toList.map fun (n, p, a) => (n, p.line, p.col, a)
      if t.text == "B" && c == [("A", 3, 4, false), ("ID", 3, 1, true)] then none
      else some s!"{t.text} with chain {c}"
    | ts => some s!"{ts.length} tokens",
  custom "argument tokens keep their spelling" "#define f(x) [x]\nf(\n  y)" fun r =>
    match r.tokens.toList.find? (·.text == "y") with
    | some t => if t.spelling.line == 3 && t.spelling.col == 3 && t.line == 2 then none
      else some s!"spelled at {t.spelling.line}:{t.spelling.col}, written at {t.line}"
    | none => some "no y",
  custom "the output text lexes to the tokens" "#define f(x) x\nint a = f(1\n);\n#line 50\nb" fun r =>
    let ts := (Syntax.lex Dialect.default "main.c" r.text).1
    let lines := ts.toList.filterMap fun t => if t.kind == .eof then none else some t.pos.line
    let want := r.tokens.toList.map (·.line)
    if lines == want then none else some s!"text lines {lines}, tokens {want}",
  -- A #line in an invocation's arguments that moves the line back: the
  -- tokens after the invocation are on their own presumed lines, after a
  -- line marker, as GCC 14 writes them (#642).
  custom "a #line back in an invocation's arguments" "#define ID(x) x\n#line 100\nint a = ID(1\n#line 10\n);\nint b;\nint c;" fun r =>
    let ts := (Syntax.lex Dialect.default "main.c" r.text).1
    let lines := ts.toList.filterMap fun t => if t.kind == .eof then none else some t.pos.line
    let want := r.tokens.toList.map (·.line)
    if lines == want && want == [100, 100, 100, 100, 10, 11, 11, 11, 12, 12, 12] &&
        r.text.endsWith "        1\n# 10 \"main.c\"\n ;\nint b;\nint c;\n" then none
    else some s!"text lines {lines}, tokens {want}, text {r.text}",
  located "a #line back in a chained invocation's arguments"
    "#define ID(x) x\n#define F(x) ID\n#line 100\nint a = F(0)(x\n#line 10\n)\n;\nint b;\n"
    [("a", "main.c", 100, false), ("x", "main.c", 100, false), ("b", "main.c", 12, false)]
]

/-! ## Where GCC and Clang differ, or the standard leaves a choice

docs/PREPROCESSING.md lists these. -/

/-- The output text, lexed by the frontend's lexer, has these tokens. -/
def textToks (name src expected : String) (s : Setup := {}) : TestCase :=
  custom name src (fun r =>
    let ts := (Syntax.lex s.dialect "main.c" r.text).1.toList.filter (·.kind != .eof)
    let want := (Syntax.lex s.dialect "main.c" expected).1.toList.filter (·.kind != .eof)
    if ts.map (·.kind) == want.map (·.kind) then none else s!"text {r.text}") s

def differences : List TestCase := [
  textToks "tokens are not run together in the text" "#define E
#define P +
-E- +P x/**/E/**/y P+ .E.E. 1 E.2"
    "- - + + x y + + . . . 1 .2",
  custom "a `#` from a macro at the start of a line is not a directive" "#define H #\nH define X 1\nX"
    (fun r => if texts r == ["#", "define", "X", "1", "X"] && (r.text.splitOn "\n").contains " # define X 1"
      then none else some r.text),
  -- C23 6.10.9: an encoding prefix is deleted (GCC keeps the `8` of `u8`).
  custom "_Pragma with an encoding prefix" "_Pragma(u8\"foo\") _Pragma(L\"bar\")" (fun r =>
    if (r.text.splitOn "#pragma foo\n").length == 2 && (r.text.splitOn "#pragma bar\n").length == 2
    then none else some r.text),
  pp "__VA_OPT__ in GNU dialects" "#define F(a, ...) f(a __VA_OPT__(,) __VA_ARGS__)\nF(1) F(1, 2)" "f(1) f(1, 2)",
  pp "#elifdef in GNU dialects" "#if 0\n#elifdef __FILE__\nyes\n#endif" "yes",
  diags "#include_next in the main file" "#include_next <x.h>" ["cpp.include-next-main"]
    { files := [("inc/x.h", "")], dirs := [("inc", false)] },
  pp "stringifying a final backslash" "#define s(x) #x\ns(\\)" "\"\\\"" |> fun t =>
    { t with name := "stringify warns about a final backslash", run := do
        let r ← run "#define s(x) #x\ns(\\)"
        return if ids r == ["cpp.invalid-stringify"] then none else some s!"{ids r}" },
  -- The operand of `__has_builtin` is not macro-replaced, as with the
  -- external preprocessor's features header (which pastes it); nor are
  -- `__has_feature` and `__has_extension`. `__has_feature` is 0, and
  -- `__has_extension` is 1 for `c_atomic` only (milestone 9).
  pp "__has_builtin operand is not replaced" "#define B __builtin_expect\n#if !__has_builtin(B) && __has_builtin(__builtin_expect)\nyes\n#endif" "yes",
  -- Clang's `__building_module`, which Clang's own headers test in `#if`
  -- (#213), is the function-like macro `__building_module(X) 0`, as the
  -- external preprocessor's features header defines it: 0 (also as Clang's
  -- headers use it), not expanded without arguments, and an error with two.
  pp "__building_module is 0" "#define _Builtin_stddef 1\n#if __building_module(_Builtin_stddef) == 0 && defined __building_module\nyes\n#endif\n#if !defined(NULL) || !__building_module(_Builtin_stddef)\nyes\n#endif\n__building_module(m)" "yes yes 0",
  pp "__building_module is a function-like macro" "#define S(x) #x\n#define T(x) S(x)\nT(__building_module) T(__building_module(m))" "\"__building_module\" \"0\"",
  diags "__building_module takes one argument" "__building_module(a, b)" ["cpp.macro-arguments"],
  pp "-U and -D do not change __building_module" "__building_module(x)" "0"
    { userMacros := #[.undef "__building_module", .define "__building_module=1"] },
  pp "__has_feature is 0, __has_extension is 1 for c_atomic only" "#if defined(__has_feature) && defined(__has_extension) && !__has_feature(c_alignas) && !__has_feature(c_atomic) && __has_extension(c_atomic) && !__has_extension(c_alignas)\nyes\n#endif" "yes",
  -- Under `--reject=atomics` (`Config.noAtomics`), 0 for `c_atomic` too (#330).
  { name := "__has_extension(c_atomic) is 0 when atomics are rejected", run := pure <|
      if hasExtension "c_atomic" (noAtomics := true) == 0 && hasExtension "c_atomic" == 1 &&
         hasExtension "c_alignas" (noAtomics := true) == 0 then none
      else some "wrong answers" },
  custom "__TIMESTAMP__" "__TIMESTAMP__" fun r =>
    match texts r with
    | [t] => if t.length == 26 && !(t.startsWith "\"???") then none else some t
    | l => some s!"{l}",
  pp "predefined macros as for the external preprocessor"
    "#if __STDC__ == 1 && __STDC_VERSION__ == 201710L && defined __x86_64__ && __CHAR_BIT__ == 8\nyes\n#endif"
    "yes" { predefined := true }
]

/-- The byte 0xE9 and 0xFF, as `run` writes the files (`Str.decodeNonUtf8`). -/
def e9 : String := (Char.ofNat 0x10FFE9).toString
def ff : String := (Char.ofNat 0x10FFFF).toString

/-- Bytes that are not UTF-8 (lean-c-frontend#264; `e9` is the
byte 0xE9, as `run` writes the files): an error where a token with them
reaches the output or is evaluated, and nowhere else. -/
def nonUtf8 : List TestCase := [
  fails "a token that is not UTF-8 in the output" s!"char *s = \"{e9}\";"
    ["unsupported.non-utf8"],
  pp "a discarded macro argument" s!"#define KEEP(x) 42\nKEEP(\"{e9}\")" "42",
  pp "an unused macro" s!"#define S \"{e9}\"\nx" "x",
  pp "an #elif after a taken group is not evaluated"
    s!"#define PICK(x) 1\n#if 1\na\n#elif PICK(\"{e9}\")\n#endif" "a",
  fails "an evaluated #elif after a group that is not taken"
    s!"#define PICK(x) x\n#if 0\n#elif PICK(1) || '{e9}'\na\n#endif" ["unsupported.non-utf8"],
  fails "an evaluated #if" s!"#if '{e9}' == 0xE9\na\n#endif" ["unsupported.non-utf8"],
  pp "macro names keep their bytes" s!"#define A{e9} 1\nA{e9}" "1",
  fails "macro names that differ in bytes that are not UTF-8 are different"
    s!"#define A{e9} 1\nA{ff}" ["unsupported.non-utf8"],
  fails "a header name that is not UTF-8" s!"#if __has_include(\"{e9}.h\")\n#endif"
    ["unsupported.non-utf8"],
  fails "stringised" s!"#define S(x) #x\nS({e9})" ["unsupported.non-utf8"],
  fails "pasted" s!"#define P(a, b) a ## b\nP(x, y{e9})" ["unsupported.non-utf8"],
  fails "a pragma" s!"#pragma foo {e9}" ["unsupported.non-utf8"],
  fails "a #line file name" s!"#line 3 \"{e9}.c\"\nx" ["unsupported.non-utf8"],
  fails "once per output line" s!"\"{e9}\" \"{ff}\"\n\"{e9}\" /*\n*/ \"{e9}\""
    ["unsupported.non-utf8", "unsupported.non-utf8", "unsupported.non-utf8"],
  custom "at most nonUtf8Limit errors"
    (String.join (List.replicate 150 s!"\"{e9}\"\n")) fun r =>
      let es := r.diagnostics.filter (·.id == "unsupported.non-utf8")
      if es.size != Str.nonUtf8Limit then some s!"{es.size} errors"
      else if !(es.back?.any (·.notes.any (·.message == Str.nonUtf8LimitNote))) then some "no note"
      else none
]

/-- The first diagnostic's start, as `file:line:col`. -/
def firstAt (r : Result) : String :=
  match r.diagnostics[0]?.bind (·.range) with
  | some rg => s!"{rg.start.file}:{rg.start.line}:{rg.start.col}"
  | none => "none"

/-- The messages of the diagnostics. -/
def messages (r : Result) : List String := r.diagnostics.toList.map (·.message)

/-- The escapes of `#line` file names, as GCC 14 reads them
(lean-c-frontend#345, and its review). -/
def lineEscapes : List TestCase := [
  pp "delimited escapes" "#line 1 \"a\\x{41}\\o{102}\\u{e9}\\x{0043}.c\"\n__FILE__" "\"aABéC.c\"",
  pp "\\(, \\{, \\[ and \\% are their characters, silently"
    "#line 1 \"a\\(\\{\\[\\%.c\"\n__FILE__" "\"a({[%.c\"",
  -- In the ISO dialects each GNU escape is an error, as GCC 14's
  -- -pedantic-errors, but in a system header (#626).
  custom "GNU escapes in an ISO dialect"
    "#line 1 \"a\\e\\(\\x{41}\\u{e9}\\o{102}b.c\"" (s := { dialect := ⟨.c17, false⟩ }) fun r =>
      if !r.ok && messages r == ["the escape sequence '\\e' requires a GNU dialect",
          "the escape sequence '\\(' requires a GNU dialect", "the escape sequence '\\x{41}' requires a GNU dialect",
          "the escape sequence '\\u{e9}' requires a GNU dialect", "the escape sequence '\\o{102}' requires a GNU dialect"]
      then none else some s!"{messages r}",
  diags "GNU escapes in an ISO dialect in a system header" "#include \"s.h\"\n"
    [] { dialect := ⟨.c17, false⟩, files := [("s.h", "#pragma GCC system_header\n#line 1 \"a\\e\\x{41}.c\"\n")] },
  custom "an unknown escape of a byte that is not printable is spelled in octal"
    "#line 1 \"a\\é\\ b.c\"" fun r =>
      if messages r == ["unknown escape sequence: '\\303'", "unknown escape sequence: '\\040'"]
      then none else some s!"{messages r}",
  custom "an empty or unterminated delimited escape is an error"
    "#line 1 \"a\\x{}\\o{9}\\x{41.c\"" fun r =>
      if !r.ok && ids r == ["cpp.line", "cpp.line", "cpp.line"] then none else some s!"{messages r}",
  custom "\\o without { is an error, and a NUL" "#line 1 \"a\\ob.c\"\n#warning w" fun r =>
    if !r.ok && ids r == ["cpp.line", "cpp.warning"] &&
        (r.diagnostics[1]?.bind (·.range)).map (·.start.file) == some "a" then none
    else some s!"{messages r}",
  -- GCC rejects a bad universal character name but gives the byte 0x01, so
  -- later diagnostics are in that file.
  custom "a universal character name that is not valid gives the byte 0x01"
    "#line 1 \"a\\u0041\\u12.c\"\n#warning w" fun r =>
      if !r.ok && ids r == ["cpp.line", "cpp.line", "cpp.warning"] &&
          (r.diagnostics[2]?.bind (·.range)).map (·.start.file) == some "a\x01\x01.c" then none
      else some s!"{ids r} {messages r}",
  -- Above U+10FFFF, a warning (GCC's extended UTF-8, which is not UTF-8,
  -- so here dropped at the NUL).
  custom "a universal character name above U+10FFFF is a warning"
    "#line 1 \"f\\0\\U00110000.c\"\n__FILE__" fun r =>
      if r.ok && ids r == ["cpp.line"] && texts r == ["\"f\""] then none
      else some s!"{ids r} {messages r} {texts r}",
  diags "above U+10FFFF, the name is not UTF-8" "#line 1 \"f\\U00110000.c\""
    ["cpp.line", "unsupported.non-utf8"],
  fails "a named universal character is not supported" "#line 1 \"a\\N{DIGIT ONE}.c\""
    ["unsupported.named-escape"],
  -- At the macro's use, in the directive's file (GCC's location), so that a
  -- warning about a macro of a system header used in the program is given.
  custom "at the use of a macro" "#define F \"a\\x.c\"\n#line 5 F" fun r =>
    if firstAt r == "main.c:2:9" && (r.diagnostics[0]?.map (·.notes.isEmpty)) == some true
    then none else some s!"{firstAt r}",
  custom "a macro of a system header" "#include \"s.h\"\n#line 5 G" (fun r =>
    if ids r == ["cpp.line"] && firstAt r == "main.c:2:9" then none else some s!"{ids r} {firstAt r}")
    { files := [("s.h", "#pragma GCC system_header\n#define G \"a\\qb.c\"\n")] },
  -- The decoded name's first byte that is not UTF-8, which is the one in the
  -- output (the raw 0xFF is after the NUL).
  custom "the first such byte of the decoded name" s!"#line 1 \"a\\xE9\\0{ff}.c\"" fun r =>
    if messages r == [Str.nonUtf8Message 0xE9] then none else some s!"{messages r}",
  -- Names that are not UTF-8 are known by their bytes: the second file is a
  -- different one, whose `__FILE__` is UTF-8.
  custom "names are known by their bytes"
    "#line 1 \"a\\xE9.c\"\n#line 2 \"a\\uFFFD.c\"\n__FILE__ __FILE_NAME__" fun r =>
      if ids r == ["unsupported.non-utf8"] && texts r == ["\"a\uFFFD.c\"", "\"a\uFFFD.c\""]
      then none else some s!"{ids r} {texts r}",
  custom "the base name's own bytes" "#line 1 \"\\xE9/\\u00E9.c\"\n__FILE_NAME__" fun r =>
    if ids r == ["unsupported.non-utf8"] && texts r == ["\"é.c\""] then none
    else some s!"{ids r} {texts r}",
  custom "a name that ends at once is empty" "#line 5 \"\\0.c\"\n#warning w" fun r =>
    if firstAt r == ":5:2" then none else some (firstAt r)
]

def suites : List (String × List TestCase) :=
  [("cpp: standard examples", standardExamples), ("cpp: replacement", replacement),
   ("cpp: built-in macros", builtins), ("cpp: conditionals", conditionals),
   ("cpp: phases 1-3", phases), ("cpp: inclusion", inclusion), ("cpp: limits", limits),
   ("cpp: locations", locations), ("cpp: differences", differences),
   ("cpp: bytes that are not UTF-8", nonUtf8), ("cpp: #line escapes", lineEscapes)]

end LeanCFrontendTests.CppTests
