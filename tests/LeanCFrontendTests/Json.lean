/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests for the JSON printer and parser, the JSON encoding of the
elaborated AST, and the JSON form of diagnostics. -/

namespace LeanCFrontendTests.JsonTests

open LeanCFrontend LeanCFrontend.Ast

def parses (s : String) : Option Json := (Json.parse s).toOption

/-- `s` is rejected, with an error mentioning `frag`. -/
def rejects (name s frag : String) (lim : Json.Limits := {}) : TestCase :=
  { name, run := pure <| match Json.parse s lim with
      | .ok j => some s!"accepted, as {j.render}"
      | .error e => if (e.splitOn frag).length > 1 then none else some s!"wrong error: {e}" }

def rep (s : String) (n : Nat) : String := String.join (List.replicate n s)

def printing : List TestCase :=
  [checkEq "null, booleans" (Json.arr #[.null, .bool true, .bool false]).render "[null,true,false]",
   checkEq "numbers" (Json.arr #[.num 0, .num (-12), .num 15 (-1), .num 3 7]).render "[0,-12,15e-1,3e7]",
   checkEq "big number" (Json.num (2 ^ 70)).render "1180591620717411303424",
   checkEq "escapes" (Json.str "a\"b\\c\nd\te\r\x01\x1f").render "\"a\\\"b\\\\c\\nd\\te\\r\\u0001\\u001f\"",
   checkEq "non-ASCII written as UTF-8" (Json.str "é€😀").render "\"é€😀\"",
   checkEq "solidus not escaped" (Json.str "a/b").render "\"a/b\"",
   checkEq "object order kept" (Json.obj #[("b", .num 1), ("a", .arr #[])]).render "{\"b\":1,\"a\":[]}",
   checkEq "empty containers" (Json.arr #[.obj #[], .arr #[]]).render "[{},[]]"]

def parsing : List TestCase :=
  [checkEq "scalars" (parses " [ null , true,false ] ") (some (.arr #[.null, .bool true, .bool false])),
   checkEq "integer" (parses "-120") (some (.num (-120))),
   checkEq "fraction" (parses "1.25") (some (.num 125 (-2))),
   checkEq "exponent" (parses "2E+3") (some (.num 2 3)),
   checkEq "fraction and exponent" (parses "-0.5e-2") (some (.num (-5) (-3))),
   checkEq "integer value of 1.0" ((parses "1.0").bind Json.int?) (some 1),
   checkEq "integer value of 12e2" ((parses "12e2").bind Json.int?) (some 1200),
   checkEq "no integer value of 1.5" ((parses "1.5").bind Json.int?) none,
   checkEq "huge exponent stays unexpanded" ((parses "1e999999999").bind Json.int?) none,
   checkEq "huge negative exponent" ((parses "1e-999999999").bind Json.int?) none,
   checkEq "zero with a huge negative exponent" ((parses "0e-999999999").bind Json.int?) (some 0),
   checkEq "an integer written with a fraction" ((parses "1500.00e-2").bind Json.int?) (some 15),
   checkEq "escapes" (parses "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\\u0041\\u00e9\"") (some (.str "\"\\/\x08\x0c\n\r\tAé")),
   checkEq "surrogate pair" (parses "\"\\ud83d\\ude00\"") (some (.str "😀")),
   checkEq "raw UTF-8" (parses "\"é😀\"") (some (.str "é😀")),
   checkEq "object" (parses "{\"a\": {\"b\": [1]}, \"c\": \"d\"}")
     (some (.obj #[("a", .obj #[("b", .arr #[.num 1])]), ("c", .str "d")])),
   checkEq "duplicate keys kept" (parses "{\"a\":1,\"a\":2}") (some (.obj #[("a", .num 1), ("a", .num 2)])),
   checkEq "empty containers" (parses "[{},[],{ },[ ]]") (some (.arr #[.obj #[], .arr #[], .obj #[], .arr #[]])),
   check "render then parse" (let j := Json.obj #[("k\n\"", .arr #[.num (-3) 2, .str "\x00é", .null])]
     parses j.render == some j),
   rejects "empty input" "" "unexpected end of input",
   rejects "whitespace only" "  \n" "unexpected end of input",
   rejects "trailing comma in array" "[1,]" "unexpected closing bracket",
   rejects "trailing comma in object" "{\"a\":1,}" "expected a string",
   rejects "missing colon" "{\"a\" 1}" "expected ':'",
   rejects "missing comma" "[1 2]" "expected ',' or ']'",
   rejects "unclosed array" "[1, 2" "expected ',' or ']'",
   rejects "unclosed object" "{\"a\": 1" "expected ',' or '}'",
   rejects "unterminated string" "\"abc" "unterminated string",
   rejects "leading zero" "012" "leading zeros",
   rejects "bare minus" "-" "expected a digit",
   rejects "fraction without digits" "1." "expected a digit after the decimal point",
   rejects "exponent without digits" "1e+" "expected a digit in the exponent",
   rejects "plus sign" "+1" "unexpected character",
   rejects "NaN" "NaN" "unexpected character",
   rejects "bad literal" "nul" "invalid literal",
   rejects "trailing garbage" "[] x" "unexpected characters after",
   rejects "two values" "1 2" "unexpected characters after",
   rejects "raw control character" "\"a\nb\"" "control character",
   rejects "bad escape" "\"\\x41\"" "invalid escape",
   rejects "short unicode escape" "\"\\u12\"" "four hexadecimal digits",
   rejects "lone high surrogate" "\"\\ud800\"" "low surrogate",
   rejects "lone low surrogate" "\"\\udc00\"" "low surrogate escape without",
   rejects "high surrogate and non-surrogate" "\"\\ud800\\u0041\"" "low surrogate",
   rejects "single quotes" "['a']" "unexpected character",
   rejects "comment" "[1] // c" "unexpected characters after",
   { name := "invalid UTF-8 in a string",
     run := pure <| match Json.parseBytes (ByteArray.mk #[34, 0xC3, 0x28, 34]) with
       | .ok _ => some "accepted"
       | .error e => if (e.splitOn "invalid UTF-8").length > 1 then none else some e },
   { name := "error position",
     run := pure <| match Json.parse "[1,\n  2,\n  x]" with
       | .ok _ => some "accepted"
       | .error e => if (e.splitOn "line 3, column 3").length > 1 then none else some e }]

/-- Deep nesting is bounded by `maxDepth` and never exhausts the stack. -/
def limits : List TestCase :=
  [check "nesting at the limit" ((Json.parse (rep "[" 10000 ++ rep "]" 10000)).toOption.isSome),
   rejects "nesting over the limit" (rep "[" 10001 ++ rep "]" 10001) "too deeply nested",
   rejects "a million open brackets" (rep "[" 1000000) "too deeply nested",
   rejects "a million open objects" (rep "{\"a\":" 1000000) "too deeply nested",
   check "a long flat array" ((Json.parse ("[" ++ ",".intercalate (List.replicate 200000 "1") ++ "]")).toOption.isSome),
   check "a custom depth limit" ((Json.parse "[[[]]]" { maxDepth := 3 }).toOption.isSome),
   rejects "over a custom depth limit" "[[[[]]]]" "too deeply nested" { maxDepth := 3 },
   rejects "a number too long" (rep "1" 1001) "number too long",
   rejects "an exponent too long" ("1e" ++ rep "1" 1001) "exponent too long",
   checkEq "the longest number accepted" ((parses (rep "9" 1000)).bind Json.int?) (some (10 ^ 1000 - 1))]

/-! ## The AST encoding -/

/-- (Irreducible, so that elaborating a test whose program is a closed term
does not try to evaluate it.) -/
@[irreducible] def elabC (src : String) (d : Dialect := Dialect.default) : Program :=
  let (tu, _) := Syntax.parseText d "t.c" src
  (Elab.elaborate {} {} tu).1

/-- A program covering the expression, statement and initialiser forms. -/
def sample : String := "
struct s { int a; unsigned b : 3; char c[4]; double d; struct s *next; };
union u { int i; float f; };
enum e { A = -1, B = 4000000000 };
static const struct s gs = { 1, 2, \"ab\", 0.1, 0 };
union u gu = { .i = 3 };
unsigned long long big = 18446744073709551615ull;
long long neg = -9223372036854775807LL - 1;
float fl = 1.5f;
double dbl = -2.25;
char *ps = \"hi\" + 1;
int arr[3] = { [2] = 7 };
int *pa = &arr[1];
extern int ext __attribute__((weak));
int f(int x, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, x);
  int y = __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  static int counter;
  struct s loc = { .a = x, .b = 1 };
  int *p = &loc.a;
  p += 2; p--; ++y; y *= 3; loc.b = 5;
  int z = (x > 0 && y < 3) || !x ? x << 2 : -x;
  switch (x) { case 1 ... 3: z++; break; case 4: z = (int)(p - &y); default: ; }
  for (int i = 0; i < 3; i++) { if (i) continue; else z ^= i; }
  while (z) z >>= 1;
  do { z = ({ int t = z; t + 1; }); } while (0);
  goto end;
end:
  z += (int)sizeof(struct s) + __builtin_popcount(3u) + *(int[]){1, 2};
  return z + counter + (int)fl + (int)loc.d + B;
}
"

def sampleProgram : Program := elabC sample

/-- The errors from parsing and elaborating `src`. -/
def errorsOf (src : String) : List String :=
  let (tu, ds) := Syntax.parseText Dialect.default "t.c" src
  let ds := ds ++ (Elab.elaborate {} {} tu).2
  (ds.filter (·.severity == .error)).toList.map Diagnostic.render

def encodeDecode (p : Program) : Option Program :=
  (JsonCodec.decodeString (JsonCodec.encodeString p)).toOption

/-- The encoding of `p` with member `k` of the top-level object replaced
by `v`. -/
def withTop (p : Program) (k : String) (v : Json) : Json :=
  match (JsonCodec.encode p).toOption.getD .null with
  | .obj fs => .obj (fs.map fun (k', v') => if k' == k then (k', v) else (k', v'))
  | j => j

def decodeError (j : Json) : Option JsonCodec.DecError :=
  match JsonCodec.decode j with
  | .ok _ => none
  | .error e => some e

def errorIs (name : String) (j : Json) (id frag : String) : TestCase :=
  { name, run := pure <| match decodeError j with
      | none => some "decoded"
      | some e =>
        if e.id == id && (toString e |>.splitOn frag).length > 1 then none
        else some s!"wrong error: [{e.id}] {e}" }

/-- A member no decoder of version 1 knows: its value is an object with an
unknown `kind`, which must be skipped, not read. -/
def extraMember : String × Json :=
  ("zzFuture", .obj #[("kind", .str "notAKind"), ("n", .arr #[.num 1, .null])])

/-- `j` with `extraMember` added to every object, at every level
(docs/AST.md, *Versioning*: a later version 1 encoder may add optional
members anywhere). -/
partial def withExtras : Json → Json
  | .obj fs => .obj ((fs.map fun (k, v) => (k, withExtras v)).push extraMember)
  | .arr a => .arr (a.map withExtras)
  | j => j

/-- `j` with `extraMember` added to the objects at the end of `path` only:
each step is an object member or an array index. -/
partial def withExtraAt : List (Sum String Nat) → Json → Json
  | [], .obj fs => .obj (fs.push extraMember)
  | .inl k :: rest, .obj fs => .obj (fs.map fun (k', v) => (k', if k' == k then withExtraAt rest v else v))
  | .inr i :: rest, .arr a => .arr (a.modify i (withExtraAt rest))
  | _, j => j

/-- The path of an expression of `sample`'s function `f`: that of its ninth
statement, `++y`. -/
def body8e : List (Sum String Nat) :=
  [.inl "functions", .inr 0, .inl "body", .inl "body", .inl "body", .inr 8, .inl "e"]

/-- `j` with `extraMember` added `n` times to every object whose `kind` is
`k`. -/
partial def withExtraOnKind (k : String) (n : Nat) : Json → Json
  | .obj fs =>
    let fs' := fs.map fun (k', v) => (k', withExtraOnKind k n v)
    if fs.any (fun m => m.1 == "kind" && m.2 == .str k) then
      .obj (fs' ++ (List.replicate n extraMember).toArray)
    else .obj fs'
  | .arr a => .arr (a.map (withExtraOnKind k n))
  | j => j

/-- A program with the builtins of #121 (#100, #104, #110): `overflowP`,
`objectSize` (with and without `dynamic`), `vaArgPack` and
`vaArgPackLen`. -/
def fortifySrc : String :=
  "typedef unsigned long size_t;
   int printf(const char *, ...);
   struct S { int b : 3; } s;
   int pred(int a, int b) { return __builtin_add_overflow_p(a, b, s.b); }
   size_t size(char *p) { return __builtin_object_size(p, 0) + __builtin_dynamic_object_size(p, 1); }
   extern inline __attribute__((gnu_inline, always_inline)) int say(const char *f, ...) {
     return printf(f, __builtin_va_arg_pack()) + __builtin_va_arg_pack_len(); }
   int call(void) { return say(\"%d\\n\", 1); }"

/-- Objects with and without explicit alignments. -/
def alignSrc : String :=
  "_Alignas(16) char g[16]; char h[16]; int a __attribute__((aligned(8))); _Alignas(0) int z;
   extern int w; _Alignas(8) int w; _Alignas(4) _Alignas(8) int v;
   typedef int T __attribute__((aligned(16))); T t; _Alignas(4) char c[16];
   int f(void) { _Alignas(32) int l = 1; int m = 2; int k __attribute__((aligned(2))) = 3;
     static _Alignas(8) char s; return l + m + k + s; }"

/-- The encoding of `p` with member `k` of its first object set to `v`. -/
def setGlobalMember (p : Program) (k : String) (v : Json) : Json :=
  match (JsonCodec.encode p).toOption.getD .null with
  | .obj fs => .obj (fs.map fun (n, x) =>
      if n == "globals" then
        match x with
        | .arr gs => (n, .arr (gs.modify 0 fun
            | .obj g => .obj ((g.filter (·.1 != k)).push (k, v))
            | j => j))
        | j => (n, j)
      else (n, x))
  | j => j

/-- `n` nested dereferences of a pointer-typed variable. -/
def deepProgram (n : Nat) : Program := Id.run do
  let ty : QualType := .ofType (.pointer (.ofType (.int .int)))
  let pos : SrcPos := { file := "d.c", line := 1, col := 1 }
  let mut e : Expr := .mk (.var (.global "p")) ty .lvalue pos
  for _ in [0:n] do
    e := .mk (.deref e false) ty .lvalue pos
  let body : FunctionBody := { params := #[], locals := #[], body := .block #[] #[.expr e] }
  let f : FunctionDecl := {
    name := "f", symbol := "f", type := .mk (.ofType .void) [] false true,
    linkage := .external, definition := .external, isInline := false, noreturn := false,
    body := some body, loc := pos }
  return {
    target := "x86_64-linux", composites := #[], enums := #[], globals := #[],
    functions := #[f], strings := #[] }

/-- A function whose body evaluates the floating constant `v` at type `ty`
(a `complexConst` with parts `v` and `im`, when given). -/
def floatProgram (v : FloatBits) (ty : CType) (im : Option FloatBits := none) : Program := Id.run do
  let pos : SrcPos := { file := "f.c", line := 1, col := 1 }
  let node : ExprNode := match im with | some i => .complexConst v i | none => .floatConst v
  let e : Expr := .mk node (.ofType ty) .rvalue pos
  let body : FunctionBody := { params := #[], locals := #[], body := .block #[] #[.expr e] }
  let f : FunctionDecl := {
    name := "f", symbol := "f", type := .mk (.ofType .void) [] false true,
    linkage := .external, definition := .external, isInline := false, noreturn := false,
    body := some body, loc := pos }
  return {
    target := "x86_64-linux", composites := #[], enums := #[], globals := #[],
    functions := #[f], strings := #[] }

/-- A program for `target` with `long double` arithmetic and a comparison
of the constant `v`, and a global whose flattened data is `items`. -/
def longDoubleProgram (target : String) (v : FloatBits) (items : Array DataItem) : Program := Id.run do
  let pos : SrcPos := { file := "l.c", line := 1, col := 1 }
  let ld : QualType := .ofType (.float .longDouble)
  let c : Expr := .mk (.floatConst v) ld .rvalue pos
  let sum : Expr := .mk (.arith .add .longDouble c c false) ld .rvalue pos
  let cmp : Expr := .mk (.cmp .lt .longDouble sum c false) (.ofType (.int .int)) .rvalue pos
  let body : FunctionBody := { params := #[], locals := #[], body := .block #[] #[.expr cmp] }
  let f : FunctionDecl := {
    name := "f", symbol := "f", type := .mk (.ofType .void) [] false true,
    linkage := .external, definition := .external, isInline := false, noreturn := false,
    body := some body, loc := pos }
  let g : GlobalVar := {
    name := "x", symbol := "x", type := .ofType (.array ld (.fixed items.size)),
    linkage := .external, status := .definition, threadLocal := false, align := 16,
    init := some { typed := .zero, flat := items }, loc := pos }
  return {
    target, composites := #[], enums := #[], globals := #[g],
    functions := #[f], strings := #[] }

/-- The globals' (but `t`'s and `s`'s) alignments, by name. -/
def globalAligns (p : Program) : Array (String × Nat × Option Nat) :=
  ((p.globals.filter fun g => g.name != "t" && g.name != "s").map fun g =>
    (g.name, g.align, g.explicitAlign)).qsort (·.1 < ·.1)

/-- The alignments of `f`'s locals. -/
def localAligns (p : Program) : Option (Array (String × Nat × Option Nat)) :=
  ((p.functions.find? (·.name == "f")).bind (·.body)).map fun b =>
    b.locals.map fun v => (v.source, v.align, v.explicitAlign)

/-- Whether explicit alignments survive the `--emit=c` round trip (of
`alignSrc`). (Not `t`, whose aligned typedef the output does not spell: it
gets an `aligned` attribute instead; the lifted `s` has another name
there.) -/
def alignsSurviveEmitC : Bool :=
  let q := elabC alignSrc
  let q2 := elabC (Emit.emitC Target.x86_64_linux Dialect.default q)
  let sa (p : Program) := (p.globals.find? (·.name.startsWith "s")).map (·.explicitAlign)
  -- `k`'s request (2) is below its alignment (4): the output asks for 4.
  let fixK (xs : Option (Array (String × Nat × Option Nat))) :=
    xs.map (·.map fun (n, a, e) => if n == "k" then (n, a, some a) else (n, a, e))
  globalAligns q == globalAligns q2 && fixK (localAligns q) == localAligns q2 && sa q2 == some (some 8)

def ast : List TestCase :=
  let p := sampleProgram
  let enc := (JsonCodec.encode p).toOption.getD .null
  let text := JsonCodec.encodeString p
  [checkEq "the sample elaborates without errors" (errorsOf sample) [],
   check "the sample has objects and functions" (p.functions.size ≥ 1 && p.globals.size ≥ 10),
   check "decode (encode p) = p on the sample" (encodeDecode p == some p),
   -- The `fenvAccess` flags: written only when true, on the six kinds, and
   -- read back; a document without them has none.
   (let src := "#pragma STDC FENV_ACCESS ON\nint f(double x, float y) {\n" ++
      "x += y; x++; return x < y * 2 && __builtin_sqrt(x) > 0; }\n" ++
      "#pragma STDC FENV_ACCESS OFF\ndouble g(double x) { return x / 3; }\n"
    let fp := elabC src
    let t := JsonCodec.encodeString fp
    let n := (t.splitOn "\"fenvAccess\":true").length - 1
    let kinds := ["conv", "arith", "cmp", "compoundAssign", "incDec", "builtin"].filter fun k =>
      (t.splitOn s!"\"kind\":\"{k}\"").length > 1
    checkEq "fenvAccess: written for the flagged nodes of all six kinds, and read back"
      (errorsOf src, n, kinds.length, encodeDecode fp == some fp, (t.splitOn "\"fenvAccess\":false").length)
      ([], 10, 6, true, 1)),
   (let src := "#pragma STDC FENV_ACCESS ON\n_Atomic double a;\n" ++
      "void f(double y) { a *= y; }\nfloat g(x) float x; { return x; }\n"
    let fp := elabC src
    let t := JsonCodec.encodeString fp
    checkEq "fenvAccess: on an atomic operation and a parameter, and read back"
      (errorsOf src, (t.splitOn "\"fenvAccess\":true").length - 1, encodeDecode fp == some fp)
      ([], 2, true)),
   -- The builtins of #100 and #110, each encoded once, and read back; the
   -- `dynamic` flag only when true.
   (let src := "int printf(const char *, ...);\nstruct S { int b : 3; } s;\n" ++
      "unsigned long f(char *p, int a) { return __builtin_object_size(p, 1) + " ++
      "__builtin_dynamic_object_size(p, 2) + __builtin_sub_overflow_p(a, 1, s.b); }\n" ++
      "extern inline __attribute__((gnu_inline)) int g(const char *f, ...) {\n" ++
      "  return printf(f, __builtin_va_arg_pack()) + __builtin_va_arg_pack_len(); }\n"
    let fp := elabC src
    let t := JsonCodec.encodeString fp
    let count (k : String) := (t.splitOn k).length - 1
    checkEq "objectSize, overflowP, vaArgPack and vaArgPackLen: encoded and read back"
      (errorsOf src, count "\"kind\":\"objectSize\",\"type\":1}", count "\"kind\":\"objectSize\",\"type\":2,\"dynamic\":true}",
        count "\"kind\":\"overflowP\",\"op\":\"sub\",\"signed\":true,\"width\":3}",
        count "\"kind\":\"vaArgPack\"}", count "\"kind\":\"vaArgPackLen\"}", count "\"dynamic\":false",
        encodeDecode fp == some fp)
      ([], 1, 1, 1, 1, 1, 0, true)),
   -- The alloca builtins of #365: `align` and `max` only when given, and
   -- the `alloca` spelling of the GNU dialects.
   (let src := "void *alloca(unsigned long);\nvoid g(char *, char *, char *, char *);\n" ++
      "void f(unsigned long n) { g(__builtin_alloca(n), __builtin_alloca_with_align(n, 64), " ++
      "__builtin_alloca_with_align_and_max(n, 128, 4096), alloca(n)); }\n"
    let fp := elabC src
    let t := JsonCodec.encodeString fp
    let count (k : String) := (t.splitOn k).length - 1
    -- (The name `alloca`: the function's declaration and the node's spelling.)
    checkEq "alloca: the three forms encoded and read back"
      (errorsOf src, count "\"kind\":\"alloca\"}", count "\"kind\":\"alloca\",\"align\":64}",
        count "\"kind\":\"alloca\",\"align\":128,\"max\":4096}", count "\"name\":\"alloca\"",
        encodeDecode fp == some fp)
      ([], 2, 1, 1, 2, true)),
   check "no fenvAccess member without the pragma"
     ((text.splitOn "fenvAccess").length == 1),
   check "a floating constant whose format is not its type's is not encoded"
     (let refused (p : Program) := match JsonCodec.encodeChecked p with
        | .error e => e.startsWith JsonCodec.badFloatPrefix | .ok _ => false
      refused (floatProgram (.binary32 0) (.float .double)) &&
      refused (floatProgram (.binary64 0) (.float .float)) &&
      refused (floatProgram (.binary32 0) (.complex .float) (some (.binary64 0))) &&
      refused (floatProgram (.binary32 0) (.complex .double) (some (.binary32 0)))),
   check "a complex constant of its type's format is encoded and decoded"
     (let p := floatProgram (.binary32 0) (.complex .float) (some (.binary32 0x3f800000))
      match JsonCodec.encodeChecked p with
      | .ok t => (JsonCodec.decodeString t).toOption == some p
      | .error _ => false),
   check "a floating constant of its type's format is encoded and decoded"
     (match JsonCodec.encodeChecked (floatProgram (.binary64 0x3ff0000000000000) (.float .double)) with
      | .ok t => (JsonCodec.decodeString t).toOption == some (floatProgram (.binary64 0x3ff0000000000000) (.float .double))
      | .error _ => false),
   check "long double constants, kinds and data items round-trip in the target's format"
     (let rt (p : Program) := match JsonCodec.encodeChecked p with
        | .ok t => (JsonCodec.decodeString t).toOption == some p
        | .error _ => false
      rt (longDoubleProgram "x86_64-linux" (.x87Extended 0x3fff8000000000000000)
        #[.float80 0x3fff8000000000000000, .float80 0xffffc000000000000000]) &&
      rt (longDoubleProgram "aarch64-linux" (.binary128 0x3fff0000000000000000000000000000)
        #[.float128 0x3fff0000000000000000000000000000, .float128 0x7fffffffffffffffffffffffffffffff]) &&
      rt (longDoubleProgram "x86_64-linux-ldbl64" (.binary64 0x3ff0000000000000) #[.float64 1])),
   check "a long double constant not in the target's format is not encoded"
     (let refused (p : Program) := match JsonCodec.encodeChecked p with
        | .error e => e.startsWith JsonCodec.badFloatPrefix | .ok _ => false
      refused (longDoubleProgram "x86_64-linux" (.binary128 1) #[]) &&
      refused (longDoubleProgram "aarch64-linux" (.x87Extended 1) #[]) &&
      refused (longDoubleProgram "aarch64-linux" (.binary64 1) #[]) &&
      refused (longDoubleProgram "x86_64-linux-ldbl64" (.x87Extended 1) #[])),
   checkEq "an x87 data item is 20 digits, a binary128 one 32"
     (let t := JsonCodec.encodeString (longDoubleProgram "x86_64-linux" (.x87Extended 1)
        #[.float80 0x3fff8000000000000000, .float128 1])
      ((t.splitOn "{\"kind\":\"float80\",\"bits\":\"0x3fff8000000000000000\"}").length,
       (t.splitOn "{\"kind\":\"float128\",\"bits\":\"0x00000000000000000000000000000001\"}").length,
       (t.splitOn "\"arithKind\":{\"kind\":\"longDouble\"}").length,
       (t.splitOn "\"cmpKind\":{\"kind\":\"longDouble\"}").length))
     (2, 2, 2, 2),
   check "block-scope tags (fileScope := false) round-trip"
     (let q := elabC "void f(void) { struct l { int a; } x; enum le { Q } y; (void)x; (void)y; }"
      q.composites.any (!·.fileScope) && q.enums.any (!·.fileScope) && encodeDecode q == some q),
   check "decode (encode p) = p on an empty program" (encodeDecode (elabC "") == some (elabC "")),
   check "the encoding is deterministic" (JsonCodec.encodeString (elabC sample) == text),
   check "the text is compact with a final newline" (text.endsWith "}\n" && !(text.splitOn "\n ").length > 1),
   checkEq "format, version and capabilities come first" (enc.render.take 103).toString
     "{\"format\":\"cfrontend/ast\",\"version\":1,\"capabilities\":[\"sizeof-erased-vm\",\"used-externals\"],\"target\":\"x8",
   check "2^64 - 1 is a string" ((text.splitOn "\"value\":\"18446744073709551615\"").length > 1),
   check "-2^63 is a string" ((text.splitOn "\"value\":\"-9223372036854775808\"").length > 1),
   check "4000000000 is a number" ((text.splitOn "\"value\":4000000000").length > 1),
   checkEq "2^53 - 1 is a number" (JsonCodec.encInt (2 ^ 53 - 1)).render "9007199254740991",
   checkEq "2^53 is a string" (JsonCodec.encInt (2 ^ 53)).render "\"9007199254740992\"",
   checkEq "-(2^53 - 1) is a number" (JsonCodec.encInt (-(2 ^ 53 - 1))).render "-9007199254740991",
   checkEq "-2^53 is a string" (JsonCodec.encInt (-(2 ^ 53))).render "\"-9007199254740992\"",
   check "double bits are 16 hex digits" ((text.splitOn "\"bits\":\"0xc002000000000000\"").length > 1),
   check "float bits are 8 hex digits" ((text.splitOn "\"bits\":\"0x3fc00000\"").length > 1),
   check "an expression nested to the parser's depth limit round-trips"
     (encodeDecode (deepProgram 9990) == some (deepProgram 9990)),
   check "a deeper one is refused by the decoder" (encodeDecode (deepProgram 9996)).isNone,
   check "and by the checked encoder" (match JsonCodec.encodeChecked (deepProgram 9996) with
     | .error e => (e.splitOn "more than the 10000").length > 1 | .ok _ => false),
   check "the checked encoder accepts the depth limit"
     ((JsonCodec.encodeChecked (deepProgram 9990)).toOption.isSome),
   check "brackets in strings do not count" (JsonCodec.textDepth "[\"[[{\\\"\",{}]" == 2),
   check "the encoder's depth is the text's"
     ([p, elabC "", deepProgram 50, elabC sample].all fun q =>
       let (t, d) := JsonCodec.encodeWithDepth q; d == JsonCodec.textDepth t),
   check "a different program is not equal" (encodeDecode p != some (elabC "int x;")),
   errorIs "unknown version refused" (withTop p "version" (.num 2)) "json.version"
     "unsupported format version 2; this decoder reads version 1",
   errorIs "version 0 refused" (withTop p "version" (.num 0)) "json.version" "version 0",
   errorIs "non-integer version refused" (withTop p "version" (.str "1")) "json.version" "must be an integer",
   errorIs "other format refused" (withTop p "format" (.str "x")) "json.format" "not an encoded AST",
   errorIs "not an object" (.arr #[]) "json.format" "expected an object",
   -- Decoder robustness (docs/AST.md, *Versioning*): unknown members
   -- are ignored, unknown kinds, wrong types, missing and repeated
   -- members are refused.
   check "an unknown top-level member is ignored"
     ((JsonCodec.decode (withExtraAt [] enc)).toOption == some p),
   check "an unknown member of a function, a statement and an expression is ignored"
     (let body : List (Sum String Nat) := [.inl "functions", .inr 0, .inl "body"]
      let e : List (Sum String Nat) := body ++ [.inl "body", .inl "body", .inr 8, .inl "e"]
      [[.inl "functions", .inr 0], body, body ++ [.inl "body"], body ++ [.inl "body", .inl "body", .inr 8],
       e, e ++ [.inl "lhs"], e ++ [.inl "lhs", .inl "v"], e ++ [.inl "arithKind"], [.inl "types", .inr 0],
       [.inl "types", .inr 0, .inl "quals"], [.inl "globals", .inr 0]].all fun path =>
        let e := withExtraAt path enc
        ((Json.render e).splitOn "zzFuture").length == 2 && (JsonCodec.decode e).toOption == some p),
   check "unknown members at every level are ignored"
     ((JsonCodec.decode (withExtras enc)).toOption == some p),
   check "and in every object of other programs"
     ([elabC "", elabC alignSrc, elabC "__asm__(\"nop\"); struct s { int a : 3; } v = { 1 };",
       elabC "#pragma STDC FENV_ACCESS ON\ndouble f(double x) { return x * 2; }"].all fun q =>
       (JsonCodec.decode (withExtras ((JsonCodec.encode q).toOption.getD .null))).toOption == some q),
   check "an embedder builtin's unknown members are ignored"
     (let ps : Array BuiltinParam := #[.scalar, .typed (.pointer (.int .char))]
      let d : BuiltinDecl := { name := "__builtin_note", params := ps, result := .typed .void, variadic := true }
      let q := { p with builtins := #[d] }
      let e := withExtras ((JsonCodec.encode q).toOption.getD .null)
      ((Json.render e).splitOn "\"zzFuture\"").length > 4 && (JsonCodec.decode e).toOption == some q),
   check "but not in an environment's builtin"
     ((JsonCodec.builtinOfJson (.obj #[("name", .str "f"), ("params", .arr #[]),
        ("result", .str "common"), ("extra", .null)])).toOption.isNone),
   errorIs "an unknown kind is still refused, among unknown members"
     (withExtras (withTop p "types" (.arr #[.obj #[("kind", .str "imaginary")]])))
     "json.decode" "unknown type kind \"imaginary\"",
   errorIs "an unknown expression kind is still refused"
     ((Json.parse (JsonCodec.encodeString p |>.replace "\"kind\":\"intConst\"" "\"kind\":\"intConstant\"")).toOption.getD .null)
     "json.decode" "unknown expression kind \"intConstant\"",
   errorIs "a repeated member is still refused"
     (match enc with | .obj fs => .obj (fs.push ("strings", .arr #[])) | j => j)
     "json.decode" "a program: duplicate member",
   errorIs "an unknown key given twice at the top level is refused"
     (match enc with | .obj fs => .obj ((fs.push ("extension", .num 1)).push ("extension", .num 2)) | j => j)
     "json.decode" "a program: duplicate member \"extension\"",
   errorIs "an unknown key given twice in an expression is refused"
     (let e := body8e
      withExtraAt e (withExtraAt e enc))
     "json.decode" "duplicate member \"zzFuture\"",
   errorIs "an unknown key given twice in a type's quals is refused"
     (let q : List (Sum String Nat) := [.inl "types", .inr 0, .inl "quals"]
      withExtraAt q (withExtraAt q enc))
     "json.decode" "at $.types[0].quals: qualifiers: duplicate member \"zzFuture\"",
   (let ps : Array BuiltinParam := #[.scalar]
    let d : BuiltinDecl := { name := "__builtin_note", params := ps, result := .common }
    let e := (JsonCodec.encode { p with builtins := #[d] }).toOption.getD .null
    let b : List (Sum String Nat) := [.inl "builtins", .inr 0]
    check "an unknown key given twice in a builtin is refused, once is not"
      ((JsonCodec.decode (withExtraAt b e)).toOption == some { p with builtins := #[d] } &&
       (match JsonCodec.decode (withExtraAt b (withExtraAt b e)) with
        | .error err => (toString err |>.splitOn "duplicate member 'zzFuture' in a builtin").length > 1
        | .ok _ => false))),
   check "an unknown key given twice in a builtin's {\"type\":S} is refused"
     (let ps : Array BuiltinParam := #[.typed (.int .int)]
      let d : BuiltinDecl := { name := "__builtin_note", params := ps, result := .common }
      let e := (JsonCodec.encode { p with builtins := #[d] }).toOption.getD .null
      let t : List (Sum String Nat) := [.inl "builtins", .inr 0, .inl "params", .inr 0]
      (JsonCodec.decode (withExtraAt t e)).toOption == some { p with builtins := #[d] } &&
        (JsonCodec.decode (withExtraAt t (withExtraAt t e))).toOption.isNone),
   (let q := elabC fortifySrc
    let e := (JsonCodec.encode q).toOption.getD .null
    let kinds := ["overflowP", "objectSize", "vaArgPack", "vaArgPackLen"]
    let t := Json.render e
    checkEq "the builtins of #121: unknown members ignored, unknown keys given twice refused"
      (errorsOf fortifySrc, kinds.all (fun k => (t.splitOn s!"\"kind\":\"{k}\"").length > 1),
       (t.splitOn "\"dynamic\":true").length - 1,
       (JsonCodec.decode (withExtras e)).toOption == some q,
       kinds.all fun k => (JsonCodec.decode (withExtraOnKind k 1 e)).toOption == some q,
       kinds.map fun k => match JsonCodec.decode (withExtraOnKind k 2 e) with
         | .error err => (toString err |>.splitOn "a builtin: duplicate member \"zzFuture\"").length > 1
         | .ok _ => false)
      ([], true, 1, true, true, [true, true, true, true])),
   errorIs "a known member of the wrong type is still refused" (withTop p "strings" (.str "x"))
     "json.decode" "at $.strings: expected an array",
   errorIs "missing member" (match enc with | .obj fs => .obj (fs.filter (·.1 != "strings")) | j => j)
     "json.decode" "missing member \"strings\"",
   errorIs "forward type reference" (withTop p "types" (.arr #[.obj #[("kind", .str "pointer"),
       ("pointee", .num 0), ("quals", JsonCodec.encQuals {}), ("written", .null)]]))
     "json.decode" "at $.types[0].pointee: type index 0 is not an earlier entry",
   errorIs "unknown type kind" (withTop p "types" (.arr #[.obj #[("kind", .str "imaginary")]]))
     "json.decode" "unknown type kind \"imaginary\"",
   errorIs "bad file index" (withTop p "files" (.arr #[])) "json.decode" "file index 0 is out of range",
   errorIs "a negative size" (withTop (elabC "struct t { int a; } v;") "composites"
       (.arr #[.obj #[("tag", .null), ("isUnion", .bool false), ("members", .arr #[]),
         ("size", .num (-1)), ("align", .num 1), ("complete", .bool true),
         ("hasFlexibleArray", .bool false), ("packed", .bool false),
         ("fileScope", .bool true), ("inFunction", .bool false)]]))
     "json.decode" "at $.composites[0].size: expected a non-negative integer",
   check "integers as strings are accepted"
     ((JsonCodec.decInt (.str "-12") { types := #[], files := #[] }).toOption == some (-12)),
   check "non-canonical integer strings are refused"
     (["012", "-0", "+1", "", "1_0", "0x10"].all fun s =>
       (JsonCodec.decInt (.str s) { types := #[], files := #[] }).toOption.isNone),
   checkEq "parse errors have the id json.parse"
     ((JsonCodec.decodeString "{").toOption.isNone, match JsonCodec.decodeString "{" with
       | .error e => e.id | .ok _ => "") (true, "json.parse"),
   check "the round-trip check passes" (JsonCodec.roundTrip p).toOption.isSome,
   -- An aligned typedef's alignment (`Quals.align`, #45) is an optional
   -- `align` member of `quals`, a power of 2 of at least 2.
   (let q := elabC "typedef int T __attribute__((aligned(16))); T x; T *p;"
    let t := JsonCodec.encodeString q
    check "an aligned type round-trips, with align in its quals"
      (encodeDecode q == some q && (t.splitOn "\"restrict\":false,\"align\":16}").length > 1)),
   (let t := JsonCodec.encodeString (elabC "typedef int T __attribute__((aligned(16))); T x;")
    check "an align that is not a power of 2 is refused"
      ((JsonCodec.decodeString (t.replace "\"align\":16}" "\"align\":12}")).toOption.isNone &&
       (JsonCodec.decodeString (t.replace "\"align\":16}" "\"align\":1}")).toOption.isNone)),
   check "fileAsms is omitted when empty" ((text.splitOn "\"fileAsms\"").length == 1),
   check "a document without fileAsms decodes (to none)"
     (match enc with
      | .obj fs => (JsonCodec.decode (.obj (fs.filter (·.1 != "fileAsms")))).toOption == some p
      | _ => false),
   check "file-scope asm is encoded and round-trips"
     (let q := elabC "__asm__(\"nop\"); int x;"
      q.fileAsms.size == 1 && ((JsonCodec.encodeString q).splitOn "\"fileAsms\"").length == 2 &&
        encodeDecode q == some q),
   check "outputLoc is omitted when absent" ((text.splitOn "\"outputLoc\"").length == 1),
   check "outputLoc is recorded, encoded and round-trips"
     (let q := elabC "int t; int e; int t = 1; __attribute__((section(\"s\"))) void f(void); void f(void) {}"
      let ol (n : String) := (q.globals.find? (·.name == n)).bind (·.outputLoc)
      (ol "t").map (·.offset) == some 4 && (ol "e").isNone &&
        ((q.functions.find? (·.name == "f")).bind (·.outputLoc)).isSome &&
        ((JsonCodec.encodeString q).splitOn "\"outputLoc\"").length == 3 && encodeDecode q == some q),
   check "declLocs and defRange are omitted when absent"
     (let q := elabC "struct S; enum E : int;"
      let t := JsonCodec.encodeString q
      (t.splitOn "\"declLocs\"").length == 1 && (t.splitOn "\"defRange\"").length == 1),
   check "every declaration and definition has a position, which round-trips"
     (let q := elabC "extern int x;\nint x;\nstruct A { struct B { int b; } bb; };\nint x = 3;\nenum E { P };\nint f(void);\nint f(void) { extern int x; return x; }\nint f(void);"
      let lines (ps : Array DeclLoc) := ps.toList.map (·.loc.line)
      let dx := ((q.globals.find? (·.name == "x")).map (·.declLocs)).getD #[]
      let df := ((q.functions.find? (·.name == "f")).map (·.declLocs)).getD #[]
      let dr (t : String) := ((q.composites.find? (·.tag == some t)).bind (·.defRange))
      lines dx == [1, 2, 4, 7] && lines df == [6, 7, 8] &&
        ((dr "B").map (·.stop.offset)).any (fun b => ((dr "A").map (·.stop.offset)).any (b < ·)) &&
        ((dr "A").map fun r => (r.start.col, r.stop.col)) == some (1, 36) &&
        ((q.enums.find? (·.tag == some "E")).bind (·.defRange)).isSome &&
        ((JsonCodec.encodeString q).splitOn "\"declLocs\"").length == 3 && encodeDecode q == some q),
   check "a redeclaration in an unselected _Generic association has a position"
     (let q := elabC "int x;\nint f(void) { return _Generic(0, long: ({ extern int x; x; }), default: 1); }\nextern int x;"
      (((q.globals.find? (·.name == "x")).map (·.declLocs.toList.map (·.loc.line))) == some [1, 2, 3])),
   -- #344 review: what typing makes for code not evaluated is not the
   -- program's, but for what declares something in scope.
   check "a default before the matching association makes no string of the program (#344)"
     (let q := elabC "const char *f(void) { return _Generic(0, default: \"dead\", int: \"live\"); }\nconst char *g(void) { return \"after\"; }"
      q.strings.toList.map (fun d => (d.symbol, d.units.toList)) ==
        [(".str.f.0", [108, 105, 118, 101, 0]), (".str.g.0", [97, 102, 116, 101, 114, 0])]),
   check "an extern declared in an unselected association keeps its strings out of the program (#344)"
     (let q := elabC "int f(void) { return sizeof(_Generic(0, int: 0, long: ({ extern int external; \"only in unselected\"; }))); }"
      q.strings.isEmpty && !q.globals.any (·.name == "external")),
   check "a static object made in an unselected association is not the program's (#344)"
     (let q := elabC "extern int missing;\nint probe = _Generic(0, int: 0, long: sizeof((int *[]){ &missing }));\nint f(void) { return _Generic(0, int: 1, long: ({ static int *q = &missing; 0; })) + __builtin_constant_p(({ static int *r = &missing; 0; })); }"
      q.globals.toList.map (·.name) == ["missing", "probe"]),
   check "a block-scope thread-local's outputLoc is the function's, not a declaration"
     (let q := elabC "int f(void) { extern _Thread_local int x; return x; }\n_Thread_local int x = 1;"
      match q.globals.find? (·.name == "x"), q.functions.find? (·.name == "f") with
      | some g, some f => g.outputLoc == some f.loc && !g.declLocs.any (·.loc == f.loc) &&
          g.declLocs.toList.map (·.loc.line) == [1, 2]
      | _, _ => false),
   check "each declaration records its scope, own status and storage-class specifier (#77)"
     (let q := elabC "extern int x;\nint x;\nstatic int s;\nint x = 3;\nint f(void);\nstatic int g(void) { return 0; }\nint f(void) { extern int x; static int l = 1; return x + l + g(); }\nextern int f(void);\nextern int y = 1;\nstatic int s;\nextern int s;"
      let facts (ds : Array DeclLoc) := ds.toList.map fun d => (d.loc.line, d.scope, d.status, d.storage, d.implicit)
      let gf (n : String) := ((q.globals.find? (·.name == n)).map (facts ·.declLocs)).getD []
      let ff (n : String) := ((q.functions.find? (·.name == n)).map (facts ·.declLocs)).getD []
      gf "x" == [(1, .file, .declaration, .extern, false), (2, .file, .tentative, .none, false),
                 (4, .file, .definition, .none, false), (7, .block, .declaration, .extern, false)] &&
      gf "s" == [(3, .file, .tentative, .static, false), (10, .file, .tentative, .static, false),
                 (11, .file, .declaration, .extern, false)] &&
      gf "l" == [(7, .block, .definition, .static, false)] &&
      gf "y" == [(9, .file, .definition, .extern, false)] &&
      ff "f" == [(5, .file, .declaration, .none, false), (7, .file, .definition, .none, false),
                 (8, .file, .declaration, .extern, false)] &&
      ff "g" == [(6, .file, .definition, .static, false)] &&
      encodeDecode q == some q),
   check "an implicit declaration is recorded as one"
     (let (tu, _) := Syntax.parseText Dialect.default "t.c" "int f(void) { return h(); }"
      let q := (Elab.elaborate { permissive := true } {} tu).1
      ((q.functions.find? (·.name == "h")).map (·.declLocs.toList.map fun d =>
          (d.scope, d.status, d.storage, d.implicit))) == some [(.block, .declaration, .none, true)] &&
        encodeDecode q == some q),
   -- (`k`'s `aligned(2)` lowers its alignment, as in GCC 14, #350.)
   check "explicit object alignments are recorded, even when they are the ABI's (#77)"
     (let q := elabC alignSrc
      let gal (n : String) := (q.globals.find? (·.name == n)).map fun g => (g.align, g.explicitAlign)
      let lal (n : String) := ((q.functions.find? (·.name == "f")).bind (·.body)).bind fun b =>
        (b.locals.find? (·.source == n)).map fun v => (v.align, v.explicitAlign)
      gal "g" == some (16, some 16) && gal "h" == some (16, none) && gal "a" == some (8, some 8) &&
        gal "z" == some (4, none) && gal "w" == some (8, some 8) && gal "v" == some (8, some 8) &&
        gal "t" == some (16, none) && gal "c" == some (4, some 4) && gal "s" == some (8, some 8) &&
        lal "l" == some (32, some 32) && lal "m" == some (4, none) && lal "k" == some (2, some 2) &&
        encodeDecode q == some q &&
        (JsonCodec.encodeString q |>.splitOn "\"explicitAlign\"").length == 9),
   check "explicit alignments survive the --emit=c round trip"
     alignsSurviveEmitC,
   check "a weaker explicit alignment from another declaration is printed as the object's (review of #86)"
     (let q := elabC "extern int x __attribute__((aligned(2))); int x = 42;"
      let out := Emit.emitC Target.x86_64_linux Dialect.default q
      let q2 := elabC out
      ((q.globals.find? (·.name == "x")).map fun g => (g.align, g.explicitAlign)) == some (4, some 2) &&
        (out.splitOn "aligned(2)").length == 1 && (out.splitOn "int x __attribute__((aligned(4)))").length > 1 &&
        ((q2.globals.find? (·.name == "x")).map (·.align)) == some 4) s!"{Emit.emitC Target.x86_64_linux Dialect.default (elabC "extern int x __attribute__((aligned(2))); int x = 42;")}",
   check "an explicit alignment replaces the array minimum for lifted statics too (review of #86)"
     (let q := elabC "char *f(void) { static _Alignas(4) char a[16]; return a; }"
      ((q.globals.find? (·.name == "a")).map fun g => (g.align, g.explicitAlign)) == some (4, some 4)),
   check "the normalised listing agrees when an aligned typedef is not spelled (review of #86)"
     (let src := "typedef int I __attribute__((aligned(16))); I x __attribute__((aligned(2)));
        int f(void) { I l __attribute__((aligned(2))) = 1; return l; }"
      let q := elabC src
      let q2 := elabC (Emit.emitC Target.x86_64_linux Dialect.default q)
      Emit.Normal.decls Target.x86_64_linux q == Emit.Normal.decls Target.x86_64_linux q2),
   check "a redeclaration in an unselected _Generic association keeps its alignment (review of #86)"
     (let q := elabC "int x;\nint f(void) { return _Generic(0, long: ({ _Alignas(64) extern int x; x; }), default: 1); }"
      ((q.globals.find? (·.name == "x")).map fun g => (g.align, g.explicitAlign)) == some (64, some 64)),
   errorIs "an explicit alignment that is not a power of 2"
     (setGlobalMember (elabC "_Alignas(8) int x;") "explicitAlign" (.num 12)) "json.decode" "power of 2",
   errorIs "an explicit alignment above the object's"
     (setGlobalMember (elabC "_Alignas(8) int x;") "explicitAlign" (.num 16)) "json.decode" "exceeds",
   check "a common symbol has the optional member `common`, absent otherwise"
     (let q := elabC "int c __attribute__((common)); int d; int e __attribute__((nocommon));"
      let s := JsonCodec.encodeString q
      (q.globals.map fun g => (g.name, g.common)) == #[("c", true), ("d", false), ("e", false)] &&
        encodeDecode q == some q && (s.splitOn "\"common\":true").length == 2 &&
        (s.splitOn "\"common\"").length == 2),
   check "with -fcommon, every external tentative definition is a common symbol but those GCC excludes (#419)"
     (let src := "int a; const int b; _Alignas(16) int c; __attribute__((visibility(\"hidden\"))) int d;
        int e[]; extern int f; int f; int g = 0; int h = 1; static int i; __attribute__((weak)) int j;
        __attribute__((section(\".s\"))) int k; __thread int l; int m __attribute__((nocommon));
        int n; int n __attribute__((nocommon)); int o __attribute__((nocommon)); int o;
        int *use(void) { return &i; }"
      let (tu, _) := Syntax.parseText Dialect.default "t.c" src
      let q := (Elab.elaborate { fcommon := true } {} tu).1
      let commons := (q.globals.filter (·.common)).map (·.name)
      let nocommons := (q.globals.filter (·.nocommon)).map (·.name)
      commons == #["a", "b", "c", "d", "e", "f", "o"] && nocommons == #["m", "n"] &&
        encodeDecode q == some q),
   check "without -fcommon, only the attribute makes a common symbol, and nocommon is recorded (#419)"
     (let q := elabC "int a; int m __attribute__((nocommon)); int c __attribute__((common));
        int r __attribute__((common)); int r __attribute__((nocommon));
        static int s __attribute__((nocommon)); int t __attribute__((nocommon)) = 1;
        int *use(void) { return &s; }"
      let s := JsonCodec.encodeString q
      (q.globals.map fun g => (g.name, g.common, g.nocommon)) ==
          #[("a", false, false), ("m", false, true), ("c", true, false), ("r", false, false),
            ("s", false, false), ("t", false, false)] &&
        encodeDecode q == some q && (s.splitOn "\"nocommon\":true").length == 2),
   -- `--empty-params-as-void` (#430, #460): it only refuses. A definition's
   -- `()` keeps its C17 type, without a prototype; a call with arguments of
   -- a function so defined is `expr.call-args`, before or after the definition.
   check "with --empty-params-as-void, a program without calls with arguments is as without it (#460)"
     (let elabE (on : Bool) (src : String) (d : Dialect := Dialect.default) : Program × Array Diagnostic :=
        let (tu, _) := Syntax.parseText d "t.c" src
        Elab.elaborate { emptyParamsAsVoid := on, dialect := d } {} tu
      let same (src : String) (d : Dialect := Dialect.default) : Bool :=
        let (q, ds) := elabE true src d
        let (q0, ds0) := elabE false src d
        q == q0 && JsonCodec.encodeString q == JsonCodec.encodeString q0 &&
          (ds.map (·.id)) == (ds0.map (·.id)) && !ds.any (·.severity == .error)
      let proto (q : Program) (n : String) : Option Bool :=
        (q.functions.find? (·.name == n)).map (·.type.prototyped)
      -- Quake's two shapes (`R_CleanupSpan`, `R_SetupAndDrawSprite`): defined
      -- with `()`, and called with no arguments.
      let quake := "typedef struct surf_s { struct surf_s *next; int spanstate; } surf_t;
        surf_t surfaces[4];
        void R_CleanupSpan () { surf_t *surf = surfaces[1].next;
          do { surf->spanstate = 0; surf = surf->next; } while (surf != &surfaces[1]); }
        void R_ScanEdges (void) { R_CleanupSpan (); }
        static int drawn;
        void R_SetupAndDrawSprite () { drawn++; }
        void R_DrawSprite (void) { R_SetupAndDrawSprite (); }"
      -- The type-sensitive constructs: `void ()` is compatible with
      -- `void (int)` (6.7.6.3p15), as in GCC (`-std=c17 -pedantic`: 1, 3, 3;
      -- tests/cli/run.sh runs them).
      let generic := "void f() {}\nint main(void) { return _Generic(&f, void (*)(int): 1, default: 0); }"
      let btc := "void f() {}\nint main(void) { return __builtin_types_compatible_p(__typeof__(f), void (int)) + 2 * __builtin_types_compatible_p(__typeof__(&f), void (*)(int)); }"
      let cond := "void f() {}\nvoid g(int x) { (void)x; }\nint c;\nint main(void) { return _Generic(c ? f : g, void (*)(int): 1, default: 0) + 2 * _Generic(c ? &f : (void (*)())0, void (*)(void): 1, default: 0); }"
      -- `()` declarations around the definition, a call through a pointer
      -- object with arguments, an identifier list, the `()` of a returned
      -- function type, an aligned result type.
      let around := "void f();\nvoid h(void) { f(); }\nvoid f() {}\nvoid g(void) { f(); }\nvoid f();\nvoid (*p)() = f;\nvoid u(void) { p(1); void (*q)() = &f; q(2, 3); (*q)(4); }"
      let ret := "int k() { return 1; }\nint (*g())() { return k; }\nint h(a) int a; { return a; }\nint m(void) { return g()(1) + h(2); }"
      -- (`__alignof__ (p(0))` is `unsupported.alignof-expr` either way.)
      let aligned := "typedef long L __attribute__((aligned(16)));\nL f() { return 0; }\nlong g(long (*p)(int)) { return __alignof__(p(0)) + __alignof__(f()); }"
      let (qa, dsa) := elabE true aligned
      let (qa0, dsa0) := elabE false aligned
      let c23 : Dialect := ⟨.c23, true⟩
      same quake && proto (elabE true quake).1 "R_CleanupSpan" == some false &&
        same generic && same btc && same cond && same around && same ret &&
        qa == qa0 && (dsa.map (·.id)) == (dsa0.map (·.id)) &&
        proto (elabE true ret).1 "h" == some false &&
        -- In C23, `()` is `(void)` with or without the option.
        same quake c23 && proto (elabE true quake c23).1 "R_CleanupSpan" == some true),
   check "with --empty-params-as-void, a call with arguments of a function defined with () is refused, wherever it is (#460)"
     (let errIds (on : Bool) (src : String) (permissive := false) : List String :=
        let (tu, _) := Syntax.parseText Dialect.default "t.c" src
        ((Elab.elaborate { emptyParamsAsVoid := on, permissive } {} tu).2.filter (·.severity == .error)).toList.map (·.id)
      let four := ["expr.call-args", "expr.call-args", "expr.call-args", "expr.call-args"]
      let calls := "void h(void) { f(1); (f)(2); (&f)(3); (*f)(4); f(); }"
      -- After the definition, and before it (through a declaration).
      let after := "void f() {}\n" ++ calls
      let before := "void f();\n" ++ calls ++ "\nvoid f() {}"
      -- After a later `()` declaration; in its own body; in operands that are
      -- not evaluated; and through an implicit declaration (with -fpermissive).
      let later := "void f();\nvoid f() {}\nvoid f();\nvoid g(void) { f(1); }"
      let own := "void f() { f(1); }"
      let uneval := "int f();\nint x = sizeof f(1);\n__typeof__(f(2)) y;\nint f() { return 0; }\nint g(void) { return sizeof(f(4)) + _Generic(f(5), int: 0); }"
      let implicit := "int g(void) { return f(1); }\nint f() { return 0; }"
      -- The callee of `g()(1)` is not a designator; `g(1)` is.
      let ret := "int k() { return 1; }\nint (*g())() { return k; }\nint m(void) { return g(1)() + g()(2); }"
      -- A declaration that is not a definition, and an identifier list, are unchanged.
      let decl := "void f();\nvoid g(void) { f(1, 2); }"
      let knr := "int h(a) int a; { return a; }\nint g(void) { return h(1); }"
      -- Codex review of #460: a qualified function type, whose designator's
      -- address is converted to the unqualified pointer type (`unqualCallee`);
      -- a prototype with parameters that GCC accepts after the definition
      -- (`abs`, a library function's); and a `gnu_inline` definition with
      -- `()` that a definition with an identifier list replaces (whose
      -- calls reach the replacement, GCC: 17).
      let qual := "typedef int F();\nconst F f;\nint f() { return 0; }\nint g(void) { return f(1) + (&f)(2) + (*f)(3); }"
      let abs := "int abs() { return 0; }\nint abs(int);\nint g(void) { return abs(17); }"
      let gnuInline := "extern inline __attribute__((gnu_inline)) int f() { return 0; }\nint g(void) { return f(17); }\nint f(x) int x; { return x; }\nint h(void) { return f(18); }"
      let gnuInline2 := "extern inline __attribute__((gnu_inline)) int f(x) int x; { return x; }\nint g(void) { return f(17); }\nint f() { return 0; }"
      errIds true after == four && errIds false after == [] &&
        errIds true before == four && errIds false before == [] &&
        errIds true later == ["expr.call-args"] && errIds false later == [] &&
        errIds true own == ["expr.call-args"] && errIds false own == [] &&
        errIds true uneval == ["expr.call-args", "expr.call-args", "expr.call-args", "expr.call-args"] &&
        errIds false uneval == [] &&
        errIds true implicit true == ["expr.call-args"] && errIds false implicit true == [] &&
        errIds true ret == ["expr.call-args"] && errIds false ret == [] &&
        errIds true decl == [] && errIds true knr == [] &&
        errIds true qual == ["expr.call-args", "expr.call-args", "expr.call-args"] && errIds false qual == [] &&
        errIds true abs == ["expr.call-args"] && errIds false abs == [] &&
        errIds true gnuInline == [] && errIds false gnuInline == [] &&
        errIds true gnuInline2 == ["expr.call-args"] && errIds false gnuInline2 == []),
   check "with --empty-params-as-void, a definition () after a prototype with parameters conflicts, as without it (#430)"
     (let (tu, _) := Syntax.parseText Dialect.default "t.c" "void f(int);\nvoid f() {}"
      let (tu0, _) := Syntax.parseText Dialect.default "t.c" "void f(void);\nvoid f() {}"
      ((Elab.elaborate { emptyParamsAsVoid := true } {} tu).2.toList.map (·.id)).contains "decl.conflicting-types" &&
        (Elab.elaborate { emptyParamsAsVoid := true } {} tu0).2.isEmpty),
   errorIs "`nocommon` present but false"
     (setGlobalMember (elabC "int x __attribute__((nocommon));") "nocommon" (.bool false)) "json.decode" "only when true",
   errorIs "`nocommon` on a definition"
     (setGlobalMember (elabC "int x = 1;") "nocommon" (.bool true)) "json.decode" "nocommon object",
   errorIs "`nocommon` on a common symbol"
     (setGlobalMember (elabC "int x __attribute__((common));") "nocommon" (.bool true)) "json.decode" "nocommon object",
   errorIs "`common` present but false"
     (setGlobalMember (elabC "int x __attribute__((common));") "common" (.bool false)) "json.decode" "only when true",
   errorIs "`common` on a definition"
     (setGlobalMember (elabC "int x = 1;") "common" (.bool true)) "json.decode" "external tentative definition",
   errorIs "`common` on an object of internal linkage"
     (setGlobalMember (elabC "static int x;") "common" (.bool true)) "json.decode" "external tentative definition",
   check "an implicit declaration at file scope has file scope (review of #86)"
     (let (tu, _) := Syntax.parseText Dialect.default "t.c" "__typeof__(foo()) x;"
      let q := (Elab.elaborate { permissive := true } {} tu).1
      ((q.functions.find? (·.name == "foo")).map (·.declLocs.toList.map fun d =>
          (d.scope, d.status, d.storage, d.implicit))) == some [(.file, .declaration, .none, true)] &&
        encodeDecode q == some q),
   check "a function's tentative declaration is rejected (review of #86)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "int f(void);")).replace
        "\"status\":\"declaration\"" "\"status\":\"tentative\"") with
      | .error e => ((toString e).splitOn "tentative definition").length > 1
      | .ok _ => false),
   check "an object's implicit declaration is rejected (review of #86)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "extern int x;")).replace
        "\"storage\":\"extern\"}" "\"storage\":\"none\",\"implicit\":true}") with
      | .error e => ((toString e).splitOn "implicit").length > 1
      | .ok _ => false),
   check "an object's block-scope declaration without extern is rejected (review of #86)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "int f(void) { extern int x; return x; }")).replace
        "\"storage\":\"extern\"}" "\"storage\":\"none\"}") with
      | .error e => ((toString e).splitOn "block-scope").length > 1
      | .ok _ => false),
   check "declLocs entries are written in full, implicit only when true"
     (let t := JsonCodec.encodeString (elabC "static int v;")
      (t.splitOn "\"scope\":\"file\",\"status\":\"tentative\",\"storage\":\"static\"}").length == 2 &&
        (t.splitOn "\"implicit\"").length == 1),
   -- #111: each declaration's alignment specifiers and their spelling.
   check "_Alignas and GNU aligned are told apart, per declaration (#111, case 1)"
     (let q := elabC "_Alignas(16) int a;\nint b __attribute__((aligned(16)));\n_Alignas(8) int m __attribute__((aligned(16)));"
      let specs (n : String) := (q.globals.find? (·.name == n)).map fun g =>
        (g.align, g.explicitAlign, g.declLocs.toList.map fun d => (d.alignas, d.gnuAligned))
      specs "a" == some (16, some 16, [(some 16, none)]) &&
        specs "b" == some (16, some 16, [(none, some 16)]) &&
        specs "m" == some (16, some 16, [(some 8, some 16)]) && encodeDecode q == some q),
   check "C23's alignas and [[gnu::aligned]] are spelled as _Alignas and aligned (#111)"
     (let q := elabC "alignas(8) int a;\nint n [[gnu::aligned(8)]];" ⟨.c23, false⟩
      let specs (n : String) := (q.globals.find? (·.name == n)).map fun g =>
        g.declLocs.toList.map fun d => (d.alignas, d.gnuAligned)
      specs "a" == some [(some 8, none)] && specs "n" == some [(none, some 8)]),
   check "a specifier equal to the type's alignment is recorded (#111, case 2)"
     (let q := elabC "struct s { int x; };\n_Alignas(4) struct s g;\nstruct s h;\n_Alignas(int) struct s k;\n_Alignas(0) int z;"
      let specs (n : String) := (q.globals.find? (·.name == n)).map fun g =>
        (g.align, g.declLocs.toList.map fun d => (d.alignas, d.gnuAligned))
      specs "g" == some (4, [(some 4, none)]) && specs "h" == some (4, [(none, none)]) &&
        specs "k" == some (4, [(some 4, none)]) && specs "z" == some (4, [(none, none)])),
   check "the definition's own specifier, apart from a redeclaration's (#111, case 3)"
     (let q := elabC "_Alignas(4) extern int a[4]; int a[4] = {3};\nextern int c __attribute__((aligned(4)));\nint c __attribute__((aligned(16))) = 1;"
      let specs (n : String) := (q.globals.find? (·.name == n)).map fun g =>
        (g.explicitAlign, g.declLocs.toList.map fun d => (d.status, d.alignas, d.gnuAligned))
      specs "a" == some (some 4, [(.declaration, some 4, none), (.definition, none, none)]) &&
        specs "c" == some (some 16, [(.declaration, none, some 4), (.definition, none, some 16)]) &&
        encodeDecode q == some q),
   check "block-scope declarations and functions record theirs (#111)"
     (let q := elabC "int x;\nvoid f(void) __attribute__((aligned(32)));\nint g(void) { static _Alignas(32) int z; _Alignas(16) extern int x; return z + x; }"
      let gs (n : String) := (q.globals.find? (·.name == n)).map fun g =>
        g.declLocs.toList.map fun d => (d.scope, d.alignas, d.gnuAligned)
      gs "z" == some [(.block, some 32, none)] && gs "x" == some [(.file, none, none), (.block, some 16, none)] &&
        ((q.functions.find? (·.name == "f")).map (·.declLocs.toList.map (·.gnuAligned))) == some [some 32] &&
        encodeDecode q == some q),
   check "alignas and gnuAligned are omitted when absent (#111)"
     (let t := JsonCodec.encodeString (elabC "int v; _Alignas(8) int w; int y __attribute__((aligned(8)));")
      (t.splitOn "\"alignas\":8").length == 2 && (t.splitOn "\"gnuAligned\":8").length == 2 &&
        (t.splitOn "\"alignas\"").length == 2 && (t.splitOn "\"gnuAligned\"").length == 2),
   check "a declaration's alignment that is not a power of 2 is rejected (#111)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "_Alignas(8) int w;")).replace
        "\"alignas\":8" "\"alignas\":6") with
      | .error e => ((toString e).splitOn "power of 2").length > 1
      | .ok _ => false),
   check "a declaration's alignment above explicitAlign is rejected (#111)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "_Alignas(8) int w;")).replace
        "\"alignas\":8" "\"alignas\":8,\"gnuAligned\":64") with
      | .error e => ((toString e).splitOn "above the object's explicitAlign").length > 1
      | .ok _ => false),
   check "a function's declaration with alignas is rejected (#111)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "void f(void);")).replace
        "\"storage\":\"none\"}" "\"storage\":\"none\",\"alignas\":8}") with
      | .error e => ((toString e).splitOn "alignment specifier").length > 1
      | .ok _ => false),
   -- #117: each member's own alignment specifiers.
   check "members record their own alignment specifiers (#117)"
     (let q := elabC ("struct S { _Alignas(16) int a; int b __attribute__((aligned(8))); char c;\n" ++
        "  int bf : 3 __attribute__((aligned(4))); _Alignas(0) int z; _Alignas(int) char w;\n" ++
        "  _Alignas(8) int m __attribute__((aligned(32))); _Alignas(8) struct { int q; }; };\n" ++
        "struct __attribute__((packed)) P { _Alignas(4) int a; char b; int c __attribute__((aligned(2))); };\n" ++
        "typedef int A8 __attribute__((aligned(8))); struct T { A8 t; };\n" ++
        "struct U { char a; __attribute__((aligned(16))) struct { int r; }; };\n" ++
        "struct S s; struct P p; struct T t; struct U u;")
      let specs (tag : String) := (q.composites.find? (·.tag == some tag)).map fun c =>
        c.members.toList.map fun m => (m.name, m.align, m.alignas, m.gnuAligned)
      specs "S" == some [(some "a", 16, some 16, none), (some "b", 8, none, some 8), (some "c", 1, none, none),
          (some "bf", 4, none, some 4), (some "z", 4, none, none), (some "w", 4, some 4, none),
          (some "m", 32, some 8, some 32), (none, 8, some 8, none)] &&
        specs "P" == some [(some "a", 4, some 4, none), (some "b", 1, none, none), (some "c", 2, none, some 2)] &&
        specs "T" == some [(some "t", 8, none, none)] &&
        -- GCC ignores a GNU attribute before an anonymous member (#117 review).
        specs "U" == some [(some "a", 1, none, none), (none, 4, none, none)] &&
        encodeDecode q == some q),
   check "a member's alignas below its type's alignment is rejected (#117 review)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "struct S { _Alignas(8) int b; } s;")).replace
        "\"alignas\":8" "\"alignas\":2") with
      | .error e => ((toString e).splitOn "below the alignment 4").length > 1
      | .ok _ => false),
   check "member alignment specifiers are omitted when absent (#117)"
     (let t := JsonCodec.encodeString (elabC "struct S { int a; _Alignas(8) int b; int c __attribute__((aligned(16))); } s;")
      (t.splitOn "\"alignas\":8").length == 2 && (t.splitOn "\"gnuAligned\":16").length == 2 &&
        (t.splitOn "\"alignas\"").length == 2 && (t.splitOn "\"gnuAligned\"").length == 2),
   check "a member's specifier above its alignment is rejected (#117)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "struct S { _Alignas(8) int b; } s;")).replace
        "\"alignas\":8" "\"alignas\":16") with
      | .error e => ((toString e).splitOn "above its alignment").length > 1
      | .ok _ => false),
   check "a bit-field with alignas is rejected (#117)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString
        (elabC "struct S { int b : 3 __attribute__((aligned(4))); } s;")).replace
        "\"gnuAligned\":4" "\"alignas\":4") with
      | .error e => ((toString e).splitOn "bit-field has an alignment specifier").length > 1
      | .ok _ => false),
   -- #117: where a block-scope declaration's scope ends.
   check "a block-scope declaration's scope end (#117)"
     (let src := "_Alignas(4) int x;\nint f(int c) {\n  {\n    extern _Alignas(8) int x;\n    x = 1;\n  }\n" ++
        "  for (int i = 0; i < 3; i++) { extern int y; y = i; }\n" ++
        "  if (c) g();\n  return x + ({ extern int z; z; });\n}\n"
      match elaborate { Env.x86_64LinuxGlibc #[] with permissive := true } src "t.c" with
      | .error _ => false
      | .ok e =>
        let q := e.program
        let ends (n : String) := ((q.globals.find? (·.name == n)).map (·.declLocs) <|>
            (q.functions.find? (·.name == n)).map (·.declLocs)).map fun ds =>
          ds.toList.map fun d => (d.scope, d.scopeEnd.map fun p => (p.line, p.col))
        ends "x" == some [(.file, none), (.block, some (6, 3))] &&
          ends "y" == some [(.block, some (7, 54))] &&
          -- Implicit: bound at file scope, no declarator (#117 review).
          ends "g" == some [(.block, none)] &&
          ends "z" == some [(.block, some (9, 34))] &&
          ends "f" == some [(.file, none)] && encodeDecode q == some q &&
          -- Each scope end is after its identifier, in the lexed text.
          q.globals.all fun g => g.declLocs.all fun d =>
            d.scopeEnd.all fun (p : SrcPos) => d.loc.offset < p.offset),
   check "scope starts: after the whole declarator (#117 review)"
     (let src := "int x[4];\nvoid f(void) { extern int x[sizeof x / sizeof(int)]; }\n" ++
        "int __attribute__((aligned(8))) *p = 0, (*q)(int z);\nint g(int i) { if (i) h(); return h(); }\n" ++
        "int k(int a[h2()]) { return a[0]; }\n"
      match elaborate { Env.x86_64LinuxGlibc #[] with permissive := true } src "t.c" with
      | .error _ => false
      | .ok e =>
        let q := e.program
        let at_ (n : String) := ((q.globals.find? (·.name == n)).map (·.declLocs) <|>
            (q.functions.find? (·.name == n)).map (·.declLocs)).map fun ds =>
          ds.toList.map fun d => (d.scopeStart.map fun p => (p.line, p.col), d.scopeEnd.map fun p => (p.line, p.col))
        -- The block-scope x's scope starts at its `]`, after `sizeof x`.
        at_ "x" == some [(some (1, 8), none), (some (2, 51), some (2, 54))] &&
          at_ "p" == some [(some (3, 34), none)] && at_ "q" == some [(some (3, 51), none)] &&
          at_ "f" == some [(some (2, 12), none)] && at_ "k" == some [(some (5, 18), none)] &&
          at_ "h" == some [(none, none)] && at_ "h2" == some [(none, none)] &&
          encodeDecode q == some q),
   check "each member has the range of its declaration, which round-trips"
     (let src := "struct outer { struct inner *p; struct inner { int a; } in; };\n" ++
        "struct m { int a, b; union { int u; float f; }; __extension__ struct { int x; } ; };\n" ++
        "struct bf { unsigned x : 3, : 0, y : 2 __attribute__((aligned(4))); _Static_assert(1, \"ok\"); char fam[]; };\n"
      match elaborate (Env.x86_64LinuxGlibc #[]) src "t.c" with
      | .error _ => false
      | .ok e =>
        let q := e.program
        let lc (p : SrcPos) := (p.line, p.col)
        let ranges (t : String) := (q.composites.find? (·.tag == some t)).map fun c =>
          c.members.toList.map fun m => (m.name, m.declRange.map fun r => (lc r.start, lc r.stop))
        let within (r s : SrcRange) := s.start.offset ≤ r.start.offset && r.stop.offset ≤ s.stop.offset
        let outer := (q.composites.find? (·.tag == some "outer")).map (·.members)
        let inner := (q.composites.find? (·.tag == some "inner")).bind (·.defRange)
        -- Both members of `outer`; `inner`, defined in the second, is
        -- inside that member's range only.
        ranges "outer" == some [(some "p", some ((1, 16), (1, 31))), (some "in", some ((1, 33), (1, 59)))] &&
          (match outer, inner with
           | some #[p, i], some d =>
             d.start == (i.declRange.map (·.start)).getD d.stop &&
               (i.declRange.map (within d)) == some true && (p.declRange.map (within d)) == some false
           | _, _ => false) &&
          -- One range for `int a, b;`; the anonymous members have theirs
          -- (the second without its `__extension__`).
          ranges "m" == some [(some "a", some ((2, 12), (2, 20))), (some "b", some ((2, 12), (2, 20))),
                              (none, some ((2, 22), (2, 47))), (none, some ((2, 63), (2, 81)))] &&
          -- Named and unnamed bit-fields of one attributed declaration share
          -- its range; the `_Static_assert` gives none; a flexible array
          -- member has its own.
          ranges "bf" == some [(some "x", some ((3, 13), (3, 67))), (none, some ((3, 13), (3, 67))),
                               (some "y", some ((3, 13), (3, 67))), (some "fam", some ((3, 94), (3, 104)))] &&
          ((JsonCodec.encodeString q).splitOn "\"declRange\"").length == 15 && encodeDecode q == some q),
   check "a member has no range when typing has no tokens"
     ((elabC "struct s { int a; };").composites.all fun c => c.members.all (·.declRange.isNone)),
   check "typing gives the scopes from the tokens it is given, and none without them (#305)"
     (let src := "int a[1];\nint f(void) { static int s; return s + a[0]; }\n"
      let (toks, _) := Syntax.lex Dialect.default "t.c" src
      let (tu, _) := Syntax.parse Dialect.default toks
      let scopes (p : Program) := p.globals.toList.map fun g =>
        g.declLocs.toList.map fun d => (d.scopeStart.map fun p => (p.line, p.col), d.scopeEnd.map fun p => (p.line, p.col))
      let without := (Elab.elaborate {} {} tu).1
      let with_ := (Elab.elaborate {} {} tu (declSource toks none (provenance := false))).1
      scopes without == [[(none, none)], [(none, none)]] &&
        scopes with_ == [[(some (1, 8), none)], [(some (2, 26), some (2, 46))]]),
   -- #305: a declaration in a statement expression in an old-style
   -- parameter declaration, which the pass before typing gave none, has
   -- the scope of its declarator and of the statement expression's block.
   check "a declaration in an old-style parameter declaration's statement expression (#305)"
     (match elaborate { Env.x86_64LinuxGlibc #[] with permissive := true }
        "int f(a) int a[({ static int s; 1; })]; { return 0; }\n" "t.c" with
      | .error _ => false
      | .ok e =>
        let q := e.program
        let at_ := (q.globals.find? (·.name == "s")).map fun g => g.declLocs.toList.map fun d =>
          (d.scopeStart.map fun p => (p.line, p.col), d.scopeEnd.map fun p => (p.line, p.col))
        at_ == some [(some (1, 30), some (1, 36))] && encodeDecode q == some q),
   check "scope positions with line or column 0, or on an implicit declaration, are rejected (#117 review)"
     (match elaborate { Env.x86_64LinuxGlibc #[] with permissive := true }
        "int x;\nvoid f(void) { extern int x; g(); }\n" "t.c" with
      | .error _ => false
      | .ok e =>
        let q := e.program
        let edit (f : DeclLoc → DeclLoc) : Program :=
          { q with globals := q.globals.map fun g => { g with declLocs := g.declLocs.map f },
                   functions := q.functions.map fun g => { g with declLocs := g.declLocs.map f } }
        let refused (p : Program) (frag : String) :=
          match JsonCodec.decodeString (JsonCodec.encodeString p) with
          | .error e => ((toString e).splitOn frag).length > 1
          | .ok _ => false
        refused (edit fun d => { d with scopeEnd := d.scopeEnd.map ({ · with line := 0, col := 0 }) })
            "not a token's position" &&
          refused (edit fun d => { d with scopeStart := d.scopeStart.map ({ · with col := 0 }) })
            "not a token's position" &&
          refused (edit fun d => if d.implicit then { d with scopeStart := some d.loc } else d)
            "implicit declaration has no scope" &&
          encodeDecode q == some q),
   check "a file-scope declaration with a scope end is rejected (#117)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "int w;")).replace
        "\"storage\":\"none\"}" "\"storage\":\"none\",\"scopeEnd\":[0,1,1,0]}") with
      | .error e => ((toString e).splitOn "no scope end").length > 1
      | .ok _ => false),
   -- #402: positions of two files are ordered by the program's sections.
   check "a scope that ends in another file decodes, with sections or none (#402 review)"
     (let src := "# 1 \"m.c\"\nint f(void) {\n  { extern int x;\n# 1 \"h.h\" 1\n  x = 1; }\n  return 0;\n}\n"
      let (toks, _) := Syntax.lex Dialect.default "m.c" src
      let (tu, _) := Syntax.parse Dialect.default toks
      let q := (Elab.elaborate {} {} tu (declSource toks none (provenance := false))).1
      let xEnd := (q.globals.find? (·.name == "x")).bind fun g =>
        g.declLocs.findSome? fun d => d.scopeEnd.map fun e => (d.loc.file, e.file, decide (e.offset < d.loc.offset))
      -- The scope end, in h.h, has a smaller offset than x's identifier.
      xEnd == some ("m.c", "h.h", true) && q.sections.size == 2 && encodeDecode q == some q &&
        -- As after linking several units: no sections, no order to check.
        encodeDecode { q with sections := #[] } == some { q with sections := #[] }),
   check "sections not in order, or two consecutive of one file, are rejected (#402 review)"
     (let q := elabC "int a;"
      let refused (secs : Array (String × Nat)) :=
        match JsonCodec.decodeString (JsonCodec.encodeString { q with sections := secs }) with
        | .error e => ((toString e).splitOn "sections:").length > 1
        | .ok _ => false
      q.sections == #[("t.c", 0)] && refused #[("t.c", 0), ("t.c", 5)] &&
        refused #[("t.c", 5), ("u.c", 0), ("t.c", 3)] && refused #[("t.c", 5), ("u.c", 0), ("t.c", 5)] &&
        encodeDecode { q with sections := #[("t.c", 0), ("u.c", 0), ("t.c", 9)] } ==
          some { q with sections := #[("t.c", 0), ("u.c", 0), ("t.c", 9)] }),
   check "places in the unit compare by section, then offset, at any offset (#402 review)"
     (let x := Ast.SectionIndex.of #[("a", 0), ("b", 0), ("a", 2 ^ 50)]
      let p (f : String) (o : Nat) : SrcPos := { file := f, line := 1, col := 1, offset := o }
      x.lt (p "a" (2 ^ 48 + 28)) (p "b" 10) && !x.lt (p "b" 10) (p "a" (2 ^ 48 + 28)) &&
        x.lt (p "b" 10) (p "a" (2 ^ 50 + 1)) && x.ordered (p "a" 0) (p "b" 0) &&
        !x.ordered (p "a" 0) (p "c" 0) && x.ordered (p "c" 0) (p "c" 1)),
   check "the elaborator orders positions of two files without the tokens (#402 review)"
     (let d : Dialect := ⟨.c17, false⟩
      let src := "# 1 \"m.c\"\n__extension__ int x =\n# 1 \"h.h\" 1\nsizeof(void);\n"
      let (toks, _) := Syntax.lex d "m.c" src
      let (tu, _) := Syntax.parse d toks
      let errs (src : Elab.DeclSource) :=
        ((Elab.elaborate { dialect := d } {} tu src).2.filter (·.severity == .error)).size
      tu.sections.size == 2 && errs {} == 0 && errs (declSource toks none (provenance := false)) == 0),
   -- #114: an asm operand's constraint as written, when it is not the rendering.
   check "an asm constraint as written, when the elaborator changed it (#114)"
     (let q := elabC "void f(unsigned short p, int r) { __asm__ volatile (\"\" : : \"Nd\"(p), \"Nd\"(0x80), \"ri\"(1));\n__asm__ (\"\" : \"=ri\"(r) : \"0\"(r)); }"
      let asms := ((q.functions.find? (·.name == "f")).bind (·.body)).map fun b => match b.body with
        | .block _ ss => ss.toList.filterMap fun | .asm i _ _ => some i | _ => none
        | _ => []
      let ws := (asms.getD []).map fun i => (i.outputs.toList.map (·.written), i.inputs.toList.map (·.written))
      ws == [([], [some "Nd", some "Nd", none]), ([some "=ri"], [none])] && encodeDecode q == some q &&
        ((JsonCodec.encodeString q).splitOn "\"written\":\"Nd\"").length == 3 &&
        ((JsonCodec.encodeString q).splitOn "\"written\":\"=ri\"").length == 2),
   check "a 'written' that does not resolve to the constraint is refused (#114 review)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "void f(int r) { __asm__ (\"\" : \"=ri\"(r)); }")).replace
        "\"written\":\"=ri\"" "\"written\":\"+a\"") with
      | .error e => ((toString e).splitOn "does not resolve").length > 1
      | .ok _ => false),
   check "a function's alignment from an unselected _Generic association is kept (#111 review)"
     (let q := elabC "void f(void);\nint g(void) { return _Generic(0, long: ({ extern void f(void) __attribute__((aligned(32))); 1; }), default: 0); }\nvoid f(void) {}"
      ((q.functions.find? (·.name == "f")).map fun f => (f.align, f.declLocs.toList.map (·.gnuAligned))) ==
        some (some 32, [none, some 32, none])),
   check "an asm constraint written as rendered is refused as 'written' (#114)"
     (match JsonCodec.decodeString ((JsonCodec.encodeString (elabC "void f(int r) { __asm__ (\"\" : \"=ri\"(r)); }")).replace
        "\"written\":\"=ri\"" "\"written\":\"=r\"") with
      | .error e => ((toString e).splitOn "rendering").length > 1
      | .ok _ => false),
   errorIs "a duplicate member" (match enc with | .obj fs => .obj (fs.push ("strings", .arr #[])) | j => j)
     "json.decode" "duplicate member",
   errorIs "a duplicate optional member"
     (match enc with | .obj fs => .obj ((fs.push ("fileAsms", .arr #[])).push ("fileAsms", .arr #[])) | j => j)
     "json.decode" "duplicate member"]

/-! ## Integer kinds outside the type table (#276) -/

/-- Every integer kind: the standard ones and every `bits` kind that
occurs (`IntKind.bitsWidthOK`), of both signednesses. -/
def everyIntKind : List IntKind :=
  IntKind.all ++ ([false, true].flatMap fun s =>
    ((List.range 128).filter IntKind.bitsWidthOK).map (IntKind.bits s))

/-- A program with an enum of compatible type `c` and a string literal
object of element type `e`, neither used. -/
def kindProgram (c e : IntKind) : Program :=
  { target := "x86_64-linux", composites := #[], globals := #[], functions := #[],
    enums := #[{ tag := some "E", compatible := c, fixedUnderlying := true,
                 enumerators := #[("A", 0)], constantsHaveEnumType := true, complete := true }],
    strings := #[{ symbol := ".str", elem := e, units := #[0] }] }

/-- `p`'s encoding with the member `k` of its first enum (`enums`) or
string (`strings`), `table`, replaced by `v`, or removed when `v` is
none. -/
def withTableMember (p : Program) (table k : String) (v : Option Json) : Json :=
  let edit : Json → Json
    | .obj fs => .obj (match v with
        | some v => if fs.any (·.1 == k) then fs.map fun (k', w) => (k', if k' == k then v else w)
                    else fs.push (k, v)
        | none => fs.filter (·.1 != k))
    | j => j
  match (JsonCodec.encode p).toOption.getD .null with
  | .obj fs => .obj (fs.map fun (k', w) => (k', if k' == table then
      (match w with | .arr xs => .arr (xs.modify 0 edit) | w => w) else w))
  | j => j

def intKinds : List TestCase :=
  let ks := everyIntKind
  let texts := ks.map fun k => JsonCodec.encodeString (kindProgram k k)
  let b40 := kindProgram (.bits false 40) (.bits true 7)
  [check "every integer kind: 14 standard ones and 238 of bit-field widths" (ks.length == 14 + 2 * 123),
   -- decode (encode p) = p, with the derived (structural) `BEq`, for each
   -- kind as an enum's compatible type and as a string's element type.
   check "decode (encode p) = p for an enum's compatible type and a string's element type of every kind"
     (ks.all fun k => encodeDecode (kindProgram k .char) == some (kindProgram k .char) &&
       encodeDecode (kindProgram .int k) == some (kindProgram .int k) &&
       (JsonCodec.roundTrip (kindProgram k k)).toOption.isSome),
   check "programs that differ only in such a kind encode differently"
     (texts.eraseDups.length == texts.length),
   check "a bits kind is its carrier with a width member"
     (let t := JsonCodec.encodeString b40
      (t.splitOn "\"compatible\":\"ulong\",\"compatibleWidth\":40,").length == 2 &&
        (t.splitOn "\"elem\":\"schar\",\"elemWidth\":7,").length == 2),
   check "no width member for a standard kind"
     (let t := JsonCodec.encodeString (kindProgram .ulong .char)
      (t.splitOn "Width").length == 1),
   check "a document without the width members decodes as the carrier"
     ((JsonCodec.decode (withTableMember b40 "enums" "compatibleWidth" none)).toOption.map (·.enums.map (·.compatible))
        == some #[.ulong] &&
      (JsonCodec.decode (withTableMember b40 "strings" "elemWidth" none)).toOption.map (·.strings.map (·.elem))
        == some #[.schar]),
   -- Codex review of #276: a width the decoder refuses is not written.
   check "encodeChecked refuses a kind of a width no bit-field type has"
     (([kindProgram (.bits true 8) .char, kindProgram .int (.bits true 8), kindProgram (.bits false 128) .char,
        kindProgram (.bits false 0) .char].all fun p =>
         match JsonCodec.encodeChecked p with
         | .error e => e.startsWith JsonCodec.badWidthPrefix
         | .ok _ => false) &&
       (JsonCodec.encodeChecked (kindProgram (.bits true 7) .char)).toOption.isSome),
   errorIs "a width that no type of the carrier has"
     (withTableMember b40 "enums" "compatibleWidth" (some (.num 20))) "json.decode" "no 20-bit integer type is carried by \"ulong\"",
   errorIs "a standard width"
     (withTableMember b40 "strings" "elemWidth" (some (.num 8))) "json.decode" "no 8-bit integer type is carried by \"schar\""]

/-! ## Diagnostics -/

def diagnostics : List TestCase :=
  let pos (l c : Nat) : SrcPos := { file := "a \"b\".c", line := l, col := c }
  let d : Diagnostic := {
    id := "x.y", severity := .warning, range := some ⟨pos 1 2, pos 1 5⟩,
    message := "m\n", notes := [{ message := "n" }] }
  [checkEq "the JSON form" d.toJson.render
     ("{\"format\":\"cfrontend/diagnostic\",\"version\":1,\"id\":\"x.y\",\"severity\":\"warning\"," ++
      "\"message\":\"m\\n\",\"range\":{\"start\":{\"file\":\"a \\\"b\\\".c\",\"line\":1,\"col\":2}," ++
      "\"end\":{\"file\":\"a \\\"b\\\".c\",\"line\":1,\"col\":5}},\"notes\":[{\"message\":\"n\",\"range\":null}]," ++
      "\"expansion\":[]}"),
   checkEq "without a range" (Diagnostic.error "e" "m").toJson.render
     "{\"format\":\"cfrontend/diagnostic\",\"version\":1,\"id\":\"e\",\"severity\":\"error\",\"message\":\"m\",\"range\":null,\"notes\":[],\"expansion\":[]}",
   check "an expansion chain"
     ((({ d with expansion := [{ «macro» := "M", range := none }] } : Diagnostic).toJson.render.splitOn
       "\"expansion\":[{\"macro\":\"M\",\"range\":null}]").length > 1)]

/-- Automatic objects whose address the source takes, or that have an
alignment specifier, in operands evaluated or not (issue #285). The first
five are the issue's examples. -/
def notRegSrc : String :=
  "int f1(void) { unsigned char c; (void)sizeof &c; return c; }
   int f2(void) { unsigned char c; char b[sizeof &c]; b[0] = 0; return c + b[0]; }
   int f3(void) { unsigned char c; (void)_Generic(0, int: 0, default: (void *)&c); return c; }
   int f4(void) { unsigned char c; (void)_Generic(&c, unsigned char *: 0); return c; }
   int f5(void) { _Alignas(0) unsigned char c; return c; }
   int plain(void) { int c = 1; int d = c + 1; return c + d; }
   int reg(void) { register int r = 1; register int a[2]; a[0] = r; return a[0] + r; }
   int other(void) { int a = 1, b = 2; int *p = &a; return *p + b; }
   struct S { int m; char arr[4]; };
   int member(void) { struct S s; s.m = 0; return (int)sizeof &s.m + s.m; }
   int decay(void) { struct S s; int a[2]; s.m = 0; a[1] = 0; return (int)sizeof s.arr[0] + (int)sizeof a[1] + a[1] + s.m; }
   int element(void) { int a[2]; a[0] = 0; return (int)sizeof &a[0]; }
   int stmtexpr(void) { int c = 0; return (int)sizeof ({ int *p = &c; *p; }) + c; }
   int stmtres(void) { struct S s; s.m = 0; return (int)sizeof &({ s; }).arr + s.m; }
   int vla(int n) { int c = 0; char v[n + sizeof &c]; v[0] = 0; return v[0] + c; }
   int caselab(int x) { int c = 0; switch (x) { case sizeof &c: return 1; } return c; }
   int enumer(void) { int c = 0; enum { E = sizeof &c }; return E + c; }
   int alignof_(void) { int c = 0; return (int)__alignof__(&c) + c; }
   int typeof_(void) { int c = 0; typeof(&c) p = 0; return p == 0 ? c : 0; }
   int alignas_(void) { int c = 0; _Alignas(sizeof &c) char d = 0; return c + d; }
   int lifted(void) { int c = 0; static char b[sizeof &c]; return b[0] + c; }
   int param(int n, char (*q)[sizeof &n]) { return n + (int)sizeof *q; }
   int param2(int n, int m) { return (int)sizeof &n + m; }
   int lit(void) { int *p = &(int){ 1 }; return *p; }
   int cpx(void) { double _Complex z = 0; return (int)sizeof &__real__ z; }
   int constp(void) { int c = 0; return __builtin_constant_p(&c) + c; }"

/-- Whether the object of C name `n` (a parameter or a local) of `fn` is
`notRegisterable`. -/
def notRegOf (q : Program) (fn n : String) : Option Bool :=
  ((q.functions.find? (·.name == fn)).bind (·.body)).bind fun b =>
    ((b.params.map (·.var) ++ b.locals).find? (·.source == n)).map (·.notRegisterable)

def notRegisterable : List TestCase :=
  let q := elabC notRegSrc
  let on (fn n : String) := notRegOf q fn n == some true
  let off (fn n : String) := notRegOf q fn n == some false
  let text := JsonCodec.encodeString q
  [checkEq "the source elaborates without errors" (errorsOf notRegSrc) [],
   check "the issue's examples: sizeof, an array bound, _Generic's associations and controlling expression, _Alignas(0) (and b, subscripted)"
     (on "f1" "c" && on "f2" "c" && on "f2" "b" && on "f3" "c" && on "f4" "c" && on "f5" "c"),
   check "_Alignas(0) is recorded as no explicit alignment"
     ((((q.functions.find? (·.name == "f5")).bind (·.body)).bind (·.locals.find? (·.source == "c"))).map
       (·.explicitAlign) == some none),
   check "plain uses, register objects (a register array decays), another object's address"
     (off "plain" "c" && off "plain" "d" && off "reg" "r" && off "reg" "a" &&
      on "other" "a" && off "other" "b" && off "other" "p"),
   check "a member, an array member's and an array's decay, an element"
     (on "member" "s" && on "decay" "s" && on "decay" "a" && on "element" "a"),
   check "inside a statement expression, and through its result"
     (on "stmtexpr" "c" && off "stmtexpr" "p" && on "stmtres" "s"),
   check "a VLA bound (and the subscripted VLA), a case label, an enumerator, __alignof__, typeof"
     (on "vla" "c" && on "vla" "v" && off "vla" "n" && on "caselab" "c" && on "enumer" "c" &&
      on "alignof_" "c" && on "typeof_" "c" && off "typeof_" "p"),
   check "an alignment specifier, and an address in one"
     (on "alignas_" "c" && on "alignas_" "d"),
   check "the bound of a block-scope static object" (on "lifted" "c"),
   check "a parameter: in a later parameter's declarator, and in the body"
     (on "param" "n" && off "param" "q" && on "param2" "n" && off "param2" "m"),
   check "a compound literal, a part of a complex object, __builtin_constant_p's operand"
     ((((q.functions.find? (·.name == "lit")).bind (·.body)).map
        (·.locals.toList.map fun v => (v.source, v.notRegisterable))) == some [("p", false), ("", true)] &&
      on "cpx" "z" && on "constp" "c"),
   check "the flag survives the JSON round trip, written only when set"
     (encodeDecode q == some q && (text.splitOn "\"notRegisterable\":true").length == 28 &&
      (text.splitOn "\"notRegisterable\"").length == 28),
   check "a prototype's parameter is not the enclosing function's object of that name"
     (let q := elabC "int g(void) { int n = 0; void h(int n, char (*p)[sizeof &n]); return n; }"
      notRegOf q "g" "n" == some false),
   check "an address in an unselected association, in a function after a prototype that takes its parameter's"
     (let q := elabC "void h(int n, char (*p)[sizeof &n]);
        int g(int n) { int c = 0; return _Generic(1, int: n, default: &c) + c; }"
      notRegOf q "g" "n" == some false && notRegOf q "g" "c" == some true),
   -- The review of #285: objects by identity, not by a name another may take.
   check "a prototype's register parameter, and a local of its name in a later declarator"
     (let src := "int g(void) { void (*h)(register int x, char (*p)[sizeof ({ int x; &x; })]); h = 0; return h == 0; }
        int k(void) { void (*h)(int x, char (*p)[sizeof ({ int x; &x; })]); h = 0; return h == 0; }"
      let q := elabC src
      errorsOf src == [] && notRegOf q "g" "x" == some true && notRegOf q "k" "x" == some true),
   check "an address taken in a discarded compound literal type name is not a later object's"
     (let src := "int f(void) { int a = (typeof(({ int x; &x; 0; }))){0}; int x = a; return x; }"
      errorsOf src == [] && notRegOf (elabC src) "f" "x" == some false),
   check "so a later explicit register variable of that name passes the checker"
     (let src := "int f(void) { int a = (typeof(({ int x; &x; 0; }))){0};
        register int x __asm__(\"r12\") = a; return x; }"
      let q := elabC src
      errorsOf src == [] && notRegOf q "f" "x" == some false &&
        (Check.checkWellTyped Target.x86_64_linux q).toOption.isSome),
   check "an address taken in a discarded type name of an object that remains is kept"
     (let src := "int f(void) { int c = 0; int a = (typeof(({ (void)&c; 0; }))){0}; return a + c; }"
      errorsOf src == [] && notRegOf (elabC src) "f" "c" == some true),
   check "the address of a compound literal of variably modified type"
     (let src := "void f(int n) { (void)&(int (*)[n]){0}; }"
      errorsOf src == [] && (((elabC src).functions.find? (·.name == "f")).bind (·.body)).map
        (fun b => b.locals.toList.filter (·.name.startsWith "__compound_literal") |>.map (·.notRegisterable)) == some [true]),
   check "a compound literal of variably modified type whose address the source does not take"
     (let src := "int f(int n) { return *(int (*)[n]){0} == 0; }"
      errorsOf src == [] && (((elabC src).functions.find? (·.name == "f")).bind (·.body)).map
        (fun b => b.locals.toList.filter (·.name.startsWith "__compound_literal") |>.map (·.notRegisterable)) == some [false]),
   -- lean-verified-c-compiler's cases: the only address use is erased or folded.
   check "_Alignof and _Alignas of type names, block-scope prototype and typedef bounds, __alignof__, __typeof__, __builtin_constant_p (also in an enumerator), __builtin_types_compatible_p, __builtin_expect's hint"
     (let src := "int t1(void) { unsigned char c; (void)_Alignof(int (*)[(&c, 1)]); return c; }
        int t2(void) { unsigned char c; _Alignas(int (*)[(&c, 1)]) long d = 0; return c + d; }
        int t3a(void) { unsigned char c; int g(int x[(&c, 1)]); return c; }
        int t3b(void) { unsigned char c; typedef int F(int x[(&c, 1)]); return c; }
        int t4(void) { unsigned char c; (void)__alignof__(&c); return c; }
        int t5(void) { unsigned char c; __typeof__(&c) p = 0; return c + (p == 0); }
        int t6a(void) { unsigned char c; (void)__builtin_constant_p(&c); return c; }
        int t6b(void) { unsigned char c; enum { K = __builtin_constant_p(&c) }; return c + K; }
        int t7(void) { unsigned char c; (void)__builtin_types_compatible_p(int (*)[(&c, 1)], int (*)[1]); return c; }
        int t8(void) { unsigned char c; (void)__builtin_expect(0, (long)&c); return c; }"
      let q := elabC src
      errorsOf src == [] &&
        ["t1", "t2", "t3a", "t3b", "t4", "t5", "t6a", "t6b", "t7", "t8"].all (notRegOf q · "c" == some true)),
   -- #312: memory-only `asm` operands take the object's address, erased or not.
   check "a memory-only asm operand (=m, +m, m) in an erased statement expression: sizeof, _Alignof's and __builtin_types_compatible_p's type names, __alignof__, typeof, __builtin_constant_p, _Generic's unselected association and controlling expression, an array bound, a case label, an enumerator, _Alignas, a block-scope static's bound; through a member, a statement expression's result, a complex part; evaluated"
     (let src := "struct S { char m; char n; };
        int issue(void) { char c; (void) sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; }); return c + 1; }
        int rw(void) { char c; (void) sizeof ({ __asm__ (\"\" : \"+m\" (c)); 0; }); return c + 1; }
        int in(void) { char c; (void) sizeof ({ __asm__ (\"\" : : \"m\" (c)); 0; }); return c + 1; }
        int alignof1(void) { char c; (void) _Alignof (int (*)[sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; })]); return c + 1; }
        int alignof2(void) { char c; (void) __alignof__ (({ __asm__ (\"\" : \"=m\" (c)); 0; })); return c + 1; }
        int typeof1(void) { char c; typeof (({ __asm__ (\"\" : \"=m\" (c)); 0; })) d = 0; return c + d; }
        int constp(void) { char c; int k = __builtin_constant_p (({ __asm__ (\"\" : \"=m\" (c)); 0; })); return c + k; }
        int gen(void) { char c; int k = _Generic (1, int: 0, default: ({ __asm__ (\"\" : \"=m\" (c)); 0; })); return c + k; }
        int genc(void) { char c; int k = _Generic (({ __asm__ (\"\" : \"=m\" (c)); 0; }), int: 0, default: 1); return c + k; }
        int bound(void) { char c; char b[sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; })] = {0}; return c + b[0]; }
        int caselab(int x) { char c; switch (x) { case sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; }): return c + 1; } return 0; }
        int enumer(void) { char c; enum { K = sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; }) }; return c + K; }
        int alignas1(void) { char c; _Alignas (sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; })) char d = 0; return c + d; }
        int lifted(void) { char c; static char b[sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; })]; return c + b[0]; }
        int typesc(void) { char c; return __builtin_types_compatible_p (int (*)[sizeof ({ __asm__ (\"\" : \"=m\" (c)); 0; })], int (*)[4]) + c; }
        int member(void) { struct S c; (void) sizeof ({ __asm__ (\"\" : \"=m\" (c.m)); 0; }); return c.m + 1; }
        int stmtres(void) { char c; (void) sizeof ({ __asm__ (\"\" : \"=m\" (({ c; }))); 0; }); return c + 1; }
        int cpx(void) { _Complex double c; (void) sizeof ({ __asm__ (\"\" : \"=m\" (__real__ c)); 0; }); return (int)__real__ c + 1; }
        int evald(void) { char c; __asm__ (\"\" : \"=m\" (c)); return c + 1; }
        int evaldin(void) { char c = 0; __asm__ (\"\" : : \"m\" (c)); return c + 1; }"
      let q := elabC src
      errorsOf src == [] &&
        ["issue", "rw", "in", "alignof1", "alignof2", "typeof1", "constp", "gen", "genc", "bound",
         "caselab", "enumer", "alignas1", "lifted", "typesc", "member", "stmtres", "cpx", "evald",
         "evaldin"].all (notRegOf q · "c" == some true) &&
        notRegOf q "typeof1" "d" == some false && notRegOf q "constp" "k" == some false &&
        notRegOf q "caselab" "x" == some false),
   check "asm operands whose constraint allows a register do not set it (GCC accepts them of a register object), in memory or not"
     (let src := "struct Big { long a, b, c, d, e; };
        int rm(void) { char c; (void) sizeof ({ __asm__ (\"\" : \"=rm\" (c)); 0; }); return c + 1; }
        int r(void) { char c = 0; __asm__ (\"\" : : \"r\" (c)); return c + 1; }
        int rw(void) { char c = 0; __asm__ (\"\" : \"+rm\" (c)); return c + 1; }
        int bigin(void) { struct Big c; (void) sizeof ({ __asm__ (\"\" : : \"rm\" (c)); 0; }); return (int)c.a + 1; }
        int bigout(void) { struct Big c; __asm__ (\"\" : \"=rm\" (c)); return (int)c.a + 1; }"
      let q := elabC src
      errorsOf src == [] && ["rm", "r", "rw", "bigin", "bigout"].all (notRegOf q · "c" == some false)),
   errorIs "`notRegisterable` present but false"
     (match (JsonCodec.encode (elabC "int f(void) { int x = 0; return x; }")).toOption.getD .null with
      | .obj fs => .obj (fs.map fun (n, x) =>
          if n == "functions" then match x with
            | .arr #[.obj ffs] => (n, .arr #[.obj (ffs.map fun (k, y) =>
                if k == "body" then match y with
                  | .obj bfs => (k, .obj (bfs.map fun (bk, by_) =>
                      if bk == "locals" then match by_ with
                        | .arr #[.obj lfs] => (bk, .arr #[.obj (lfs.push ("notRegisterable", .bool false))])
                        | o => (bk, o)
                      else (bk, by_)))
                  | o => (k, o)
                else (k, y))])
            | o => (n, o)
          else (n, x))
      | j => j) "json.decode" "present only when true"]

def suites : List (String × List TestCase) :=
  [("JSON printer", printing), ("JSON parser", parsing), ("JSON limits", limits),
   ("AST JSON encoding", ast), ("AST JSON integer kinds", intKinds),
   ("JSON diagnostics", diagnostics), ("AST notRegisterable (#285, #312)", notRegisterable)]

end LeanCFrontendTests.JsonTests
