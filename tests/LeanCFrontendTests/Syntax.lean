/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend
import LeanCFrontendTests.Harness

/-! Unit tests for the lexer and parser. -/

namespace LeanCFrontendTests.SyntaxTests
open LeanCFrontend LeanCFrontend.Syntax

def kinds (d : Dialect) (s : String) : List TokKind :=
  ((lex d "t.c" s).1.toList.map (·.kind)).filter (· != .eof)

def one (s : String) (d : Dialect := Dialect.default) : Option TokKind :=
  match kinds d s with
  | [k] => some k
  | _ => none

def errId (s : String) (d : Dialect := Dialect.default) : Option String :=
  (lex d "t.c" s).2[0]?.map (·.id)

def int (v : Nat) (b : IntBase) (u : Bool := false) (l : LongSuffix := .none) : Option TokKind :=
  some (.int { value := v, base := b, unsigned := u, long := l })

def flt (hex : Bool) (m : Nat) (e : Int) (s : FloatSuffix := .none) : Option TokKind :=
  some (.float { hex, mantissa := m, exponent := e, suffix := s })

def c23 : Dialect := ⟨.c23, false⟩
def c17 : Dialect := ⟨.c17, false⟩

def lexerTests : List TestCase :=
  [checkEq "decimal" (one "42") (int 42 .decimal),
   checkEq "zero" (one "0") (int 0 .decimal),
   checkEq "octal" (one "0777") (int 511 .octal),
   checkEq "octal zero" (one "00") (int 0 .octal),
   checkEq "hex" (one "0xDEADbeef") (int 0xDEADBEEF .hex),
   checkEq "binary gnu" (one "0b1011") (int 11 .binary),
   checkEq "binary c23" (one "0B1011" c23) (int 11 .binary),
   checkEq "binary c17 rejected" (errId "0b1" c17) (some "lex.binary-constant"),
   checkEq "u" (one "1u") (int 1 .decimal true),
   checkEq "UL" (one "1UL") (int 1 .decimal true .long),
   checkEq "lu" (one "1lu") (int 1 .decimal true .long),
   checkEq "ll" (one "1ll") (int 1 .decimal false .longLong),
   checkEq "LLU" (one "0x1LLU") (int 1 .hex true .longLong),
   checkEq "mixed-case ll rejected" (errId "1lL") (some "lex.bad-suffix"),
   checkEq "big value kept exactly" (one "123456789012345678901234567890")
     (int 123456789012345678901234567890 .decimal),
   checkEq "digit separators c23" (one "1'000'000" c23) (int 1000000 .decimal),
   checkEq "digit separator in hex" (one "0xFF'FF" c23) (int 0xFFFF .hex),
   checkEq "8 in octal" (errId "08") (some "lex.bad-number"),
   checkEq "wb suffix" (errId "1wb" c23) (some "unsupported.bitint"),
   checkEq "float" (one "1.5") (flt false 15 (-1)),
   checkEq "float exp" (one "1.5e3") (flt false 15 2),
   checkEq "float leading dot" (one ".25") (flt false 25 (-2)),
   checkEq "float trailing dot" (one "5.") (flt false 5 0),
   checkEq "float f" (one "2.0f") (flt false 20 (-1) .f),
   checkEq "float L" (one "1e10L") (flt false 1 10 .l),
   checkEq "float neg exp" (one "1E-5") (flt false 1 (-5)),
   checkEq "hex float" (one "0x1.8p1") (flt true 0x18 (1 - 4)),
   checkEq "hex float no frac" (one "0x1p-2") (flt true 1 (-2)),
   checkEq "hex float frac only" (one "0x.8p0") (flt true 8 (-4)),
   checkEq "hex float needs exponent" (errId "0x1.8") (some "lex.bad-number"),
   checkEq "imaginary rejected" (errId "1.0i") (some "unsupported.complex"),
   checkEq "decimal float rejected" (errId "1.0df") (some "unsupported.decimal-float"),
   checkEq "char" (one "'a'") (some (.char { pfx := .none, elems := #[.unit 97] })),
   checkEq "char escapes" (one "'\\n'") (some (.char { pfx := .none, elems := #[.unit 10] })),
   checkEq "char octal" (one "'\\377'") (some (.char { pfx := .none, elems := #[.unit 255] })),
   checkEq "char hex" (one "L'\\x1234'") (some (.char { pfx := .wide, elems := #[.unit 0x1234] })),
   checkEq "multichar" (one "'ab'") (some (.char { pfx := .none, elems := #[.unit 97, .unit 98] })),
   checkEq "ucn" (one "u'\\u00e9'") (some (.char { pfx := .utf16, elems := #[.codePoint 0xE9] })),
   checkEq "utf-8 source char" (one "U'é'") (some (.char { pfx := .utf32, elems := #[.codePoint 0xE9] })),
   checkEq "bad ucn" (errId "'\\u0041'") (some "lex.bad-ucn"),
   checkEq "gnu escape \\e" (one "'\\e'") (some (.char { pfx := .none, elems := #[.unit 27] })),
   checkEq "\\e rejected in c17" (errId "'\\e'" c17) (some "lex.bad-escape"),
   checkEq "u8 char c17" (errId "u8'a'" c17) (some "lex.u8-char"),
   checkEq "u8 char c23" (one "u8'a'" c23) (some (.char { pfx := .utf8, elems := #[.unit 97] })),
   checkEq "empty char" (errId "''") (some "lex.empty-char"),
   checkEq "string" (one "\"a\\tb\"") (some (.str { pfx := .none, elems := #[.unit 97, .unit 9, .unit 98] })),
   checkEq "u8 string" (one "u8\"x\"") (some (.str { pfx := .utf8, elems := #[.unit 120] })),
   checkEq "L prefix needs adjacency" (kinds Dialect.default "L \"x\"")
     [.ident "L", .str { pfx := .none, elems := #[.unit 120] }],
   checkEq "unterminated" (errId "\"abc") (some "lex.unterminated-string"),
   checkEq "keyword" (one "while") (some (.kw .while)),
   checkEq "gnu keyword" (one "__attribute__") (some (.kw .attribute)),
   checkEq "typeof is gnu-only before c23" (one "typeof" c17) (some (.ident "typeof")),
   checkEq "typeof in gnu17" (one "typeof") (some (.kw .typeof)),
   checkEq "bool in c23" (one "bool" c23) (some (.kw .bool)),
   checkEq "bool in c17" (one "bool" c17) (some (.ident "bool")),
   checkEq "asm in c11" (one "asm" ⟨.c11, false⟩) (some (.ident "asm")),
   checkEq "ucn identifier" (one "caf\\u00e9") (some (.ident "café")),
   checkEq "dollar identifier" (one "$x") (some (.ident "$x")),
   checkEq "punctuators" (kinds Dialect.default "a->b++<<=c...")
     [.ident "a", .punct .arrow, .ident "b", .punct .inc, .punct .shlAssign, .ident "c",
      .punct .ellipsis],
   checkEq "digraphs" (kinds Dialect.default "<: :> <% %> %: %:%:")
     [.punct .lbracket, .punct .rbracket, .punct .lbrace, .punct .rbrace, .punct .hash,
      .punct .hashhash],
   checkEq ":: only in c23" (kinds Dialect.default "::") [.punct .colon, .punct .colon],
   checkEq ":: in c23" (kinds c23 "::") [.punct .coloncolon],
   checkEq "comments" (kinds Dialect.default "a /* x */ b // y\nc") [.ident "a", .ident "b", .ident "c"],
   checkEq "pragma" (kinds Dialect.default "#pragma once\nx") [.pragma "once", .ident "x"],
   checkEq "stray" (errId "`") (some "lex.stray-character"),
   checkEq "line marker positions"
     (((lex Dialect.default "t.c" "# 7 \"f.h\" 1 3\n  x\n").1[0]?).map fun t => (t.pos, t.sysHeader))
     (some (⟨"f.h", 7, 3⟩, true)),
   checkEq "line 0 clamped"
     (((lex Dialect.default "t.c" "# 0 \"f.h\"\nx").1[0]?).map (·.pos.line)) (some 1),
   checkEq "escaped file name"
     (((lex Dialect.default "t.c" "# 2 \"a\\\\b\\\"c\"\nx").1[0]?).map (·.pos.file)) (some "a\\b\"c")]

def parse1 (s : String) (d : Dialect := Dialect.default) : Option ExternalDecl :=
  let (tu, ds) := parseText d "t.c" s
  if ds.isEmpty then tu.decls.back? else none

def parseErr (s : String) (d : Dialect := Dialect.default) : Option String :=
  (parseText d "t.c" s).2[0]?.map (·.id)

/-- The expression initialising the last declared object. -/
def initOf (s : String) : Option Expr :=
  match parse1 s with
  | some (.decl (.mk _ _ #[.mk _ _ _ _ (some (.expr e))])) => some e
  | _ => none

def isCast : Option Expr → Bool
  | some (.cast ..) => true
  | _ => false

def isBinary (op : BinaryOp) : Option Expr → Bool
  | some (.binary _ o _ _) => o == op
  | _ => false

def parserTests : List TestCase :=
  [check "typedef cast" (isCast (initOf "typedef int T; int *p; int x = (T)*p;")),
   check "parenthesised object is multiplication"
     (isBinary .mul (initOf "int a, *p; int x = (a)*p;")),
   check "shadowed typedef is an object"
     (match parse1 "typedef int T; void f(void) { int T = 1; T * 2; }" with
      | some (.func _) => true
      | _ => false),
   check "precedence" (match initOf "int x = 1 + 2 * 3;" with
      | some (.binary _ .add _ (.binary _ .mul _ _)) => true
      | _ => false),
   check "left associativity" (match initOf "int x = 1 - 2 - 3;" with
      | some (.binary _ .sub (.binary _ .sub _ _) _) => true
      | _ => false),
   check "assignment is right associative" (match parse1 "int a, b; void f(void) { a = b = 1; }" with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.expr _ _ (some (.assign _ none _ (.assign ..))))] => true
        | _ => false
      | _ => false),
   check "conditional" (match initOf "int a; int x = a ? 1 : a ? 2 : 3;" with
      | some (.cond _ _ _ (.cond ..)) => true
      | _ => false),
   check "sizeof type vs expression" (match initOf "int a; int x = sizeof(int) + sizeof a;" with
      | some (.binary _ .add (.sizeofType ..) (.sizeofExpr ..)) => true
      | _ => false),
   check "sizeof compound literal" (match initOf "int x = sizeof (int){1};" with
      | some (.sizeofExpr _ (.compoundLit ..)) => true
      | _ => false),
   check "string concatenation" (match initOf "char *s = \"ab\" L\"c\";" with
      | some (.string _ s) => s.pfx == .wide && s.elems.size == 3
      | _ => false),
   checkEq "string prefix mismatch" (parseErr "void *s = u\"a\" U\"b\";")
     (some "parse.string-prefix-mismatch"),
   check "K&R definition" (match parse1 "int f(a, b) int a; char b; { return a; }" with
      | some (.func f) => f.krDecls.size == 2
      | _ => false),
   check "function returning function pointer"
     (match parse1 "int (*f(int a))(int b) { return 0; }" with
      | some (.func _) => true
      | _ => false),
   check "parenthesised name definition"
     (match parse1 "int (g)(int a) { return a; }" with
      | some (.func _) => true
      | _ => false),
   check "abstract function parameter" (parse1 "typedef int T; void f(int (T));").isSome,
   check "label named like a typedef"
     (parse1 "typedef int T; void f(void) { T: ; }").isSome,
   check "for scope" (parse1 "typedef int T; void f(void) { for (int T = 0; T < 3; T++) ; T x; }").isSome,
   check "enumerator shadows typedef" (parse1 "typedef int A; void f(void) { enum { A }; int x = A; }").isSome,
   check "parameter shadows typedef in body"
     (parse1 "typedef int T; int f(int T) { return T + 1; }").isSome,
   check "typedef visible in later parameter"
     (parse1 "void f(int n, int a[n]);").isSome,
   checkEq "recovery continues" ((parseText Dialect.default "t.c"
       "int a = ; int b; int c = (; int d;").1.decls.size) 2,
   checkEq "recovery reports each error" ((parseText Dialect.default "t.c"
       "int a = ; int b; int c = (; int d;").2.size) 2,
   checkEq "recovery inside a block keeps later statements"
     ((parseText Dialect.default "t.c" "void f(void) { int x = ; x = 1; } int g;").2.size) 1,
   checkEq "scope restored after an error"
     ((parseText Dialect.default "t.c"
       "typedef int T; void f(void) { { int T; T = ; } T y; } T z;").2.size) 1,
   checkEq "too deep" (parseErr ("int x = " ++ "".pushn '(' 5000 ++ "1" ++ "".pushn ')' 5000 ++ ";"))
     (some "parse.too-deeply-nested"),
   check "asm statement operands" (match parse1
       "void f(int x) { int y; __asm__ volatile (\"\" : \"=r\"(y) : \"r\"(x) : \"memory\"); }" with
      | some (.func f) => match f.body with
        | .compound _ #[_, .stmt (.asm (.mk _ qs _ true outs ins cl _))] =>
          qs == #[.volatile] && outs.size == 1 && ins.size == 1 && cl.size == 1
        | _ => false
      | _ => false),
   check "asm ::: in C23" (match parse1 "void f(void) { asm (\"\" ::: \"memory\"); }" ⟨.c23, true⟩ with
      | some (.func f) => match f.body with
        | .compound _ #[.stmt (.asm (.mk _ _ _ true #[] #[] cl _))] => cl.size == 1
        | _ => false
      | _ => false),
   check "asm label" (match parse1 "int f(void) __asm__(\"g\");" with
      | some (.decl (.mk _ _ #[.mk _ _ (some _) _ _])) => true
      | _ => false),
   check "attribute after struct body" (match parse1 "struct S { char c; } __attribute__((packed));" with
      | some (.decl (.mk _ #[.type (.struct _ (.mk _ as _ _))] #[])) => as.size == 1
      | _ => false),
   check "C23 attributes" (parse1 "[[nodiscard, gnu::cold]] int f(void);" ⟨.c23, false⟩).isSome,
   checkEq "C23 attributes rejected in C17" (parseErr "[[nodiscard]] int f(void);" ⟨.c17, false⟩)
     (some "parse.expected-declaration"),
   check "designators" (match initOf "struct { int a[3]; } s = { .a[1] = 2, .a = { [0 ... 1] = 3 } };" with
      | _ => (parse1 "struct { int a[3]; } s = { .a[1] = 2, .a = { [0 ... 1] = 3 } };").isSome),
   check "statement expression" (match initOf "int x = ({ int y = 1; y; });" with
      | some (.stmtExpr _ (.compound _ items)) => items.size == 2
      | _ => false),
   check "case range" (parse1 "void f(int x) { switch (x) { case 1 ... 3: break; } }").isSome,
   check "generic" (match initOf "int a; int x = _Generic(a, int: 1, default: 2);" with
      | some (.generic _ _ as) => as.size == 2
      | _ => false),
   check "offsetof" (match initOf "struct S { int a[2]; } s; unsigned long x = __builtin_offsetof(struct S, a[1]);" with
      | some (.offsetof _ _ p) => p.size == 2
      | _ => false),
   check "va_arg" (parse1 "int f(__builtin_va_list ap) { return __builtin_va_arg(ap, int); }").isSome,
   check "typeof" (parse1 "int a; __typeof__(a) b; typeof(int *) c;").isSome,
   check "_Atomic specifier and qualifier" (parse1 "_Atomic(int) a; _Atomic int b; int *_Atomic c;").isSome,
   check "bit-fields" (parse1 "struct S { int a : 3, : 0, b : 1; };").isSome,
   check "anonymous members" (parse1 "struct S { union { int a; float b; }; struct { int c; }; };").isSome,
   check "file-scope asm" (match parse1 "__asm__(\".text\");" with
      | some (.asm ..) => true
      | _ => false),
   check "pragma at file scope" (match parse1 "#pragma weak foo\n" with
      | some (.pragma _ t) => t == "weak foo"
      | _ => false),
   check "implicit int parses" (parse1 "f(void) { return 0; }").isSome,
   check "extra semicolon in GNU" (parse1 "int a;;").isSome,
   checkEq "extra semicolon in ISO" (parseErr "int a;;" ⟨.c11, false⟩) (some "parse.empty-declaration")]

def suites : List (String × List TestCase) :=
  [("lexer", lexerTests), ("parser", parserTests)]

end LeanCFrontendTests.SyntaxTests
