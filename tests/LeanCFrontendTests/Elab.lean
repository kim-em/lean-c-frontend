/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests for literal typing, float rounding and constant evaluation. -/

namespace LeanCFrontendTests.ElabTests

open LeanCFrontend LeanCFrontend.Elab LeanCFrontend.Syntax LeanCFrontend.Ast

def t := Target.x86_64_linux

def lit (v : Nat) (base : IntBase := .decimal) (u : Bool := false) (l : LongSuffix := .none) : IntLit :=
  { value := v, base, unsigned := u, long := l }

def intTyping : List TestCase :=
  [checkEq "0 is int" (intConstType t (lit 0)) (.ok .int),
   checkEq "INT_MAX is int" (intConstType t (lit 2147483647)) (.ok .int),
   checkEq "2147483648 is long" (intConstType t (lit 2147483648)) (.ok .long),
   checkEq "0x80000000 is unsigned int" (intConstType t (lit 0x80000000 .hex)) (.ok .uint),
   checkEq "0xffffffff is unsigned int" (intConstType t (lit 0xffffffff .hex)) (.ok .uint),
   checkEq "0x100000000 is long" (intConstType t (lit 0x100000000 .hex)) (.ok .long),
   checkEq "0x8000000000000000 is unsigned long" (intConstType t (lit 0x8000000000000000 .hex)) (.ok .ulong),
   checkEq "9223372036854775808 decimal" (intConstType t (lit 9223372036854775808)) .decimalUnsigned,
   checkEq "2^64 too large" (intConstType t (lit (2 ^ 64) .hex)) .tooLarge,
   checkEq "1u" (intConstType t (lit 1 .decimal true)) (.ok .uint),
   checkEq "1l" (intConstType t (lit 1 .decimal false .long)) (.ok .long),
   checkEq "1ll" (intConstType t (lit 1 .decimal false .longLong)) (.ok .llong),
   checkEq "1ull" (intConstType t (lit 1 .decimal true .longLong)) (.ok .ullong),
   checkEq "0x8000000000000000ll" (intConstType t (lit 0x8000000000000000 .hex false .longLong)) (.ok .ullong),
   checkEq "4294967296u" (intConstType t (lit 4294967296 .decimal true)) (.ok .ulong),
   checkEq "binary like hex" (intConstType t (lit 0x80000000 .binary)) (.ok .uint)]

def flit (hex : Bool) (m : Nat) (e : Int) : FloatLit :=
  { (default : FloatLit) with hex := hex, mantissa := m, exponent := e }
/-- The bits of a literal without a suffix and with `f`, through the
elaborator's suffix dispatch (`Float.literalConst`); `tests/floatlit`
checks source spellings against strtod and strtof. -/
def r64 (hex : Bool) (m : Nat) (e : Int) : Nat :=
  (Float.literalConst .binary64 (flit hex m e)).2.1.toNat
def r32 (hex : Bool) (m : Nat) (e : Int) : Nat :=
  (Float.literalConst .binary64 { flit hex m e with suffix := .f }).2.1.toNat
def flags64 (hex : Bool) (m : Nat) (e : Int) : Bool × Bool :=
  let fl := (Float.literalBits .binary64 (flit hex m e)).2
  (fl.overflow, fl.underflow)

def floats : List TestCase :=
  [checkEq "1.0" (r64 false 1 0) 0x3FF0000000000000,
   checkEq "0.1" (r64 false 1 (-1)) 0x3FB999999999999A,
   checkEq "0.1f" (r32 false 1 (-1)) 0x3DCCCCCD,
   checkEq "1e308" (r64 false 1 308) 0x7FE1CCF385EBC8A0,
   checkEq "DBL_MAX" (r64 false 17976931348623157 292) 0x7FEFFFFFFFFFFFFF,
   checkEq "1e309 overflows" (r64 false 1 309) 0x7FF0000000000000,
   checkEq "DBL_TRUE_MIN" (r64 false 49406564584124654 (-340)) 1,
   checkEq "half DBL_TRUE_MIN rounds to even 0" (r64 true 1 (-1075)) 0,
   checkEq "just above half DBL_TRUE_MIN" (r64 true 3 (-1076)) 1,
   checkEq "DBL_MIN" (r64 true 1 (-1022)) 0x0010000000000000,
   checkEq "1e-400 underflows" (r64 false 1 (-400)) 0,
   checkEq "0x1p0f" (r32 true 1 0) 0x3F800000,
   checkEq "FLT_MAX" (r32 true 0xFFFFFF 104) 0x7F7FFFFF,
   checkEq "tie to even 2^53+1" (r64 false 9007199254740993 0) 0x4340000000000000,
   checkEq "tie to even 2^53+3" (r64 false 9007199254740995 0) 0x4340000000000002,
   checkEq "huge exponent" (r64 false 1 1000000000) 0x7FF0000000000000,
   checkEq "tiny exponent" (r64 false 1 (-1000000000)) 0,
   -- 1 + 2^-24 + tiny rounds up in binary32; through binary64 it would
   -- become the tie 1 + 2^-24 and round to even, 1.0.
   checkEq "no double rounding for f" (r32 false 10000000596046447753906251 (-25)) 0x3F800001,
   checkEq "binary32 tie to even" (r32 false 1000000059604644775390625 (-24)) 0x3F800000,
   checkEq "1e309 and 1e-400 raise overflow and underflow" (flags64 false 1 309, flags64 false 1 (-400))
     ((true, false), (false, true)),
   checkEq "2.75 truncates to 2" (FloatBits.binary64 0x4006000000000000).trunc? (some 2),
   checkEq "-0.5 truncates to 0" (FloatBits.binary64 0xBFE0000000000000).trunc? (some 0)]

def wrapping : List TestCase :=
  [checkEq "wrap 256 to uchar" (wrapTo t .uchar 256) 0,
   checkEq "wrap -1 to uint" (wrapTo t .uint (-1)) 4294967295,
   checkEq "wrap 128 to schar" (wrapTo t .schar 128) (-128),
   checkEq "wrap 2 to bool" (wrapTo t .bool 2) 1,
   checkEq "promote char" (promoteKind t .char) .int,
   checkEq "promote ushort" (promoteKind t .ushort) .int,
   checkEq "common int uint" (commonIntKind t .int .uint) .uint,
   checkEq "common long uint" (commonIntKind t .long .uint) .long,
   checkEq "common llong ulong" (commonIntKind t .llong .ulong) .ullong]

/-! ## `__int128` on AArch64 -/

/-- Elaborate `src` (already preprocessed) for target `tg`: the static data
of each defined object, by name. -/
def dataOf (src : String) (n : String) (tg : Target := t) : Option (Array Ast.DataItem) :=
  let opts : Options := { target := tg }
  let (tu, _) := Syntax.parseText opts.dialect "unit.c" src
  let (p, _) := elaborate opts {} tu
  (p.globals.toList.filterMap fun g => g.init.map fun i => (g.name, i.flat)).lookup n

/-- `__int128` is the same type on AArch64 as on x86-64 (the AAPCS64 gives
it 16 bytes, aligned to 16), with the same little-endian static data. -/
def int128Aarch64 : List TestCase :=
  let a := Target.aarch64_linux
  [checkEq "uint128 layout on aarch64" (a.intLayout .uint128) ⟨16, 16⟩,
   checkEq "int128 width on aarch64" (a.intWidth .int128) 128,
   checkEq "uint128 data on aarch64"
     (dataOf "unsigned __int128 x = ((unsigned __int128)3 << 64) | 2;" "x" a)
     (some #[.int 8 2, .int 8 3]),
   checkEq "int128 data on aarch64" (dataOf "__int128 x = -2;" "x" a)
     (some #[.int 8 (2 ^ 64 - 2), .int 8 (2 ^ 64 - 1)])]

/-- Source literals through the parser and the elaborator's suffix
dispatch: `1 + 2^-24 + 10^-26` with `f` rounds directly to binary32 (up, to
`1 + 2^-23`); without a suffix it rounds to binary64, and converting that
to `float` meets the tie `1 + 2^-24` and gives 1 (the double rounding an
`f` literal must not have). `tests/floatlit` compares many more spellings
with strtof and strtod. -/
def sourceLiterals : List TestCase :=
  [checkEq "1.00000005960464477539062501f is binary32, rounded once"
     (dataOf "float x = 1.00000005960464477539062501f;" "x") (some #[.float32 0x3F800001]),
   checkEq "1.00000005960464477539062501 is binary64"
     (dataOf "double x = 1.00000005960464477539062501;" "x") (some #[.float64 0x3FF0000010000000]),
   checkEq "(float)1.00000005960464477539062501 rounds twice"
     (dataOf "float x = 1.00000005960464477539062501;" "x") (some #[.float32 0x3F800000]),
   checkEq "0x1.000001p0f is a binary32 tie, to even"
     (dataOf "float x = 0x1.000001p0f;" "x") (some #[.float32 0x3F800000]),
   checkEq "0x1.0000010000000001p0F rounds up"
     (dataOf "float x = 0x1.0000010000000001p0F;" "x") (some #[.float32 0x3F800001])]

/-- The scoped binding table: shadowing, removal on scope exit, and
binding at file scope underneath block-scope bindings. -/
def scopedMaps : List TestCase :=
  let m : ScopedMap Nat := {}
  let (m, f1) := m.bind 0 "x" 10
  let (m, f2) := m.bind 2 "x" 12
  let (m, f3) := m.bind 2 "x" 22
  let (m1, f4) := m.bind 0 "x" 20
  let m2 := m1.unbind 2 "x"
  [check "first binding is fresh" f1,
   check "a deeper binding is fresh" f2,
   check "rebinding in the same scope is not fresh" (!f3),
   check "rebinding at file scope is not fresh" (!f4),
   checkEq "innermost binding wins" (m.find? "x") (some 22),
   checkEq "binding in scope 2" (m.findAt? 2 "x") (some 22),
   checkEq "no binding in scope 1" (m.findAt? 1 "x") none,
   checkEq "file-scope rebinding keeps the inner one" (m1.find? "x") (some 22),
   checkEq "file scope after rebinding" (m1.findAt? 0 "x") (some 20),
   checkEq "closing scope 2 exposes file scope" (m2.find? "x") (some 20),
   checkEq "closing the last scope removes the name" ((m2.unbind 0 "x").find? "x") none,
   checkEq "an unbound name" (m.find? "y") none]

/-- The IDs of the errors from parsing and elaborating `text` in `d`. -/
def errorIds (d : Dialect) (text : String) : List String :=
  let (tu, pd) := parseText d "t.c" text
  let (_, ed) := elaborate { dialect := d } {} tu
  ((pd ++ ed).filter (·.severity == .error)).toList.map (·.id)

def c23 : Dialect := { std := .c23, gnu := false }

/-- The IDs of the warnings from parsing and elaborating `text` in `d`. -/
def warningIds (d : Dialect) (text : String) : List String :=
  let (tu, pd) := parseText d "t.c" text
  let (_, ed) := elaborate { dialect := d } {} tu
  ((pd ++ ed).filter (·.severity == .warning)).toList.map (·.id)

/-- The symbol and section of each object `text` declares, in `d`. -/
def objectSymbols (d : Dialect) (text : String) : List (String × String × Option String) :=
  let (tu, _) := parseText d "t.c" text
  let (p, _) := elaborate { dialect := d } {} tu
  p.globals.toList.map fun g => (g.name, g.symbol, g.attrs.sectionName)

/-- The symbol and whether it is weak, of each function `text` declares,
in `d`. -/
def functionSymbols (d : Dialect) (text : String) : List (String × String × Bool) :=
  let (tu, _) := parseText d "t.c" text
  let (p, _) := elaborate { dialect := d } {} tu
  p.functions.toList.map fun f => (f.name, f.symbol, f.attrs.weak)

/-- C23 `nullptr` comparisons, as GCC 14 types them (the elaborator tests
check against the host GCC, which may predate `nullptr`). -/
def nullptrs : List TestCase :=
  [checkEq "nullptr == nullptr is int"
     (errorIds c23 "_Static_assert(_Generic(nullptr == nullptr, int: 1, default: 0), \"\");") [],
   checkEq "nullptr against 0"
     (errorIds c23 "_Static_assert(_Generic(nullptr != 0, int: 1, default: 0) && _Generic(0 == nullptr, int: 1, default: 0), \"\");") [],
   checkEq "nullptr against a null pointer"
     (errorIds c23 "_Static_assert(_Generic((void *)0 == nullptr, int: 1, default: 0), \"\");") [],
   checkEq "pointer against nullptr"
     (errorIds c23 "int *p; _Static_assert(sizeof(p == nullptr) == sizeof(int), \"\");") [],
   checkEq "nullptr ordered"
     (errorIds c23 "_Static_assert(sizeof(nullptr < nullptr), \"\");") ["expr.type"],
   checkEq "nullptr against 1"
     (errorIds c23 "_Static_assert(sizeof(nullptr == 1), \"\");") ["expr.type"]]

def gnu17 : Dialect := { std := .c17, gnu := true }

/-- GCC's `__int128`: its rank, conversions, and the type of a decimal
constant that fits only `unsigned long long`. -/
def int128 : List TestCase :=
  [checkEq "int128 rank above long long" (decide (IntKind.int128.rank > IntKind.llong.rank)) true,
   checkEq "int128 size" (t.intLayout .int128) ⟨16, 16⟩,
   checkEq "uint128 is unsigned" (t.isSigned .uint128) false,
   checkEq "common int128 ullong" (commonIntKind t .int128 .ullong) .int128,
   checkEq "common uint128 int128" (commonIntKind t .uint128 .int128) .uint128,
   checkEq "common llong uint128" (commonIntKind t .llong .uint128) .uint128,
   checkEq "promote int128" (promoteKind t .int128) .int128,
   checkEq "wrap -1 to uint128" (wrapTo t .uint128 (-1)) (2 ^ 128 - 1),
   checkEq "wrap 2^127 to int128" (wrapTo t .int128 (2 ^ 127)) (-(2 ^ 127)),
   checkEq "int128 is in IntKind.all" (IntKind.all.contains .int128 && IntKind.all.contains .uint128) true,
   checkEq "a decimal constant that fits only unsigned long long is __int128"
     (errorIds gnu17 "_Static_assert(_Generic(9223372036854775808, __int128: 1, default: 0), \"\");") [],
   checkEq "and its value is kept"
     (errorIds gnu17 "_Static_assert(9223372036854775808 - 1 == 0x7fffffffffffffff, \"\");") [],
   checkEq "__SIZEOF_INT128__ is 16"
     (errorIds gnu17 "_Static_assert(sizeof(__int128) == 16 && _Alignof(unsigned __int128) == 16, \"\");") []]

def c17 : Dialect := { std := .c17, gnu := false }

/-- Fixes from the second review of milestone 3, each checked against GCC as
a black box. -/
def review2 : List TestCase :=
  [checkEq "L'\\xffffffff' is -1"
     (errorIds c17 "_Static_assert(L'\\xffffffff' == -1 && u'\\xffff' == 0xffff && '\\xff' == -1, \"\");") [],
   checkEq "'\\x100' is out of range"
     (errorIds gnu17 "_Static_assert('\\x100', \"\");") ["const.escape-out-of-range"],
   checkEq "'a\\x100' is out of range"
     (errorIds gnu17 "_Static_assert('a\\x100', \"\");") ["const.escape-out-of-range"],
   checkEq "__builtin_constant_p of a string literal is 1"
     (errorIds gnu17 "int a[__builtin_constant_p(\"str\") ? 3 : 2]; _Static_assert(sizeof a == 12, \"\");") [],
   checkEq "void * against a function pointer in ISO C"
     (errorIds c17 "int (*f)(void); void *p; _Static_assert(sizeof(f == p), \"\");") ["conv.incompatible-pointer"],
   checkEq "void * against a function pointer in GNU C"
     (errorIds gnu17 "int (*f)(void); void *p; _Static_assert(sizeof(f == p) + sizeof(1 ? f : p), \"\");") [],
   checkEq "a null pointer constant against a function pointer"
     (errorIds c17 "int (*f)(void); _Static_assert(sizeof(f == (void *)0) + sizeof(1 ? f : (void *)0), \"\");") [],
   checkEq "void * against an object pointer"
     (errorIds c17 "int *q; void *p; _Static_assert(sizeof(q == p) + sizeof(1 ? q : p), \"\");") [],
   checkEq "a conflicting section is ignored with a warning"
     (warningIds gnu17 "int x __attribute__((section(\".a\"))); extern int x __attribute__((section(\".b\")));")
     ["attr.section-conflict"],
   -- GCC ignores these attributes on a parameter with a warning (#140),
   -- in a prototype and on a K&R parameter; `noreturn` not on a function
   -- pointer, which it may describe, and `unused` and `mode` are honoured.
   checkEq "attributes ignored on parameters are warned about"
     (warningIds gnu17 ("void g(void) {}\n" ++
       "void h(int a __attribute__((weak)), int b __attribute__((alias(\"g\"))), " ++
       "int c __attribute__((visibility(\"hidden\"))), __attribute__((used)) int d, " ++
       "int e __attribute__((tls_model(\"initial-exec\"))), int f __attribute__((noreturn)), " ++
       "int __attribute__((always_inline)), int h __attribute__((noinline, gnu_inline)), " ++
       "void (*cb)(void) __attribute__((noreturn)), int u __attribute__((unused, mode(DI))));\n" ++
       "void k(x) int x __attribute__((used)); { (void)x; }"))
     ["attr.ignored", "attr.ignored", "attr.ignored", "attr.ignored", "attr.ignored", "attr.ignored",
      "attr.ignored", "attr.ignored", "attr.ignored", "attr.ignored"],
   -- A C23 section attribute after the type specifiers appertains to the
   -- type: ignored with a warning, as GCC does (#140 review).
   checkEq "a C23 section on the type is ignored, on a typedef and on an object"
     (warningIds { std := .c23, gnu := true } "typedef int [[gnu::section(\".x\")]] T;\nint [[gnu::section(\".y\")]] v;\nT t;")
     ["attr.ignored", "attr.ignored"],
   checkEq "a C23 section on the type gives the object none"
     (objectSymbols { std := .c23, gnu := true } "int [[gnu::section(\".y\")]] v; int [[gnu::section(\".z\")]] w [[gnu::section(\".w\")]];")
     [("v", "v", none), ("w", "w", some ".w")],
   checkEq "a section on a typedef is an error"
     (errorIds gnu17 "typedef int T __attribute__((section(\".x\")));\n__attribute__((section(\".y\"))) typedef void F(void);\nT t;")
     ["attr.section-not-allowed", "attr.section-not-allowed"],
   checkEq "the first section is kept"
     (objectSymbols gnu17 "int x __attribute__((section(\".a\"))); extern int x __attribute__((section(\".b\")));")
     [("x", "x", some ".a")],
   checkEq "a conflicting assembler name is ignored with a warning, even after one equal to the C name"
     (warningIds gnu17 "int y asm(\"y\"); extern int y asm(\"z\"); void f(void) asm(\"f\"); void f(void) asm(\"g\");")
     ["decl.asm-label-conflict", "decl.asm-label-conflict"],
   checkEq "the first assembler name is kept"
     (objectSymbols gnu17 "int y asm(\"y\"); extern int y asm(\"z\");") [("y", "y", none)],
   checkEq "a weak declaration of another name and type with the symbol makes it weak"
     (functionSymbols gnu17 "extern int f(int); extern long g(long) __asm__(\"f\") __attribute__((weak)); long h(void) { return g(1); }")
     [("f", "f", true), ("h", "h", false)],
   checkEq "a label after a declaration without one is no conflict"
     (warningIds gnu17 "extern int y; extern int y asm(\"z\");") [],
   checkEq "typeof_unqual of an array of const removes the element qualifiers"
     (errorIds c23 "const int a[2]; typeof_unqual(a) b; _Static_assert(_Generic(&b, int (*)[2]: 1, default: 0), \"\");") [],
   checkEq "typeof_unqual of an array type name"
     (errorIds c23 "typedef const int A[2]; typeof_unqual(A) b; _Static_assert(_Generic(&b, int (*)[2]: 1, default: 0), \"\");") []]

/-- Type identity is total (#9): these reduce by `decide`, which a
`partial` definition would not. -/
example : CType.same (.pointer (.mk (.int .int) {} (some "T"))) (.pointer (.ofType (.int .int))) = true := by decide
example : CType.same (.pointer (.mk (.int .int) { const := true } none)) (.pointer (.ofType (.int .int))) = false := by decide
example : CType.same (.function (.mk (.ofType .void) [.ofType (.int .int)] false true))
    (.function (.mk (.ofType .void) [.ofType (.int .int), .ofType (.int .int)] false true)) = false := by decide
example : CType.same (.function (.mk (.ofType .void) [.ofType (.int .long)] true true))
    (.function (.mk (.ofType .void) [.mk (.int .long) {} (some "L")] true true)) = true := by decide

def sameCases : List TestCase :=
  let i := QualType.ofType (.int .int)
  let f (ps : List QualType) := CType.function (.mk (.ofType .void) ps false true)
  [checkEq "same ignores typedef names" (CType.same (.pointer (i.withWritten (some "T"))) (.pointer i)) true,
   checkEq "same compares qualifiers" (CType.same (.pointer (i.withQuals { volatile := true })) (.pointer i)) false,
   checkEq "same compares parameter counts" (CType.same (f [i]) (f [i, i])) false,
   checkEq "same compares parameters" (CType.same (f [i]) (f [.ofType (.int .long)])) false,
   checkEq "same equal parameter lists" (CType.same (f [i, i]) (f [i, i])) true,
   checkEq "same prototyped" (CType.same (f []) (.function (.mk (.ofType .void) [] false false))) false]

/-- The program `text` elaborates to, in GNU C17. -/
def progOf (text : String) : Program :=
  let (tu, _) := parseText gnu17 "t.c" text
  (elaborate { dialect := gnu17 } {} tu).1

/-- Each C identifier is its own entity when `__asm__` labels make several
share a symbol (#153, decision 39): the entry of the symbol, and the other
names apart, each with its own `inline`, `_Noreturn` and attributes. -/
def asmNames : List TestCase :=
  let fnInfo (p : Program) := (p.functions.toList.map fun f => (f.name, f.symbol, f.isInline, f.noreturn),
    p.sharedFunctions.toList.map fun f => (f.name, f.symbol, f.isInline, f.noreturn))
  let weakOf (p : Program) := (p.globals.toList.map fun g => (g.name, g.attrs.weak, g.ownAttrs.map (·.weak)),
    p.sharedGlobals.toList.map fun g => (g.name, g.attrs.weak))
  [checkEq "a declaration with another name's symbol keeps its own inline"
     (fnInfo (progOf "int g(void) __asm__(\"f\"); inline int f(void) { return 1; } int main(void) { return g(); }"))
     ([("f", "f", true, false), ("main", "main", false, false)], [("g", "f", false, false)]),
   checkEq "_Noreturn on a name whose symbol another defines is kept"
     (fnInfo (progOf "int main(void) __asm__(\"foo\"); _Noreturn int main(void); int foo(void) { return 0; }"))
     ([("foo", "foo", false, false)], [("main", "foo", false, true)]),
   checkEq "_Noreturn on a name whose symbol another declared first is kept"
     (fnInfo (progOf "int other(void) __asm__(\"f\"); _Noreturn int f(void);"))
     ([("other", "f", false, false)], [("f", "f", false, true)]),
   checkEq "a weak declaration of another name, not referenced, leaves the definition strong"
     (weakOf (progOf "extern int wx __asm__(\"x\") __attribute__((weak)); int x = 1; unsigned long s = sizeof wx;"))
     ([("x", false, none), ("s", false, none)], [("wx", true)]),
   checkEq "a weak declaration of another name, referenced, makes the definition weak"
     (weakOf (progOf "extern int wx __asm__(\"x\") __attribute__((weak)); int x = 1; int *p = &wx;"))
     ([("x", true, some false), ("p", false, none)], [("wx", true)]),
   checkEq "an undefined symbol is weak when a referenced name is"
     (functionSymbols gnu17 "int g(void) __asm__(\"f\") __attribute__((weak)); int f(void); int h(void) { return f(); }")
     [("g", "f", false), ("h", "h", false)],
   checkEq "a section of another name does not apply to the definition"
     (objectSymbols gnu17 "extern int sz __asm__(\"z\") __attribute__((section(\"s\"))); int z = 3; int *p = &sz;")
     [("z", "z", none), ("p", "p", none)],
   check "a call through another name of the symbol records that name"
     ((((progOf "int g(void) __asm__(\"f\"); inline int f(void) { return 1; } int h(void) { return g() + f(); }").functions.find?
        (·.name == "h")).bind (·.body)).any fun b =>
        Stmt.namesGlobal (fun _ => true) b.body &&
        (foldS (fun acc (e : Ast.Expr) => match e.node with
          | .var (.global s n) => acc.push (s, n)
          | _ => acc) (fun acc _ => acc) #[] b.body) == #[("f", some "g"), ("f", none)]),
   check "the checker accepts a reference through another name, of that name's type"
     ((Check.checkWellTyped Target.x86_64_linux
        (progOf "struct A { int a; }; struct B { int b; }; int fa(struct A *) __asm__(\"gb\"); int gb(struct B *p) { return p->b; } int u(struct A *a) { return fa(a); }")).toOption.isSome),
   check "the checker rejects a reference through a name that is not another name of the symbol"
     (let p := progOf "int g(void) __asm__(\"f\"); int f(void) { return 1; } int h(void) { return g(); }"
      let ren : Ast.Expr → Ast.Expr := fun e => match e with
        | .mk (.var (.global s (some _))) t c l => .mk (.var (.global s (some "zz"))) t c l
        | e => e
      let rec rw : Ast.Expr → Ast.Expr
        | .mk (.conv k x a b _) t c l => .mk (.conv k (rw x) a b []) t c l
        | .mk (.call fn args ft g) t c l => .mk (.call (rw fn) args ft g) t c l
        | e => ren e
      let fixS : Ast.Stmt → Ast.Stmt
        | .block ls ss => .block ls (ss.map fun | .ret (some e) => .ret (some (rw e)) | s => s)
        | s => s
      let p' := { p with functions := p.functions.map fun f =>
        { f with body := f.body.map fun b => { b with body := fixS b.body } } }
      (Check.checkWellTyped Target.x86_64_linux p).toOption.isSome &&
        (Check.checkWellTyped Target.x86_64_linux p').toOption.isNone),
   checkEq "a weak name read in a called always_inline function makes the definition weak"
     (weakOf (progOf "extern int wx __asm__(\"x\") __attribute__((weak)); int x = 1; inline __attribute__((always_inline)) int f(void) { return wx; } int h(void) { return f(); }")).1.head?
     (some ("x", true, some false)),
   checkEq "a weak name read in an always_inline function not called leaves the definition strong"
     (weakOf (progOf "extern int wx __asm__(\"x\") __attribute__((weak)); int x = 1; inline __attribute__((always_inline)) int f(void) { return wx; }")).1.head?
     (some ("x", false, none)),
   check "the checker rejects another name without an entry, that defines the symbol, or named as an entry"
     (let src := "extern long y __asm__(\"x\"); long x = 1; int g(void) __asm__(\"f\"); int f(void) { return 1; } int h(void) { return g() + (int)y; }"
      let p := progOf src
      let ok (q : Program) := (Check.checkWellTyped Target.x86_64_linux q).toOption.isSome
      let p2 := progOf "extern long y __asm__(\"x\"); long x = 1;"
      let noOwnerG := { p2 with globals := p2.globals.map fun g => { g with symbol := "x2" } }
      let defG := { p with sharedGlobals := p.sharedGlobals.map fun g => { g with status := .definition } }
      let defF := { p with sharedFunctions := p.sharedFunctions.map fun f => { f with definition := .external } }
      let clash := { p with sharedFunctions := p.sharedFunctions.map fun f => { f with name := "h" } }
      let clashG := { p with sharedGlobals := p.sharedGlobals.map fun g => { g with name := "f" } }
      ok p && ok p2 && !ok noOwnerG && !ok defG && !ok defF && !ok clash && !ok clashG),
   check "the other names survive the JSON round trip"
     ((JsonCodec.roundTrip (progOf "int g(void) __asm__(\"f\") __attribute__((weak)); inline int f(void) { return 1; } int h(void) { return g(); }")).toOption.isSome)]

/-! ## Kept conditions (#367) -/

/-- The typed scalar of the object `n` of `text`. -/
def typedScalar (text n : String) : Option Ast.Expr :=
  match ((progOf text).globals.find? (·.name == n)).bind (·.init) with
  | some { typed := .scalar e, .. } => some e
  | _ => none

/-- The global symbols an expression names, in order. -/
def namedSyms (e : Ast.Expr) : Array String :=
  Ast.foldE (fun a x => match x.node with
    | .var (.global s _) => a.push s
    | _ => a) (fun a _ => a) #[] e

/-- A conditional with a constant condition in a static initialiser keeps
its condition: a pointer one as the pointer constant (`&f`, `(F)1`), at
file and block scope; an arithmetic one as 1 or 0. One whose address only
a later declaration makes an undefined weak one is kept as 1, the truth
it had where the initialiser was, so that the checker accepts the program
(`Elab.foldWeakInit`). -/
def keptConditions : List TestCase :=
  let fp := "typedef void (*F)(void); void f(void) {} int obj; "
  let condOf (e : Option Ast.Expr) : Option Ast.Expr := e.bind fun e => match e.node with
    | .cond c _ _ => some c
    | _ => none
  [checkEq "&f ? f : 0 keeps &f"
     ((condOf (typedScalar (fp ++ "F p = &f ? f : 0;") "p")).map fun c => (c.node matches .addrOf .., namedSyms c))
     (some (true, #["f"])),
   checkEq "(F)&obj ? 0 : f keeps (F)&obj"
     ((condOf (typedScalar (fp ++ "F p = (F)&obj ? 0 : f;") "p")).map namedSyms) (some #["obj"]),
   checkEq "(F)1 ? f : 0 keeps (F)1"
     ((condOf (typedScalar (fp ++ "F p = (F)1 ? f : 0;") "p")).map fun c => match c.node with
       | .conv .intToPointer (.mk (.intConst 1) ..) .. => true
       | _ => false) (some true),
   checkEq "a block-scope static keeps its condition"
     ((condOf (typedScalar (fp ++ "F g(void) { static F b = (void *)f ? f : 0; return b; }") "b")).map namedSyms)
     (some #["f"]),
   -- (Its truth is computed from its operands' evaluations, which the
   -- fold shares, #396.)
   checkEq "a condition under a conversion and arithmetic keeps its own condition"
     ((condOf (typedScalar (fp ++ "int *p = (char *)(&obj ? &obj : 0) + 1 ? &obj : 0;") "p")).map fun c =>
       match c.node with
       | .ptrAdd (.mk (.conv .pointerToPointer (.mk (.cond (.mk (.addrOf _) ..) _ _) ..) ..) ..) .. => true
       | _ => false) (some true),
   checkEq "a condition that leaves its object through a char * conversion is not constant"
     (errorIds c17 "int a[2], obj; int *p = ((char *)(a + 2) + 1 ? &obj : 0) ? &obj : 0;")
     ["init.not-constant"],
   checkEq "an arithmetic condition is its value"
     ((condOf (typedScalar (fp ++ "int *p = !f ? 0 : &obj;") "p")).map (·.node matches .intConst 0))
     (some true),
   check "a condition only a later declaration makes weak is kept as 1, and checks"
     (let p := progOf "int x; extern int g; int *p = &g ? &x : 0; extern int g __attribute__((weak));"
      let c := match (p.globals.find? (·.name == "p")).bind (·.init) with
        | some { typed := .scalar (.mk (.cond c _ _) ..), flat, .. } => some (c.node, flat)
        | _ => none
      (match c with
       | some (.intConst 1, #[.addr "x" 0]) => true
       | _ => false) && (Check.checkWellTyped Target.x86_64_linux p).toOption.isSome)]

/-! ## Folded round trips record the source's conversions (#451) -/

/-- The `replaced` record of every conversion of an expression that has
one, outermost first. -/
def replacedOf (e : Ast.Expr) : Array (ConvKind × List ConvKind) :=
  Ast.foldE (fun a x => match x.node with
    | .conv k _ _ _ rp => if rp.isEmpty then a else a.push (k, rp)
    | _ => a) (fun a _ => a) #[] e

/-- The flattened initialiser of the object `n` of `p`. -/
def flatOf (p : Program) (n : String) : Option (Array DataItem) :=
  ((p.globals.find? (·.name == n)).bind (·.init)).map (·.flat)

/-- `p` with the outermost conversion of the scalar initialiser of `n`
recording `rp` (and, with `k`, of that kind). -/
def withReplaced (p : Program) (n : String) (rp : List ConvKind) : Program :=
  let mark : Ast.Expr → Ast.Expr
    | .mk (.conv k x c f _) T cat loc => .mk (.conv k x c f rp) T cat loc
    | e => e
  { p with globals := p.globals.map fun g =>
      if g.name != n then g else
      { g with init := g.init.map fun gi => match gi.typed with
          | .scalar e => { gi with typed := .scalar (mark e) }
          | _ => gi } }

/-- Whether the checker accepts `p` (on x86-64). -/
def checks (p : Program) : Bool := (Check.checkWellTyped Target.x86_64_linux p).toOption.isSome

/-- An address converted to an integer and back in a static initialiser
is folded to a pointer constant, a `pointerToPointer` conversion that
records the source's conversions it replaces (`replaced`), in source
order; the flattened value is that of the address. The checker accepts
the record only on a `pointerToPointer` conversion in a static
initialiser, and only of the form `pointerToInt`, integer conversions,
`intToPointer`. -/
def replacedConversions : List TestCase :=
  let pre := "typedef int (*F)(int); static int impl(int x) { return x + 1; } int obj; int g; int a[4]; "
  let pi : List ConvKind := [.pointerToInt, .intToPointer]
  let rec1 (src n : String) := (typedScalar (pre ++ src) n).map replacedOf
  let top (src n : String) : Option (ConvKind × List ConvKind) := (typedScalar (pre ++ src) n).bind fun e =>
    match e.node with
    | .conv k _ _ _ rp => some (k, rp)
    | _ => none
  [checkEq "(F)(unsigned long)impl records pointerToInt, intToPointer"
     (top "static F p = (F)(unsigned long)impl;" "p") (some (.pointerToPointer, pi)),
   checkEq "(void *)(unsigned long)impl records pointerToInt, intToPointer"
     (top "static void *q = (void *)(unsigned long)impl;" "q") (some (.pointerToPointer, pi)),
   checkEq "(F)(unsigned long)&obj records pointerToInt, intToPointer"
     (top "static F r = (F)(unsigned long)&obj;" "r") (some (.pointerToPointer, pi)),
   checkEq "the operand is the address, as written"
     ((typedScalar (pre ++ "static F p = (F)(unsigned long)impl;") "p").map fun e => match e.node with
       | .conv .pointerToPointer (.mk (.conv .functionDecay (.mk (.var (.global "impl" _)) ..) _ _ []) ..) true false _ => true
       | _ => false) (some true),
   checkEq "the flattened values are unchanged"
     (let p := progOf (pre ++ "static F p = (F)(unsigned long)impl; static void *q = (void *)(unsigned long)impl; static F r = (F)(unsigned long)&obj;")
      (flatOf p "p", flatOf p "q", flatOf p "r"))
     (some #[.addr "impl" 0], some #[.addr "impl" 0], some #[.addr "obj" 0]),
   check "the checker accepts the reproducers"
     (checks (progOf (pre ++ "static F p = (F)(unsigned long)impl; static void *q = (void *)(unsigned long)impl; static F r = (F)(unsigned long)&obj;"))),
   checkEq "conversions between integers on the way are listed"
     (top "static int *t = (int *)(long)(unsigned long)&obj;" "t") (some (.pointerToPointer, [.pointerToInt, .cast, .intToPointer])),
   checkEq "an operand of arithmetic converted on the way"
     (top "static int *x = (int *)((long)&g + 1UL - 1);" "x") (some (.pointerToPointer, [.pointerToInt, .usualArith, .intToPointer])),
   -- (The folded address at an offset: `(char *)a + 4`, the conversion to
   -- `char *` and the addition synthesised, without a record.)
   -- (The trail is that of the address whose term survives, not of one
   -- multiplied by 0 or cancelled out, Codex review of #451.)
   checkEq "a term multiplied by 0 gives no conversions to the record"
     (top "static int *z = (int *)(0UL * (unsigned long)(long)&g + (unsigned long)&g);" "z")
     (some (.pointerToPointer, pi)),
   checkEq "a cancelled term gives no conversions to the record"
     (top "static int *z = (int *)((long)(unsigned long)&g - (long)&g + (unsigned long)(long)&obj);" "z")
     (some (.pointerToPointer, [.pointerToInt, .cast, .intToPointer])),
   checkEq "(int *)((long)a + 4): the outer conversion records the round trip"
     (rec1 "static int *s = (int *)((long)a + 4);" "s") (some #[(.pointerToPointer, pi)]),
   checkEq "(int *)((long)a + 4) is a + 4 bytes"
     (flatOf (progOf (pre ++ "static int *s = (int *)((long)a + 4);")) "s") (some #[.addr "a" 4]),
   checkEq "a kept condition inside the round trip"
     ((typedScalar (pre ++ "static int *u = (int *)(long)(&g ? &g : 0);") "u").map fun e => match e.node with
       | .conv .pointerToPointer (.mk (.cond (.mk (.addrOf _) ..) _ _) ..) _ _ rp => rp == pi
       | _ => false) (some true),
   checkEq "a round trip in the condition of a round trip's condition: one record each"
     (rec1 "static int *v = ((int *)(long)((int *)(long)&g ? &g : 0) ? &g : 0);" "v")
     (some #[(.pointerToPointer, pi), (.pointerToPointer, pi)]),
   checkEq "a round trip in a conditional's selected arm and condition"
     (rec1 "static int *w = (int *)(long)&g ? (int *)(long)&g : 0;" "w")
     (some #[(.pointerToPointer, pi), (.pointerToPointer, pi)]),
   check "the nested forms check"
     (checks (progOf (pre ++ "static int *u = (int *)(long)(&g ? &g : 0); static int *v = ((int *)(long)((int *)(long)&g ? &g : 0) ? &g : 0); static int *w = (int *)(long)&g ? (int *)(long)&g : 0; static int *s = (int *)((long)a + 4);"))),
   checkEq "an integer object holding a round trip"
     (rec1 "static long n = (long)(int *)(long)&g;" "n") (some #[(.pointerToPointer, pi)]),
   checkEq "a conversion the source wrote records nothing"
     (rec1 "static F p = (F)impl; static int *s = (int *)&obj;" "s") (some #[]),
   check "the record survives the JSON round trip"
     (let p := progOf (pre ++ "static F p = (F)(unsigned long)impl;")
      (JsonCodec.encodeString p).contains "\"replaced\"" && (JsonCodec.roundTrip p).toOption.isSome &&
      match JsonCodec.decodeString (JsonCodec.encodeString p) with
      | .ok p' => (p'.globals.find? (·.name == "p")).bind (·.init) |>.any fun gi => match gi.typed with
        | .scalar e => replacedOf e == #[(.pointerToPointer, pi)]
        | _ => false
      | .error _ => false),
   check "the checker refuses a record of another form"
     (let p := progOf (pre ++ "static F p = (F)(unsigned long)impl;")
      checks p && !checks (withReplaced p "p" [.intToPointer]) && !checks (withReplaced p "p" [.pointerToInt]) &&
        !checks (withReplaced p "p" [.pointerToInt, .toBool, .intToPointer]) &&
        checks (withReplaced p "p" [.pointerToInt, .assign, .intToPointer])),
   check "the checker refuses a record on a conversion of another kind"
     (let p := progOf (pre ++ "static long n = (long)&g;")
      checks p && !checks (withReplaced p "n" pi)),
   check "the decoder refuses an empty record"
     (let j := JsonCodec.encodeString (progOf (pre ++ "static void *s = (void *)&obj;"))
      let bad := j.replace "\"convKind\":\"pointerToPointer\"" "\"convKind\":\"pointerToPointer\",\"replaced\":[]"
      bad != j && (JsonCodec.decodeString j).toOption.isSome && (JsonCodec.decodeString bad).toOption.isNone),
   check "the checker refuses a record on a transparent union argument"
     (let p := progOf "typedef union { int *ip; long *lp; } U __attribute__((transparent_union)); void take(U u); int g; void f(void) { take(&g); }"
      let j := JsonCodec.encodeString p
      let bad := j.replace "\"convKind\":\"toTransparentUnion\"" "\"convKind\":\"toTransparentUnion\",\"replaced\":[\"pointerToInt\",\"intToPointer\"]"
      checks p && bad != j && match JsonCodec.decodeString bad with
        | .ok p' => !checks p'
        | .error _ => false),
   check "the checker refuses a record outside a static initialiser"
     (let p := progOf (pre ++ "int *f(void) { return (int *)&obj; }")
      let mark (fb : FunctionBody) : FunctionBody := match fb.body with
        | .block ls #[.ret (some (.mk (.conv k x c f _) T cat loc))] =>
          { fb with body := .block ls #[.ret (some (.mk (.conv k x c f pi) T cat loc))] }
        | _ => fb
      let p' := { p with functions := p.functions.map fun fn =>
        if fn.name == "f" then { fn with body := fn.body.map mark } else fn }
      checks p && p' != p && !checks p')]

/-- A libc builtin whose C name a local object hides calls the C
library's function by its symbol, not the hidden function of that name
(#363 review: GCC 14 calls `strlen`, not `mystrlen`). -/
def hiddenBuiltinName : List TestCase :=
  [checkEq "a builtin call whose name a local hides is to the C library's function"
     (functionSymbols gnu17 ("typedef __SIZE_TYPE__ size_t;\n" ++
       "static size_t strlen(const char *s) __asm__(\"mystrlen\");\n" ++
       "static size_t strlen(const char *s) { (void)s; return 97; }\n" ++
       "int f(const char *p) { int strlen = 0; return (int)__builtin_strlen(p) + strlen; }\n"))
     [("f", "f", false), ("strlen", "strlen", false)]]

/-- `linkKeyIdx?` finds what a search of every index finds (#551): the keys
of indices below and at the size, and strings that are not keys. -/
def linkKeyIndices : List TestCase :=
  let search (f : Bool) (size : Nat) (k : String) : Option Nat :=
    (List.range size).find? (linkKey f · == k)
  let keys : List String := (List.range 25).flatMap (fun i => [linkKey true i, linkKey false i]) ++
    ["\x00f", "\x00g", "\x00f007", "\x00f1_0", "\x00f+1", "\x00h3", "f3", "", "main"]
  [check "every key and non-key, at sizes 0 to 21"
     ((List.range 22).all fun size => [true, false].all fun f =>
       keys.all fun k => linkKeyIdx? f size k == search f size k),
   checkEq "the key of index 20" (linkKeyIdx? true 21 (linkKey true 20)) (some 20),
   checkEq "a key at the size" (linkKeyIdx? true 20 (linkKey true 20)) none,
   checkEq "an object's key is no function's" (linkKeyIdx? true 21 (linkKey false 3)) none]

def suites : List (String × List TestCase) :=
  [("integer constant types", intTyping), ("float literals", floats), ("float literals from source", sourceLiterals),
   ("integer conversions", wrapping),
   ("nullptr comparisons", nullptrs), ("__int128", int128), ("__int128 on aarch64", int128Aarch64),
   ("second review of milestone 3", review2), ("type identity", sameCases),
   ("scoped bindings", scopedMaps), ("names that share a symbol", asmNames),
   ("kept conditions", keptConditions), ("folded round trips record the source's conversions", replacedConversions),
   ("a libc builtin whose name a local hides", hiddenBuiltinName),
   ("the index of a key", linkKeyIndices)]

end LeanCFrontendTests.ElabTests
