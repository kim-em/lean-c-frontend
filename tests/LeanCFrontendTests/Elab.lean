/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests for literal typing, float rounding and constant evaluation. -/

namespace LeanCFrontendTests.ElabTests

open LeanCFrontend LeanCFrontend.Elab LeanCFrontend.Syntax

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

def r64 (hex : Bool) (m : Nat) (e : Int) : Nat := (Float.roundLiteral Float.binary64 hex m e).bits
def r32 (hex : Bool) (m : Nat) (e : Int) : Nat := (Float.roundLiteral Float.binary32 hex m e).bits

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
   checkEq "decode 2.75 truncates to 2"
     ((Float.decode Float.binary64 0x4006000000000000).map (·.trunc)) (some 2),
   checkEq "decode -0.5 truncates to 0"
     ((Float.decode Float.binary64 0xBFE0000000000000).map (·.trunc)) (some 0)]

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

/-! ## `__int128` -/

/-- Elaborate `src` (already preprocessed) for target `tg`: the static data
of each defined object, by name, and the diagnostics' identifiers. -/
def elabData (src : String) (tg : Target := t) : List (String × Array Ast.DataItem) × List String :=
  let opts : Options := { target := tg }
  let (tu, pds) := Syntax.parseText opts.dialect "unit.c" src
  let (p, ds) := elaborate opts {} tu
  (p.globals.toList.filterMap fun g => g.init.map fun i => (g.name, i.flat),
   (pds ++ ds).toList.map (·.id))

/-- The compatible types of the enumerations defined in `src`. -/
def enumKinds (src : String) : List IntKind :=
  let opts : Options := { target := t }
  let (tu, _) := Syntax.parseText opts.dialect "unit.c" src
  ((elaborate opts {} tu).1.enums.toList.map (·.compatible))

/-- The flat data of object `n`. -/
def dataOf (src : String) (n : String) (tg : Target := t) : Option (Array Ast.DataItem) :=
  ((elabData src tg).1.lookup n)

def i128 : List TestCase :=
  let u := 2 ^ 128
  [checkEq "int128 width" (t.intWidth .int128) 128,
   checkEq "int128 layout" (t.intLayout .int128) ⟨16, 16⟩,
   checkEq "uint128 layout on aarch64" (Target.aarch64_linux.intLayout .uint128) ⟨16, 16⟩,
   checkEq "int128 max" (t.intMax .int128) (2 ^ 127 - 1),
   checkEq "int128 min" (t.intMin .int128) (-(2 ^ 127 : Nat)),
   checkEq "uint128 max" (t.intMax .uint128) (u - 1),
   check "int128 signed, uint128 unsigned" (t.isSigned .int128 && !t.isSigned .uint128),
   check "rank above long long" (IntKind.llong.rank < IntKind.int128.rank &&
     IntKind.int128.rank == IntKind.uint128.rank),
   checkEq "int128 does not promote" (promoteKind t .int128) .int128,
   checkEq "common int128 ullong" (commonIntKind t .int128 .ullong) .int128,
   checkEq "common ulong int128" (commonIntKind t .ulong .int128) .int128,
   checkEq "common uint128 int128" (commonIntKind t .int128 .uint128) .uint128,
   checkEq "common uint128 llong" (commonIntKind t .llong .uint128) .uint128,
   checkEq "toUnsigned int128" IntKind.int128.toUnsigned .uint128,
   checkEq "wrap 2^127 to int128" (wrapTo t .int128 (2 ^ 127)) (-(2 ^ 127 : Nat)),
   checkEq "wrap -1 to uint128" (wrapTo t .uint128 (-1)) (u - 1),
   checkEq "wrap 2^128 to uint128" (wrapTo t .uint128 u) 0,
   checkEq "wrap 2^64 to ullong" (wrapTo t .ullong (2 ^ 64 + 5)) 5,
   check "2^64 fits int128" (fitsIn t .int128 (2 ^ 64)),
   check "2^127 does not fit int128" (!fitsIn t .int128 (2 ^ 127)),
   check "-2^127 fits int128" (fitsIn t .int128 (-(2 ^ 127 : Nat))),
   checkEq "signed 128-bit overflow folds and is reported"
     ((normArith (.signed 128) (2 ^ 127)).run false).toOption (some (-(2 ^ 127 : Nat), true)),
   checkEq "unsigned 128-bit wraps silently"
     ((normArith (.unsigned 128) (-1)).run false).toOption (some (u - 1, false)),
   checkEq "decimal 2^63 is decimalUnsigned (typed __int128)"
     (intConstType t (lit (2 ^ 63))) .decimalUnsigned,
   checkEq "2^64 has no type" (intConstType t (lit (2 ^ 64))) .tooLarge,
   -- Folded static data at the boundaries.
   checkEq "u128 max" (dataOf "unsigned __int128 x = ~(unsigned __int128)0;" "x")
     (some #[.int 16 (u - 1)]),
   checkEq "i128 min" (dataOf "__int128 x = -(__int128)(~(unsigned __int128)0 >> 1) - 1;" "x")
     (some #[.int 16 (2 ^ 127)]),
   checkEq "carry into bit 64"
     (dataOf "unsigned __int128 x = (unsigned __int128)0xffffffffffffffffULL + 1;" "x")
     (some #[.int 16 (2 ^ 64)]),
   checkEq "64x64 product" (dataOf
       "unsigned __int128 x = (unsigned __int128)0xffffffffffffffffULL * 0xffffffffffffffffULL;" "x")
     (some #[.int 16 ((2 ^ 64 - 1) * (2 ^ 64 - 1))]),
   checkEq "decimal constant beyond long long is __int128"
     (dataOf "int x = _Generic(9223372036854775808, __int128: 1, default: 2);" "x")
     (some #[.int 4 1]),
   checkEq "-9223372036854775808 is negative"
     (dataOf "int x = -9223372036854775808 < 0;" "x") (some #[.int 4 1]),
   checkEq "shift by 127" (dataOf "__int128 x = -((__int128)1 << 100) >> 127;" "x")
     (some #[.int 16 (u - 1)]),
   checkEq "truncation to long long"
     (dataOf "long long x = (long long)((unsigned __int128)1 << 64 | 9);" "x") (some #[.int 8 9]),
   checkEq "u128 max to float overflows to infinity"
     (dataOf "float x = ~(unsigned __int128)0;" "x") (some #[.float32 0x7f800000]),
   checkEq "2^100 to double" (dataOf "double x = (__int128)1 << 100;" "x")
     (some #[.float64 0x4630000000000000]),
   checkEq "double to __int128" (dataOf "__int128 x = -0x1p100;" "x")
     (some #[.int 16 (u - 2 ^ 100)]),
   checkEq "mode(TI)" (dataOf "typedef int ti __attribute__((mode(TI))); ti x = -2;" "x")
     (some #[.int 16 (u - 2)]),
   checkEq "int128 bit-field" (dataOf "struct { __int128 a : 70; } x = { -1 };" "x")
     (some ((Array.replicate 8 (Ast.DataItem.int 1 255)).push (.int 1 0x3f) ++ #[.zeros 7])),
   checkEq "128-bit enumerators" (dataOf
       "enum e { A = (unsigned __int128)1 << 100, B }; enum e x = B; int s = sizeof(enum e);" "x")
     (some #[.int 16 (2 ^ 100 + 1)]),
   checkEq "signed overflow warns"
     ((elabData "__int128 x = (__int128)(~(unsigned __int128)0 >> 1) + 1;").2)
     ["const.overflow"],
   checkEq "a shift by 128 is not constant"
     ((elabData "_Static_assert(((unsigned __int128)1 << 128) == 0, \"\");").2)
     ["const.not-constant"],
   checkEq "overflow past __int128 in an enumeration"
     ((elabData "enum { A = ~(unsigned __int128)0, B };").2.contains "enum.overflow") true,
   -- GCC 13 and later reject this (GCC 11 accepts it with a warning).
   checkEq "no type holds -1 and the largest unsigned __int128"
     ((elabData "enum { A = -1, B = ~(unsigned __int128)0 };").2.contains
       "enum.value-out-of-range") true,
   checkEq "128-bit enumeration types" (enumKinds
       "enum a { A = (__int128)1 << 70 }; enum b { B = -((__int128)1 << 70) };
        enum c { C = 0xffffffffffffffff, D }; enum d { E = -1, F = 0x7fffffffffffffff + (__int128)1 };")
     [.uint128, .int128, .uint128, .int128],
   checkEq "same on aarch64"
     (dataOf "unsigned __int128 x = ((unsigned __int128)3 << 64) | 2;" "x" Target.aarch64_linux)
     (some #[.int 16 (3 * 2 ^ 64 + 2)])]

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

def suites : List (String × List TestCase) :=
  [("integer constant types", intTyping), ("float literals", floats), ("integer conversions", wrapping),
   ("nullptr comparisons", nullptrs), ("scoped bindings", scopedMaps), ("__int128", i128)]

end LeanCFrontendTests.ElabTests
