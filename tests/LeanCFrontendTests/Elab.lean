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
   ("nullptr comparisons", nullptrs), ("scoped bindings", scopedMaps)]

end LeanCFrontendTests.ElabTests
