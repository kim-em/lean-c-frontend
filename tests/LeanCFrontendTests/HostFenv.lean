/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Float.CView
import LeanCFrontendTests.Harness

/-!
# Results that must not depend on the host's floating-point controls

Known-answer vectors, generated once by a C program compiled with GCC at
`-O0 -ffp-contract=off` on x86-64 in the default environment, chosen so
that each operation gives other bits when the host rounds upward,
downward or toward zero, or flushes subnormal results or operands to zero:
`1 + 2^-53` (a tie), `-1 - 2^-53`, `1 + 3·2^-54`, `2^-1022 · 0.5`, the
least subnormal doubled, `1/10`, `1/3`, `sqrt 2`, `sqrt 3`, the `fma` of
the same sums, and the conversions of `±(2^53 + 1)` and `2^53 + 3` (and the
binary32 forms). They go through the compiled `FloatBits` operations, on
both targets (`a64` false and true), so they check the dispatch of every
C-view operation `LeanCFrontend/Float/CView.lean` calls. The unit tests run
them in the default environment; `tests/interp/host-fenv.sh` runs this
suite alone (`tests --suite "host floating-point environment"`) under an
`LD_PRELOAD` library that changes the host's controls first (#128;
docs/INTERP.md, *The host's floating-point environment*).
-/

namespace LeanCFrontendTests.HostFenvTests

open LeanCFrontend.Ast (FloatBits)

/-- `(operation, operands, result)` in binary64. -/
def d : Array (String × List Nat × Nat) := #[
  ("+", [0x3ff0000000000000, 0x3ca0000000000000], 0x3ff0000000000000),
  ("+", [0xbff0000000000000, 0xbca0000000000000], 0xbff0000000000000),
  ("+", [0x3ff0000000000000, 0x3ca8000000000000], 0x3ff0000000000001),
  ("+", [0x1, 0x1], 0x2),
  ("-", [0x3ff0000000000000, 0xbca0000000000000], 0x3ff0000000000000),
  ("-", [0xbff0000000000000, 0x3ca0000000000000], 0xbff0000000000000),
  ("*", [0x0010000000000000, 0x3fe0000000000000], 0x0008000000000000),
  ("*", [0x3ff0000000000001, 0x3ff0000000000001], 0x3ff0000000000002),
  ("/", [0x3ff0000000000000, 0x4024000000000000], 0x3fb999999999999a),
  ("/", [0x3ff0000000000000, 0x4008000000000000], 0x3fd5555555555555),
  ("sqrt", [0x4000000000000000], 0x3ff6a09e667f3bcd),
  ("sqrt", [0x4008000000000000], 0x3ffbb67ae8584caa),
  ("fma", [0x3ff0000000000000, 0x3ca0000000000000, 0x3ff0000000000000], 0x3ff0000000000000),
  ("fma", [0xbff0000000000000, 0x3ca0000000000000, 0xbff0000000000000], 0xbff0000000000000),
  ("fma", [0x3ff0000000000000, 0x3ca8000000000000, 0x3ff0000000000000], 0x3ff0000000000001),
  ("fma", [0x0010000000000000, 0x3fe0000000000000, 0x0], 0x0008000000000000)]

/-- The same in binary32. -/
def f : Array (String × List Nat × Nat) := #[
  ("+", [0x3f800000, 0x33800000], 0x3f800000),
  ("+", [0xbf800000, 0xb3800000], 0xbf800000),
  ("+", [0x3f800000, 0x33c00000], 0x3f800001),
  ("+", [0x1, 0x1], 0x2),
  ("-", [0x3f800000, 0xb3800000], 0x3f800000),
  ("-", [0xbf800000, 0x33800000], 0xbf800000),
  ("*", [0x00800000, 0x3f000000], 0x00400000),
  ("*", [0x3f800001, 0x3f800001], 0x3f800002),
  ("/", [0x3f800000, 0x41200000], 0x3dcccccd),
  ("/", [0x3f800000, 0x40400000], 0x3eaaaaab),
  ("sqrt", [0x40000000], 0x3fb504f3),
  ("sqrt", [0x40400000], 0x3fddb3d7),
  ("fma", [0x3f800000, 0x33800000, 0x3f800000], 0x3f800000),
  ("fma", [0xbf800000, 0x33800000, 0xbf800000], 0xbf800000),
  ("fma", [0x3f800000, 0x33c00000, 0x3f800000], 0x3f800001),
  ("fma", [0x00800000, 0x3f000000, 0x0], 0x00400000)]

/-- Conversions from integers: `(value, binary64 result, binary32 result)`. -/
def ints : Array (Int × Nat × Nat) := #[
  (9007199254740993, 0x4340000000000000, 0x5a000000),
  (-9007199254740993, 0xc340000000000000, 0xda000000),
  (9007199254740995, 0x4340000000000002, 0x5a000000),
  (16777217, 0x4170000010000000, 0x4b800000),
  (-16777217, 0xc170000010000000, 0xcb800000),
  (16777219, 0x4170000030000000, 0x4b800002)]

def apply (a64 : Bool) (op : String) : List FloatBits → Option FloatBits
  | [x, y] => match op with
    | "+" => some (FloatBits.add a64 x y) | "-" => some (FloatBits.sub a64 x y)
    | "*" => some (FloatBits.mul a64 x y) | "/" => some (FloatBits.div a64 x y)
    | _ => none
  | [x] => if op == "sqrt" then some (FloatBits.sqrt a64 x) else none
  | [x, y, z] => if op == "fma" then some (FloatBits.fma a64 x y z) else none
  | _ => none

def tests : List TestCase := Id.run do
  let mut out := []
  for a64 in [false, true] do
    let tgt := if a64 then "aarch64" else "x86-64"
    for (op, xs, r) in d do
      out := out ++ [checkEq s!"{tgt} binary64 {op} {xs.map fun x => String.ofList (Nat.toDigits 16 x)}"
        (apply a64 op (xs.map fun x => .binary64 (BitVec.ofNat 64 x))) (some (.binary64 (BitVec.ofNat 64 r)))]
    for (op, xs, r) in f do
      out := out ++ [checkEq s!"{tgt} binary32 {op} {xs.map fun x => String.ofList (Nat.toDigits 16 x)}"
        (apply a64 op (xs.map fun x => .binary32 (BitVec.ofNat 32 x))) (some (.binary32 (BitVec.ofNat 32 r)))]
  for (n, r64, r32) in ints do
    out := out ++ [checkEq s!"binary64 of {n}" (FloatBits.ofInt .binary64 n) (.binary64 (BitVec.ofNat 64 r64)),
      checkEq s!"binary32 of {n}" (FloatBits.ofInt .binary32 n) (.binary32 (BitVec.ofNat 32 r32))]
  return out

def suites : List (String × List TestCase) := [("host floating-point environment", tests)]

end LeanCFrontendTests.HostFenvTests
