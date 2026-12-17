/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import X86Float
import LeanCFrontend.Syntax.Token
import LeanCFrontend.Ast.Types
import LeanCFrontend.Float.X87

/-!
# Floating literal conversion

A floating constant's exact value (`litValue`) is rounded to the format of
its type, to nearest with ties to even, by `lean-hardware-float`'s literal
conversion (`IEEEFloat.ofDecimal`, `IEEEFloat.ofHex`), which also reports
overflow and underflow. The conversion is the library's rounding
specification applied to the exact value (`convertLit_eq`); the float
literal theorems below (PLAN.md, *Proofs*) restate nothing about rounding
but read the results off the library's own theorems
(`IEEEFloat.round_nearestEven_spec`).
-/

namespace LeanCFrontend.Float

open IEEEFloat (Format Bits Flags)
open LeanCFrontend.Ast (FloatBits)
open LeanCFrontend.Syntax (FloatLit)

/-- The exact value of a floating constant: `mantissa × 10 ^ exponent` for a
decimal constant, `mantissa × 2 ^ exponent` for a hexadecimal one. -/
def litValue (lit : FloatLit) : Rat :=
  if lit.hex then IEEEFloat.Literal.hexValue lit.mantissa lit.exponent
  else IEEEFloat.Literal.decimalValue lit.mantissa lit.exponent

/-- A floating constant converted to format `f`, rounded to nearest, ties
to even (the translation-time rounding, C11 6.4.4.2p3 and F.8.2), with the
flags rounding raises. -/
def convertLit (f : Format) (lit : FloatLit) : Bits f × Flags :=
  if lit.hex then IEEEFloat.ofHex f .nearestEven lit.mantissa lit.exponent
  else IEEEFloat.ofDecimal f .nearestEven lit.mantissa lit.exponent

/-- A floating constant converted to the format `fmt` (rounded directly
from the exact value, never through another format): the library's literal
conversion for the IEEE formats, and for the x87 extended format the
same conversion at `Format.x87`, as the canonical encoding of its result
(`X87.ofCanon`; `lean-hardware-float`'s `X87.ofCLiteral?`, `strtold`'s
semantics). -/
def literalBits (fmt : FloatFormat) (lit : FloatLit) : FloatBits × Flags :=
  match fmt with
  | .binary32 => let r := convertLit Format.binary32 lit; (.binary32 r.1, r.2)
  | .binary64 => let r := convertLit Format.binary64 lit; (.binary64 r.1, r.2)
  | .binary128 => let r := convertLit Format.binary128 lit; (.binary128 r.1, r.2)
  | .x87Extended =>
    let r := convertLit Format.x87 lit; (.x87Extended (X86Float.X87.ofCanon r.1), r.2)

theorem litValue_nonneg (lit : FloatLit) : 0 ≤ litValue lit := by
  unfold litValue IEEEFloat.Literal.hexValue IEEEFloat.Literal.decimalValue
  split
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.zpow_nonneg (by decide))
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.zpow_nonneg (by decide))

/-! ## The float literal theorem (PLAN.md, *Proofs*) -/

/-- Converting a literal gives the bit pattern that `lean-hardware-float`'s
rounding specification (`IEEEFloat.roundBits`) assigns to its exact value. -/
theorem convertLit_eq (f : Format) (lit : FloatLit) :
    convertLit f lit = IEEEFloat.roundBits f .nearestEven (litValue lit) := by
  unfold convertLit litValue; split <;> rfl

/-- The value the converted bits decode to is the rounded exact value. -/
theorem decode_convertLit (f : Format) (hf : f.WF) (lit : FloatLit) :
    IEEEFloat.decode (convertLit f lit).1 = (IEEEFloat.round f .nearestEven (litValue lit)).1 := by
  rw [convertLit_eq]
  exact IEEEFloat.decode_encode (IEEEFloat.round_valid hf _ _)

theorem abs_litValue (lit : FloatLit) : (litValue lit).abs = litValue lit :=
  Rat.abs_of_nonneg (litValue_nonneg lit)

/-- **Overflow.** A literal at or beyond the overflow threshold of round to
nearest (`maxFinite + ulp(maxFinite)/2`) converts to `+∞`. -/
theorem convertLit_overflow (f : Format) (hf : f.WF) (lit : FloatLit)
    (h : f.overflowThreshold ≤ litValue lit) :
    IEEEFloat.decode (convertLit f lit).1 = .inf false := by
  rw [decode_convertLit f hf]
  have := (IEEEFloat.round_nearestEven_spec hf).overflow (litValue lit) (by rw [abs_litValue]; exact h)
  rw [this]
  simp [Rat.not_lt.mpr (litValue_nonneg lit)]

/-- **Finite results, subnormals included.** Below the overflow threshold a
literal converts to a nearest representable value (normal, subnormal or
zero: `IEEEFloat.Representable`), and of two nearest ones to the one with
the even significand. -/
theorem convertLit_finite (f : Format) (hf : f.WF) (lit : FloatLit)
    (h : litValue lit < f.overflowThreshold) :
    ∃ r, (IEEEFloat.decode (convertLit f lit).1).toRat? = some r ∧
      IEEEFloat.IsNearest f (litValue lit) r ∧
      ∀ y, IEEEFloat.IsNearest f (litValue lit) y → y ≠ r →
        (IEEEFloat.decode (convertLit f lit).1).sig % 2 = 0 := by
  rw [decode_convertLit f hf]
  exact (IEEEFloat.round_nearestEven_spec hf).finite (litValue lit) (by rw [abs_litValue]; exact h)

/-- A literal whose value is zero converts to `+0`. -/
theorem convertLit_zero (f : Format) (hf : f.WF) (lit : FloatLit) (h : litValue lit = 0) :
    IEEEFloat.decode (convertLit f lit).1 = .finite false 0 0 := by
  rw [decode_convertLit f hf, h]
  exact (IEEEFloat.round_nearestEven_spec hf).zero

/-- The elaborator's conversion (`literalBits`) at `float` and `double`. -/
theorem literalBits_float (lit : FloatLit) :
    (literalBits .binary32 lit).1 = .binary32 (IEEEFloat.roundBits Format.binary32 .nearestEven (litValue lit)).1 := by
  simp [literalBits, convertLit_eq]

theorem literalBits_double (lit : FloatLit) :
    (literalBits .binary64 lit).1 = .binary64 (IEEEFloat.roundBits Format.binary64 .nearestEven (litValue lit)).1 := by
  simp [literalBits, convertLit_eq]

/-! ## The suffix-selected conversion the elaborator uses -/

/-- The type a floating literal's suffix gives it (C11 6.4.4.2p4): `float`
for `f` or `F`, `double` without a suffix, `long double` for `l` or `L`. -/
def literalKind (lit : FloatLit) : FloatKind :=
  match lit.suffix with
  | .f => .float
  | .none => .double
  | .l => .longDouble

/-- The format of a literal of kind `fk` when `long double` has the format
`ld` (the target's, `Target.floatFormat .longDouble`). -/
def literalFormat (ld : FloatFormat) : FloatKind → FloatFormat
  | .float => .binary32
  | .double => .binary64
  | .longDouble => ld

/-- The constant a literal denotes, as `Elab.floatConstant` puts it in the
AST, where `long double` has the format `ld`: its type's kind, its bit
pattern and the flags of the rounding. A `long double` literal is rounded
directly to `ld`; the elaborator rejects it on a target whose `long double`
values the frontend does not have (`Target.floatSupported`). -/
def literalConst (ld : FloatFormat) (lit : FloatLit) : FloatKind × FloatBits × Flags :=
  let fk := literalKind lit
  (fk, literalBits (literalFormat ld fk) lit)

/-- **An `f` literal rounds directly to binary32**: its pattern is the one
the library's rounding specification assigns to its exact value in
binary32 (never through binary64). -/
theorem literalConst_f (ld : FloatFormat) (lit : FloatLit) (h : lit.suffix = .f) :
    (literalConst ld lit).2.1 = .binary32 (IEEEFloat.roundBits Format.binary32 .nearestEven (litValue lit)).1 ∧
    (literalConst ld lit).1 = .float := by
  simp [literalConst, literalKind, literalFormat, h, literalBits_float]

/-- A literal without a suffix rounds to binary64. -/
theorem literalConst_none (ld : FloatFormat) (lit : FloatLit) (h : lit.suffix = .none) :
    (literalConst ld lit).2.1 = .binary64 (IEEEFloat.roundBits Format.binary64 .nearestEven (litValue lit)).1 ∧
    (literalConst ld lit).1 = .double := by
  simp [literalConst, literalKind, literalFormat, h, literalBits_double]

/-- An `l` literal is a `long double` constant rounded directly to binary64
where `long double` is binary64 (`Target.longDouble64`). -/
theorem literalConst_l (lit : FloatLit) (h : lit.suffix = .l) :
    (literalConst .binary64 lit).2.1 = .binary64 (IEEEFloat.roundBits Format.binary64 .nearestEven (litValue lit)).1 ∧
    (literalConst .binary64 lit).1 = .longDouble := by
  simp [literalConst, literalKind, literalFormat, h, literalBits, convertLit_eq]

/-- An `l` literal is a `long double` constant rounded directly to binary128
where `long double` is binary128 (AArch64): the pattern the library's
rounding specification assigns to its exact value, never through binary64. -/
theorem literalConst_l_binary128 (lit : FloatLit) (h : lit.suffix = .l) :
    (literalConst .binary128 lit).2.1 = .binary128 (IEEEFloat.roundBits Format.binary128 .nearestEven (litValue lit)).1 ∧
    (literalConst .binary128 lit).1 = .longDouble := by
  simp [literalConst, literalKind, literalFormat, h, literalBits, convertLit_eq]

/-- An `l` literal is a `long double` constant rounded directly to the x87
format where `long double` is x87 extended (x86-64): the canonical
encoding of the pattern the library's rounding specification assigns to
its exact value at `Format.x87`, never through binary64. -/
theorem literalConst_l_x87 (lit : FloatLit) (h : lit.suffix = .l) :
    (literalConst .x87Extended lit).2.1 =
      .x87Extended (X86Float.X87.ofCanon (IEEEFloat.roundBits Format.x87 .nearestEven (litValue lit)).1) ∧
    (literalConst .x87Extended lit).1 = .longDouble := by
  simp [literalConst, literalKind, literalFormat, h, literalBits, convertLit_eq]

theorem wf32 : Format.binary32.WF := by decide
theorem wf64 : Format.binary64.WF := by decide

end LeanCFrontend.Float
