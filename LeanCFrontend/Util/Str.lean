/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# String helpers returning `String`
-/

namespace LeanCFrontend.Str

def trim (s : String) : String := s.trimAscii.toString
def trimLeft (s : String) : String := s.trimAsciiStart.toString
def trimRight (s : String) : String := s.trimAsciiEnd.toString
def drop (s : String) (n : Nat) : String := (s.drop n).toString
def firstChar? (s : String) : Option Char := s.toList.head?

/-- The 64-bit FNV-1a hash of the UTF-8 bytes of `s`, as 16 hexadecimal
digits. -/
def fnv1aHex (s : String) : String := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8 do
    h := (h ^^^ b.toUInt64) * 0x100000001b3
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  return "".pushn '0' (16 - digits.length) ++ digits

/-- The index of the first byte from `i` to `stop` (exclusive) that does
not begin a UTF-8 character there, as `String.fromUTF8?` decodes one (a
truncated sequence, an overlong form, a surrogate or a stray continuation
byte), or `none` when the bytes are UTF-8. -/
def firstNonUtf8 (bs : ByteArray) (i stop : Nat) : Option Nat := Id.run do
  let stop := min stop bs.size
  let mut j := i
  for _ in [i:stop] do
    if j ≥ stop then break
    let b := bs[j]!
    if b < 0x80 then j := j + 1; continue
    let len := if b &&& 0xE0 == 0xC0 then 2 else if b &&& 0xF0 == 0xE0 then 3
      else if b &&& 0xF8 == 0xF0 then 4 else 0
    if len == 0 || j + len > stop then return some j
    if (String.fromUTF8? (bs.extract j (j + len))).isNone then return some j
    j := j + len
  return none

/-- The identifier of the diagnostic for a byte that is not UTF-8 in a
token, with either preprocessor (docs/PREPROCESSING.md, *Source bytes*). -/
def nonUtf8Id : String := "unsupported.non-utf8"

/-- The message of `nonUtf8Id`, for the byte `b`. -/
def nonUtf8Message (b : UInt8) : String :=
  let h := String.ofList (Nat.toDigits 16 b.toNat) |>.toUpper
  s!"the byte 0x{h} is not UTF-8: outside comments and skipped groups the source must be \
    UTF-8 text (GCC keeps such bytes, in a string literal for example; lean-cfront does not)"

end LeanCFrontend.Str
