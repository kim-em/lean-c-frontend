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

end LeanCFrontend.Str
