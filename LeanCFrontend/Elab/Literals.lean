/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Basic
import LeanCFrontend.Syntax.Lexer

/-!
# Integer constants, character constants and string literals

The type of an integer constant (C11 6.4.4.1p5) is the first type of its
candidate list in which its value is representable. The candidate lists
depend on the suffix and on whether the constant is decimal. When no
candidate fits, a decimal constant without `u` that fits `unsigned long
long` takes the type `__int128` with a warning (as GCC does, C11
6.4.4.1p6); otherwise the constant is too large, an error (GCC has no
larger integer constants).
-/

namespace LeanCFrontend.Elab

open Syntax Ast

/-- The candidate types of C11 6.4.4.1p5, in order. -/
def intCandidates (lit : IntLit) : List IntKind :=
  let dec := lit.base == .decimal
  match lit.unsigned, lit.long with
  | false, .none => if dec then [.int, .long, .llong] else [.int, .uint, .long, .ulong, .llong, .ullong]
  | true, .none => [.uint, .ulong, .ullong]
  | false, .long => if dec then [.long, .llong] else [.long, .ulong, .llong, .ullong]
  | true, .long => [.ulong, .ullong]
  | false, .longLong => if dec then [.llong] else [.llong, .ullong]
  | true, .longLong => [.ullong]

/-- The type of an integer constant: `ok k`, or the reason it has none. -/
inductive IntConstType where
  | ok (k : IntKind)
  /-- A decimal constant without `u` that fits no candidate but fits
  `unsigned long long`. It has type `__int128` (as in GCC), with GCC's
  warning that it is so large that it is unsigned. -/
  | decimalUnsigned
  | tooLarge
  deriving Repr, BEq

def intConstType (t : Target) (lit : IntLit) : IntConstType :=
  match (intCandidates lit).find? (fun k => lit.value ≤ t.intMax k) with
  | some k => .ok k
  | none => if lit.value ≤ t.intMax .ullong then .decimalUnsigned else .tooLarge

/-- The code units of a code point in UTF-16. -/
def utf16Units (cp : Nat) : List Nat :=
  if cp < 0x10000 then [cp]
  else
    let c := cp - 0x10000
    [0xD800 + c / 0x400, 0xDC00 + c % 0x400]

/-- The element type of a literal with this prefix. -/
def elemKind (t : Target) (c23 : Bool) : EncPrefix → IntKind
  | .none => .char
  | .utf8 => if c23 then .uchar else .char
  | .utf16 => t.char16T
  | .utf32 => t.char32T
  | .wide => t.wcharT

/-- The code units of a literal's elements, in its encoding. -/
def encodeElems (pfx : EncPrefix) (elems : Array StrElem) : Array Nat := Id.run do
  let mut out := #[]
  for e in elems do
    match e with
    | .unit v => out := out.push v
    | .codePoint cp =>
      match pfx with
      | .none | .utf8 => for b in Syntax.encodeUtf8 cp do out := out.push b.toNat
      | .utf16 => for u in utf16Units cp do out := out.push u
      | .utf32 | .wide => out := out.push cp
  return out

/-- The value and type of a character constant (C11 6.4.4.4). An integer
character constant has type `int`; its value is that of the `char`
converted to `int`. A multi-character constant packs its bytes, first byte
most significant, as GCC does, with a warning. -/
def charConstant (pos : SrcPos) (lit : CharLit) : ElabM (Int × IntKind) := do
  let t ← target
  let c23 ← isC23
  let units := encodeElems lit.pfx lit.elems
  let ek := elemKind t c23 lit.pfx
  match lit.pfx with
  | .none =>
    if units.size == 1 then
      return (wrapTo t .char units[0]!, .int)
    else
      warn pos "const.multichar" "multi-character character constant"
      let v := units.foldl (fun acc u => acc * 256 + (u % 256 : Nat)) (0 : Nat)
      return (wrapTo t .int v, .int)
  | .utf8 =>
    if units.size != 1 then
      fail pos "const.char-too-long" "UTF-8 character constant must be a single code unit"
    return (units[0]!, ek)
  | _ =>
    -- More than one character: implementation-defined (C11 6.4.4.4p11);
    -- like GCC, the value is that of the last one.
    if units.size != 1 then
      warn pos "const.char-too-long" "character constant too long for its type"
    let v := units.back?.getD 0
    -- C11 6.4.4.4p9: the value must be representable in the unsigned type
    -- corresponding to the element type (so `L'\xffffffff'` is valid, and
    -- -1, where `wchar_t` is `int`).
    if v ≥ 2 ^ t.intWidth ek then
      fail pos "const.char-out-of-range" "character constant out of range for its type"
    return (wrapTo t ek v, ek)

/-- The code units of a string literal including the terminating null, and
its element kind. Each unit must fit its element type. -/
def stringUnits (pos : SrcPos) (lit : StrLit) : ElabM (Array Nat × IntKind) := do
  let t ← target
  let ek := elemKind t (← isC23) lit.pfx
  let units := encodeElems lit.pfx lit.elems
  let limit := 2 ^ t.intWidth ek
  if units.any (· ≥ limit) then
    error pos "const.escape-out-of-range" "escape sequence out of range for the string's element type"
  return (units.map (· % limit) |>.push 0, ek)

end LeanCFrontend.Elab
