/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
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
  -- Room for one unit per element and a terminating null, so that a long
  -- literal is not copied as the array grows.
  let mut out := Array.mkEmpty (elems.size + 1)
  for e in elems do
    match e with
    | .unit v => out := out.push v
    | .codePoint cp =>
      match pfx with
      | .none | .utf8 => for b in Syntax.encodeUtf8 cp do out := out.push b.toNat
      | .utf16 => for u in utf16Units cp do out := out.push u
      | .utf32 | .wide => out := out.push cp
  return out

/-- Where a diagnostic about an escape in a literal, or about the value of
a character constant, is reported, as GCC 14 reports it
(`Syntax.Token.litAt`; docs/DIALECTS.md, *Escape sequences*): at the
character constant, or at the token after a string literal and the
literals concatenated with it, and for a token produced by a function-like
macro invocation, where the outermost invocation ends (#634). The literal
is the first one from the token `l.first`, which is at `l.pos` (the
literal's, or that of an `asm` statement or operand whose first literal it
is, a few tokens on; `l.first` may be a few tokens before it, as that of
`__extension__ asm`). Without the tokens (a tree typed without them, or a
place that is no token's), it is at `l.pos`. -/
def litDiagPos (l : Syntax.Loc) : ElabM SrcPos := do
  let toks := (← get).declScopes.source.tokens
  let mut i := l.first
  while i < toks.size && i < l.first + 4 && toks[i]!.pos != l.pos do i := i + 1
  if !((toks[i]?.map (·.pos == l.pos)).getD false) then return l.pos
  let first := i
  while i < toks.size && i < first + 8 &&
      !(toks[i]!.kind matches .str _ || toks[i]!.kind matches .char _) do
    i := i + 1
  let some t := toks[i]? | return l.pos
  match t.kind with
  | .char _ => return t.litAt
  | .str _ =>
    let mut u := i + 1
    while u < toks.size && Syntax.lex.concatenated toks[u]!.kind do u := u + 1
    return (toks[u]?.map (·.litAt)).getD l.pos
  | _ => return l.pos

/-- The value and type of a character constant (C11 6.4.4.4). An integer
character constant has type `int`; its value is that of the `char`
converted to `int`. A multi-character constant packs its bytes, first byte
most significant, as GCC does, with a warning. -/
def charConstant (pos : SrcPos) (lit : CharLit) : ElabM (Int × IntKind) := do
  let t ← target
  let c23 ← isC23
  let units := encodeElems lit.pfx lit.elems
  let ek := elemKind t c23 lit.pfx
  -- C11 6.4.4.4p9: an escape's value must be representable in the unsigned
  -- type corresponding to the constant's code unit (`unsigned char` for
  -- plain and UTF-8 constants); the bits are then read in the unit's type.
  let unitKind := match lit.pfx with
    | .none | .utf8 => IntKind.char
    | _ => ek
  let limit := 2 ^ t.intWidth unitKind
  -- With `-fpermissive`, a warning, and each unit keeps its low bits, as
  -- GCC does (#78).
  let units ← if units.any (· ≥ limit) then do
      if !(← get).opts.permissive then
        fail pos "const.escape-out-of-range" "escape sequence out of range for the character constant's type"
      warn pos "const.escape-out-of-range" "escape sequence out of range for the character constant's type (truncated)"
      pure (units.map (· % limit))
    else pure units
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
  | pfx =>
    -- More than one character: implementation-defined (C11 6.4.4.4p11);
    -- like GCC, the value is that of the last one. C23 6.4.4.5p2 makes a
    -- UTF-16 or UTF-32 character constant one code unit.
    if units.size != 1 then
      if c23 && (pfx == .utf16 || pfx == .utf32) then
        fail pos "const.char-too-long" "character constant must be a single code unit"
      warn pos "const.char-too-long" "character constant too long for its type"
    return (wrapTo t ek (units.back?.getD 0), ek)

/-- The code units of a string literal including the terminating null, and
its element kind. Each unit must fit its element type; with `-fpermissive`
one that does not keeps its low bits, with a warning. -/
def stringUnits (pos : SrcPos) (lit : StrLit) : ElabM (Array Nat × IntKind) := do
  let t ← target
  let ek := elemKind t (← isC23) lit.pfx
  let units := encodeElems lit.pfx lit.elems
  let limit := 2 ^ t.intWidth ek
  -- With `-fpermissive`, a warning, and each unit keeps its low bits, as
  -- GCC does (#78).
  if units.any (· ≥ limit) then
    let note := if (← get).opts.permissive then " (truncated)" else ""
    permissiveError pos "const.escape-out-of-range" s!"escape sequence out of range for the string's element type{note}"
  return (units.map (· % limit) |>.push 0, ek)

/-- The number of code units of a string literal including the terminating
null (`stringUnits`), without its diagnostics. -/
def stringLength (lit : StrLit) : Nat := (encodeElems lit.pfx lit.elems).size + 1

/-- The bytes of a string literal in an `asm` statement (template,
constraint or clobber): an ordinary string literal, whose bytes
(characters in UTF-8, and byte escapes) are the text. A null character is
rejected. An escape above 0xff is out of range (C11 6.4.4.4p9), an error,
or with `-fpermissive` a warning and its low byte, as in other string
literals (`stringUnits`). -/
def asmBytes (pos : SrcPos) (what : String) (lit : StrLit) (escAt : Option SrcPos := none) :
    ElabM ByteArray := do
  if lit.pfx != .none then
    fail pos "asm.string" s!"{what} must be an ordinary string literal, without an encoding prefix"
  if lit.elems.any (fun | .unit u => u ≥ 0x100 | _ => false) then
    let at_ := escAt.getD pos
    if !(← get).opts.permissive then
      fail at_ "const.escape-out-of-range" "escape sequence out of range for the string's element type"
    warn at_ "const.escape-out-of-range" "escape sequence out of range for the string's element type (truncated)"
  let mut bs : ByteArray := .empty
  for x in lit.elems do
    match x with
    | .unit u =>
      let u := u % 0x100
      if u == 0 then
        fail pos "unsupported.asm-string" s!"{what} contains a null character"
      bs := bs.push u.toUInt8
    | .codePoint c =>
      if c == 0 then fail pos "unsupported.asm-string" s!"{what} contains a null character"
      bs := bs ++ (Char.ofNat c).toString.toUTF8
  return bs

/-- The text of a constraint or clobber (`asmBytes`), which must be UTF-8. -/
def asmText (pos : SrcPos) (what : String) (lit : StrLit) (escAt : Option SrcPos := none) :
    ElabM String := do
  match String.fromUTF8? (← asmBytes pos what lit escAt) with
  | some s => return s
  | none => fail pos "unsupported.asm-string" s!"{what} contains bytes that are not UTF-8 text"

/-- An `asm` template (`asmBytes`): its text, and its bytes when they are
not UTF-8 (`AsmInfo.template` and `bytes`); GCC passes the bytes through to
the assembler. -/
def asmTemplate (pos : SrcPos) (lit : StrLit) (escAt : Option SrcPos := none) :
    ElabM (String × Option (Array UInt8)) := do
  let bs ← asmBytes pos "the asm template" lit escAt
  match String.fromUTF8? bs with
  | some s => return (s, none)
  | none => return (String.fromUTF8Lossy bs, some bs.data)

end LeanCFrontend.Elab
