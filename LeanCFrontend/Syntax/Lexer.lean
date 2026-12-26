/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Token
import LeanCFrontend.Dialect
import Std.Data.HashMap
import Std.Data.HashSet
import LeanCFrontend.Util.Sort

/-!
# The lexer

Converts preprocessed text (translation phase 7's input) into tokens. It
works directly on the UTF-8 bytes. It understands:

* line markers `# N "file" flags` from the preprocessor, which set the
  presumed file and line of the following lines (flag 3 marks a system
  header);
* `#pragma` lines, which become `pragma` tokens, and `#ident` lines, which
  are ignored;
* comments, in case the input was not preprocessed;
* digraphs;
* dialect-dependent keywords, binary constants and digit separators.

GNU spellings outside the GNU dialects (binary constants before C23, the
`\e` escape, GCC 14's delimited escapes `\x{41}`) are lexed and tagged
(`Token.gnuOnly`): whether they are allowed depends on `__extension__`,
which only the parser sees. A diagnostic about an escape in a literal is
where GCC 14 reports it: at a character constant, and at the token after a
string literal and the string literals concatenated with it
(docs/DIALECTS.md, *Escape sequences*); and a string literal's escapes are
read with the rules of that token's place, a system header's or the
program's, as GCC 14 decides whether to report them (#634).

Columns are 1-based byte columns in the preprocessed text, and each token
has its byte range in it (`Token.start` and `Token.stop`). Its offset in
its file's text (`SrcPos.offset`, #402) counts the bytes of the lines that
the line markers assign to its presumed file, before it, without the line
markers and the blank lines (`lex`).
-/

namespace LeanCFrontend.Syntax

open Std

/-- The keyword table for a dialect. -/
def keywordTable (d : Dialect) : HashMap String Keyword := Id.run do
  let mut m : HashMap String Keyword := {}
  let base : List (String × Keyword) := [
    ("auto", .auto), ("break", .break), ("case", .case), ("char", .char),
    ("const", .const), ("continue", .continue), ("default", .default), ("do", .do),
    ("double", .double), ("else", .else), ("enum", .enum), ("extern", .extern),
    ("float", .float), ("for", .for), ("goto", .goto), ("if", .if), ("inline", .inline),
    ("int", .int), ("long", .long), ("register", .register), ("restrict", .restrict),
    ("return", .return), ("short", .short), ("signed", .signed), ("sizeof", .sizeof),
    ("static", .static), ("struct", .struct), ("switch", .switch), ("typedef", .typedef),
    ("union", .union), ("unsigned", .unsigned), ("void", .void), ("volatile", .volatile),
    ("while", .while), ("_Alignas", .alignas), ("_Alignof", .alignof), ("_Atomic", .atomic),
    ("_Bool", .bool), ("_Complex", .complex), ("_Generic", .generic),
    ("_Imaginary", .imaginary), ("_Noreturn", .noreturn),
    ("_Static_assert", .staticAssert), ("_Thread_local", .threadLocal),
    -- Reserved-namespace GNU spellings, keywords in every dialect.
    ("__alignof__", .gnuAlignof), ("__alignof", .gnuAlignof),
    ("__attribute__", .attribute), ("__attribute", .attribute),
    ("__extension__", .extension), ("__inline__", .inline), ("__inline", .inline),
    ("__restrict__", .restrict), ("__restrict", .restrict), ("__const__", .const),
    ("__const", .const), ("__signed__", .signed), ("__signed", .signed),
    ("__volatile__", .volatile), ("__volatile", .volatile), ("__typeof__", .typeof),
    ("__typeof", .typeof), ("__asm__", .asm), ("__asm", .asm), ("__thread", .threadLocal),
    ("__complex__", .complex), ("__builtin_va_arg", .builtinVaArg),
    ("__builtin_offsetof", .builtinOffsetof), ("__builtin_va_list", .builtinVaList),
    ("__builtin_types_compatible_p", .builtinTypesCompatibleP),
    ("__real__", .real), ("__real", .real), ("__imag__", .imag), ("__imag", .imag),
    ("__int128", .int128), ("__int128_t", .int128T), ("__uint128_t", .uint128T),
    ("__auto_type", .autoType), ("__label__", .label),
    ("_BitInt", .bitInt), ("_Decimal32", .decimalFloat), ("_Decimal64", .decimalFloat),
    ("_Decimal128", .decimalFloat)]
  for (s, k) in base do m := m.insert s k
  if d.std == .c23 then
    for (s, k) in [("alignas", Keyword.alignas), ("alignof", .alignof), ("bool", .bool),
        ("constexpr", .constexpr), ("false", .false), ("nullptr", .nullptr),
        ("static_assert", .staticAssert), ("thread_local", .threadLocal), ("true", .true),
        ("typeof", .typeofStd), ("typeof_unqual", .typeofUnqual)] do
      m := m.insert s k
  if d.gnu then
    m := m.insert "asm" .asm
    if d.std != .c23 then m := m.insert "typeof" .typeof
  return m

/-- The builtins that GCC 14 parses as keywords, which the frontend lexes
as identifiers (#477): no declarator or enumerator can declare them (GCC:
"expected identifier or '('"). The frontend supports `__builtin_complex`
alone among them, as a call. -/
def gccBuiltinKeywords : Std.HashSet String := Std.HashSet.ofList
  ["__builtin_complex", "__builtin_choose_expr", "__builtin_shuffle", "__builtin_shufflevector",
   "__builtin_convertvector", "__builtin_tgmath", "__builtin_has_attribute",
   "__builtin_assoc_barrier", "__builtin_call_with_static_chain",
   "__builtin_stdc_bit_ceil", "__builtin_stdc_bit_floor", "__builtin_stdc_bit_width",
   "__builtin_stdc_count_ones", "__builtin_stdc_count_zeros",
   "__builtin_stdc_first_leading_one", "__builtin_stdc_first_leading_zero",
   "__builtin_stdc_first_trailing_one", "__builtin_stdc_first_trailing_zero",
   "__builtin_stdc_has_single_bit", "__builtin_stdc_leading_ones",
   "__builtin_stdc_leading_zeros", "__builtin_stdc_trailing_ones",
   "__builtin_stdc_trailing_zeros"]

/-- The keywords that C11 added (C11 6.4.1). -/
def c11Keywords : List String :=
  ["_Alignas", "_Alignof", "_Atomic", "_Generic", "_Noreturn", "_Static_assert", "_Thread_local"]

/-- A lexical error or warning. -/
structure LexDiag where
  pos : SrcPos
  id : String
  message : String
  /-- The byte offset in the text the lexer read of the token (or other
  construct) the diagnostic is about. -/
  start : Nat := 0
  /-- With the built-in preprocessor: 1 + the index of the preprocessor's
  output token that `start` is in, as `Token.pp` (whether or not the lexer
  made a token of it: a stray character is dropped; or one of that start:
  `1\u0001` is one pp-number), so that the diagnostic gets that token's
  expansion chain, and its column if it starts there
  (`Frontend.lexPreprocessed` gives the others theirs); 0 otherwise. -/
  pp : Nat := 0
  /-- The diagnostic is about an escape (or byte) in a literal, or about a
  character constant's contents: at the constant, or at the token after a
  string literal and the literals concatenated with it, which
  `Frontend.lexPreprocessed` places as `Token.litAt` does (#634). -/
  lit : Bool := false
  deriving Repr, Inhabited

/-- The token that stands for a constant the lexer rejects (an invalid
pp-number, `08`, `1abc`), so that the parser sees an operand where one was
written and gives no follow-on error ("expected an expression"); the
diagnostic makes the unit fail, so its value is never used. GCC also goes
on with a constant there. -/
def errorConstant : TokKind := .int { value := 0, base := .decimal, unsigned := false, long := .none }

private def isDigit (b : UInt8) : Bool := b ≥ 48 && b ≤ 57
private def isAlpha (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122)
/-- An identifier character below 0x80 that may start one. (A character
from 0x80 is one if `utf8IdentLen` says so.) -/
private def isIdStart (b : UInt8) : Bool := isAlpha b || b == 95 || b == 36
private def isIdCont (b : UInt8) : Bool := isIdStart b || isDigit b
private def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (b ≥ 65 && b ≤ 70) || (b ≥ 97 && b ≤ 102)
private def hexVal (b : UInt8) : Nat :=
  if isDigit b then (b - 48).toNat
  else if b ≥ 97 then (b - 97 + 10).toNat
  else (b - 65 + 10).toNat
/-- An ASCII hexadecimal digit. The test is on the character itself, so a
non-ASCII character never passes for a digit through truncation. -/
private def isHexChar (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
private def isHSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 11 || b == 12 || b == 13

/-- Decode one UTF-8 character at `i`; returns the code point and its
length, or `none` if the bytes are not valid UTF-8. -/
def decodeUtf8 (bs : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  let b0 := bs[i]!.toNat
  let cont (k : Nat) : Option Nat :=
    if i + k < bs.size then
      let b := bs[i + k]!.toNat
      if b &&& 0xC0 == 0x80 then some (b &&& 0x3F) else none
    else none
  if b0 < 0x80 then some (b0, 1)
  else if b0 &&& 0xE0 == 0xC0 then do
    let c1 ← cont 1
    let cp := ((b0 &&& 0x1F) <<< 6) ||| c1
    if cp < 0x80 then none else some (cp, 2)
  else if b0 &&& 0xF0 == 0xE0 then do
    let c1 ← cont 1; let c2 ← cont 2
    let cp := ((b0 &&& 0x0F) <<< 12) ||| (c1 <<< 6) ||| c2
    if cp < 0x800 || (cp ≥ 0xD800 && cp ≤ 0xDFFF) then none else some (cp, 3)
  else if b0 &&& 0xF8 == 0xF0 then do
    let c1 ← cont 1; let c2 ← cont 2; let c3 ← cont 3
    let cp := ((b0 &&& 0x07) <<< 18) ||| (c1 <<< 12) ||| (c2 <<< 6) ||| c3
    if cp < 0x10000 || cp > 0x10FFFF then none else some (cp, 4)
  else none

/-- Encode a code point as UTF-8. -/
def encodeUtf8 (cp : Nat) : List UInt8 :=
  if cp < 0x80 then [cp.toUInt8]
  else if cp < 0x800 then [(0xC0 ||| (cp >>> 6)).toUInt8, (0x80 ||| (cp &&& 0x3F)).toUInt8]
  else if cp < 0x10000 then
    [(0xE0 ||| (cp >>> 12)).toUInt8, (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8,
     (0x80 ||| (cp &&& 0x3F)).toUInt8]
  else
    [(0xF0 ||| (cp >>> 18)).toUInt8, (0x80 ||| ((cp >>> 12) &&& 0x3F)).toUInt8,
     (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8, (0x80 ||| (cp &&& 0x3F)).toUInt8]

/-- Whether a universal character name is valid (C11 6.4.3p2). -/
def validUcn (cp : Nat) : Bool :=
  (cp ≥ 0xA0 || cp == 0x24 || cp == 0x40 || cp == 0x60) &&
    !(cp ≥ 0xD800 && cp ≤ 0xDFFF) && cp ≤ 0x10FFFF

/-- The ranges of the characters from U+00A0 that may be part of an
identifier, as GCC 14 reads them in every dialect (found black-box over
every code point, as a universal character name and in UTF-8): C11 Annex
D.1's, but for U+FD3E and U+FD3F, which GCC 14 also accepts (6.4.2.1p3
makes the others undefined behaviour). In order, each `(first, last)`. -/
def identRanges : Array (Nat × Nat) := #[
  (0xA8, 0xA8), (0xAA, 0xAA), (0xAD, 0xAD), (0xAF, 0xAF), (0xB2, 0xB5), (0xB7, 0xBA),
  (0xBC, 0xBE), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x167F), (0x1681, 0x180D),
  (0x180F, 0x1FFF), (0x200B, 0x200D), (0x202A, 0x202E), (0x203F, 0x2040), (0x2054, 0x2054),
  (0x2060, 0x218F), (0x2460, 0x24FF), (0x2776, 0x2793), (0x2C00, 0x2DFF), (0x2E80, 0x2FFF),
  (0x3004, 0x3007), (0x3021, 0x302F), (0x3031, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFE44),
  (0xFE47, 0xFFFD), (0x10000, 0x1FFFD), (0x20000, 0x2FFFD), (0x30000, 0x3FFFD),
  (0x40000, 0x4FFFD), (0x50000, 0x5FFFD), (0x60000, 0x6FFFD), (0x70000, 0x7FFFD),
  (0x80000, 0x8FFFD), (0x90000, 0x9FFFD), (0xA0000, 0xAFFFD), (0xB0000, 0xBFFFD),
  (0xC0000, 0xCFFFD), (0xD0000, 0xDFFFD), (0xE0000, 0xEFFFD)]

/-- Whether a character from U+00A0 may be part of an identifier
(`identRanges`): one that may not is no identifier character in UTF-8 (a
stray character, as in GCC 14) and an error as a universal character name
(`identUcnProblem?`). -/
def identChar (cp : Nat) : Bool := Id.run do
  -- The last range whose first character is at most `cp`, by bisection.
  let mut lo := 0
  let mut hi := identRanges.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if identRanges[mid]!.1 ≤ cp then lo := mid else hi := mid
  let (a, b) := identRanges[lo]!
  return a ≤ cp && cp ≤ b

/-- The error about the universal character name `spell`, of value `cp`,
in an identifier or pp-number, if any, as GCC 14 reports it
(`lex.bad-ucn`): one that is not valid (6.4.3p2, `validUcn`), or one that
is valid but names a character outside `identRanges` (C11 6.4.2.1p3,
Annex D.1); `$` (`\u0024`) is an identifier character, as in GCC. `what`
ends the message of the first kind. -/
def identUcnProblem? (cp : Nat) (spell : String) (what := " in an identifier") : Option String :=
  if !validUcn cp then some s!"{spell} is not a valid universal character{what}"
  else if cp != 0x24 && !identChar cp then
    some s!"universal character {spell} is not valid in an identifier"
  else none

/-- The length of the character at `i` in `bs` from 0x80 that continues an
identifier: a UTF-8 character that may be one (`identChar`), or a byte that
is not UTF-8 (read as part of the identifier, and refused elsewhere); 0 for
a UTF-8 character that may not, such as U+00A0, which is a stray character,
as in GCC 14. -/
def utf8IdentLen (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    if bs[i] < 0x80 then 0 else
    match decodeUtf8 bs i with
    | some (cp, len) => if identChar cp then len else 0
    | none => 1
  else 0

/-- A character of the name in a named universal character name
(`\N{LATIN SMALL LETTER E WITH ACUTE}`): GCC 14 also reads lower case
letters (and rejects the name). -/
def isUcnNameChar (b : UInt8) : Bool :=
  (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || (b ≥ 48 && b ≤ 57) || b == 32 || b == 45

/-- The length of the delimited or named universal character name at `i`
in `bs`, GCC 14's `\u{...}` with one or more hexadecimal digits and
`\N{...}` with a name, or 0 if there is none there (an empty or
unterminated one is none: GCC 14 reads its characters as separate
tokens). -/
def delimitedUcnLen (bs : ByteArray) (i : Nat) : Nat := Id.run do
  let get (k : Nat) : UInt8 := if k < bs.size then bs.get! k else 0
  let e := get (i + 1)
  if get i != 92 || (e != 117 && e != 78) || get (i + 2) != 123 then return 0
  let mut j := i + 3
  while j < bs.size && (if e == 117 then isHexDigit (get j) else isUcnNameChar (get j)) do
    j := j + 1
  return if j > i + 3 && j < bs.size && get j == 125 then j + 1 - i else 0

/-- The length of the universal character name at `i` in `bs` (`\u` and 4
hex digits, or `\U` and 8; with `gnu`, also a delimited or named one,
`delimitedUcnLen`, which GCC 14 reads in identifiers and pp-numbers only in
the GNU dialects), or 0 if there is none there. -/
def ucnLen (bs : ByteArray) (i : Nat) (gnu : Bool := false) : Nat :=
  let get (k : Nat) : UInt8 := if k < bs.size then bs.get! k else 0
  if get i != 92 then 0 else
  if get (i + 2) == 123 && (get (i + 1) == 117 || get (i + 1) == 78) then
    if gnu then delimitedUcnLen bs i else 0
  else
  let len := if get (i + 1) == 117 then 4 else if get (i + 1) == 85 then 8 else 0
  if len > 0 && i + 2 + len ≤ bs.size && (List.range len).all (fun t => isHexDigit (get (i + 2 + t)))
  then len + 2 else 0

/-- The code point of the universal character name of length `len` at `i`
in `bs` (`ucnLen`), or `none` for a named one, `\N{...}`. A value above
U+10FFFF is 0x110000 (a delimited one has any number of digits: so the
work stays linear in them). -/
def ucnValue? (bs : ByteArray) (i len : Nat) : Option Nat := Id.run do
  let get (k : Nat) : UInt8 := if k < bs.size then bs.get! k else 0
  if get (i + 1) == 78 then return none
  let (a, b) := if get (i + 2) == 123 then (i + 3, i + len - 1) else (i + 2, i + len)
  let mut v := 0
  for k in [a:b] do v := min (v * 16 + hexVal (get k)) 0x110000
  return some v

/-- Whether a character may not start an identifier: C11 Annex D.2's
ranges, combining marks, which GCC 14 rejects there in every dialect
(6.4.2.1p3 makes one undefined behaviour, #626). -/
def notInitial (cp : Nat) : Bool :=
  (0x300 ≤ cp && cp ≤ 0x36F) || (0x1DC0 ≤ cp && cp ≤ 0x1DFF) ||
    (0x20D0 ≤ cp && cp ≤ 0x20FF) || (0xFE20 ≤ cp && cp ≤ 0xFE2F)

/-- For an identifier at `i` in `bs` whose first character may not start
one (`notInitial`), written as a universal character name (`\u0301`; with
`gnu`, also `\u{301}`) or in UTF-8, the message of its error
(`lex.bad-ident-start`), as GCC 14's. -/
def badIdentStart? (bs : ByteArray) (i : Nat) (gnu : Bool) : Option String :=
  let b := if h : i < bs.size then bs[i] else 0
  let spell (len : Nat) := String.fromUTF8? (bs.extract i (i + len)) |>.getD "?"
  if b == 92 then
    let len := ucnLen bs i gnu
    match if len == 0 then none else ucnValue? bs i len with
    | some cp =>
      if notInitial cp then some s!"universal character {spell len} is not valid at the start of an identifier"
      else none
    | none => none
  else if b ≥ 0x80 then
    match decodeUtf8 bs i with
    | some (cp, len) =>
      if notInitial cp then some s!"extended character {spell len} is not valid at the start of an identifier"
      else none
    | none => none
  else none

/-- Parse the suffix of an integer constant (C11 6.4.4.1). -/
def parseIntSuffix (s : String) : Option (Bool × LongSuffix) :=
  match s with
  | "" => some (false, .none)
  | "u" | "U" => some (true, .none)
  | "l" | "L" => some (false, .long)
  | "ul" | "uL" | "Ul" | "UL" | "lu" | "lU" | "Lu" | "LU" => some (true, .long)
  | "ll" | "LL" => some (false, .longLong)
  | "ull" | "uLL" | "Ull" | "ULL" | "llu" | "llU" | "LLu" | "LLU" => some (true, .longLong)
  | _ => none

/-- The suffix of a floating constant `s`: `f`, `l` or none, in either
case, and whether it is a GNU imaginary constant: one of `i`, `j`, `I`,
`J` before or after the other letter. An imaginary `long double` constant
is rejected (no `long double _Complex` values). -/
def floatSuffixOf (s suf : String) : Except (String × String) (FloatSuffix × Bool) := do
  let cs := suf.toList
  let isIm (c : Char) : Bool := c == 'i' || c == 'j' || c == 'I' || c == 'J'
  let ims := cs.filter isIm
  let rest := String.ofList (cs.filter (!isIm ·))
  if ims.length > 1 || cs.length > 2 then
    throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on floating constant '{s}'")
  let im := ims.length == 1
  match rest with
  | "" => return (.none, im)
  | "f" | "F" => return (.f, im)
  | "l" | "L" =>
    if im then
      throw ("unsupported.complex",
        s!"imaginary constant '{s}': long double _Complex values are not supported")
    return (.l, false)
  | "df" | "dd" | "dl" | "DF" | "DD" | "DL" =>
    if im then throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on floating constant '{s}'")
    throw ("unsupported.decimal-float", s!"decimal floating constant '{s}' is not supported")
  | _ => throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on floating constant '{s}'")

/-- Classify and evaluate a preprocessing number. Digit separators have
already been checked and removed. Returns the token or an error message
(with a diagnostic identifier). -/
def parsePPNumber (_d : Dialect) (s : String) : Except (String × String) TokKind := do
  let cs := s.toList
  let digitsWhile (p : Char → Bool) (l : List Char) : List Char × List Char :=
    (l.takeWhile p, l.dropWhile p)
  let natOf (radix : Nat) (ds : List Char) : Nat :=
    ds.foldl (fun acc c => acc * radix + (hexVal c.toNat.toUInt8)) 0
  let floatSuffix (suf : String) : Except (String × String) (FloatSuffix × Bool) :=
    floatSuffixOf s suf
  let intOf (base : IntBase) (value : Nat) (suf : String) : Except (String × String) TokKind :=
    match parseIntSuffix suf with
    | some (u, l) => pure (.int { value, base, unsigned := u, long := l })
    | none =>
      -- A universal character name is never part of a suffix (`0x1\u00e9`).
      if suf.contains '\\' then
        throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on integer constant '{s}'")
      else if suf == "wb" || suf == "WB" || suf == "uwb" || suf == "UWB" || suf == "wbu" ||
          suf == "WBU" || suf == "uWB" || suf == "Uwb" || suf == "wbU" || suf == "WBu" then
        throw ("unsupported.bitint", s!"'_BitInt' constant '{s}' is not supported")
      else if suf == "i" || suf == "j" || suf.endsWith "i" || suf.endsWith "j" ||
          suf.startsWith "i" || suf.startsWith "j" then
        throw ("unsupported.complex", s!"integer imaginary constant '{s}' is not supported")
      else
        throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on integer constant '{s}'")
  match cs with
  | '0' :: x :: rest =>
    if x == 'x' || x == 'X' then
      let (d1, r1) := digitsWhile isHexChar rest
      let (d2, r2, hasPoint) := match r1 with
        | '.' :: r => let (a, b) := digitsWhile isHexChar r; (a, b, true)
        | _ => ([], r1, false)
      match r2 with
      | p :: r3 =>
        if p == 'p' || p == 'P' then
          if d1.isEmpty && d2.isEmpty then
            throw ("lex.bad-number", s!"hexadecimal floating constant '{s}' has no digits")
          let (sign, r4) := match r3 with
            | '+' :: r => (1, r)
            | '-' :: r => (-1, r)
            | r => (1, r)
          let (ed, suf) := digitsWhile Char.isDigit r4
          if ed.isEmpty then
            throw ("lex.bad-number", s!"exponent of '{s}' has no digits")
          let e : Int := sign * (natOf 10 ed : Int)
          let (fs, im) ← floatSuffix (String.ofList suf)
          return .float { hex := true, mantissa := natOf 16 (d1 ++ d2),
                          exponent := e - 4 * (d2.length : Int), suffix := fs, imaginary := im }
        else if hasPoint then
          throw ("lex.bad-number", s!"hexadecimal floating constant '{s}' requires an exponent")
        else
          if d1.isEmpty then throw ("lex.bad-number", s!"invalid integer constant '{s}'")
          intOf .hex (natOf 16 d1) (String.ofList r2)
      | [] =>
        if hasPoint then
          throw ("lex.bad-number", s!"hexadecimal floating constant '{s}' requires an exponent")
        if d1.isEmpty then throw ("lex.bad-number", s!"invalid integer constant '{s}'")
        intOf .hex (natOf 16 d1) ""
    else if x == 'b' || x == 'B' then
      -- Binary constants outside C23 and the GNU dialects are tagged by the
      -- lexer (see `Token.gnuOnly`), not rejected here.
      let (d1, r1) := digitsWhile (fun c => c == '0' || c == '1') rest
      if d1.isEmpty then throw ("lex.bad-number", s!"invalid binary constant '{s}'")
      if r1.head?.any Char.isDigit then
        throw ("lex.bad-number", s!"invalid digit in binary constant '{s}'")
      intOf .binary (natOf 2 d1) (String.ofList r1)
    else decimalOrOctal s cs
  | _ => decimalOrOctal s cs
where
  decimalOrOctal (s : String) (cs : List Char) : Except (String × String) TokKind := do
    let digitsWhile (p : Char → Bool) (l : List Char) : List Char × List Char :=
      (l.takeWhile p, l.dropWhile p)
    let natOf (radix : Nat) (ds : List Char) : Nat :=
      ds.foldl (fun acc c => acc * radix + (c.toNat - 48)) 0
    let (d1, r1) := digitsWhile Char.isDigit cs
    let isFloat := match r1 with
      | '.' :: _ => true
      | c :: _ => c == 'e' || c == 'E'
      | [] => false
    if isFloat then
      let (d2, r2) := match r1 with
        | '.' :: r => digitsWhile Char.isDigit r
        | r => ([], r)
      if d1.isEmpty && d2.isEmpty then throw ("lex.bad-number", s!"invalid constant '{s}'")
      let (e, suf) ← match r2 with
        | c :: r3 =>
          if c == 'e' || c == 'E' then do
            let (sign, r4) := match r3 with
              | '+' :: r => ((1 : Int), r)
              | '-' :: r => (-1, r)
              | r => (1, r)
            let (ed, suf) := digitsWhile Char.isDigit r4
            if ed.isEmpty then throw ("lex.bad-number", s!"exponent of '{s}' has no digits")
            pure (sign * (natOf 10 ed : Int), suf)
          else pure ((0 : Int), r2)
        | [] => pure (0, [])
      let (fs, im) ← floatSuffixOf s (String.ofList suf)
      return .float { hex := false, mantissa := natOf 10 (d1 ++ d2),
                      exponent := e - (d2.length : Int), suffix := fs, imaginary := im }
    else
      let suf := String.ofList r1
      let mkInt (base : IntBase) (v : Nat) : Except (String × String) TokKind :=
        match parseIntSuffix suf with
        | some (u, l) => pure (.int { value := v, base, unsigned := u, long := l })
        | none =>
          -- A universal character name is never part of a suffix: GCC's
          -- invalid suffix for `1\u00e9i` and `1wb\u00e9` too.
          if suf.contains '\\' then
            throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on integer constant '{s}'")
          else if suf.contains 'i' || suf.contains 'j' then
            throw ("unsupported.complex", s!"integer imaginary constant '{s}' is not supported")
          else if suf.toLower.startsWith "wb" || suf.toLower.startsWith "uwb" then
            throw ("unsupported.bitint", s!"'_BitInt' constant '{s}' is not supported")
          else throw ("lex.bad-suffix", s!"invalid suffix '{suf}' on integer constant '{s}'")
      -- A leading `0` makes an octal constant, including a lone `0`
      -- (C11 6.4.4.1: `octal-constant: 0 | octal-constant octal-digit`).
      if d1.head? == some '0' then
        if d1.any (fun c => c == '8' || c == '9') then
          throw ("lex.bad-number", s!"invalid digit in octal constant '{s}'")
        mkInt .octal (d1.foldl (fun acc c => acc * 8 + (c.toNat - 48)) 0)
      else mkInt .decimal (natOf 10 d1)

/-- Whether every digit separator `'` in the spelling `cs` of a
preprocessing number sits between two digits of the digit sequence it
occupies (C23 6.4.4.1, 6.4.4.2): hexadecimal digits in the mantissa of a
hexadecimal constant, decimal digits elsewhere (binary digits are checked
when the constant is evaluated). A separator in the prefix, next to the
point, the exponent marker or its sign, or in a suffix is invalid. -/
def digitSeparatorsValid (cs : List Char) : Bool :=
  let (hex, binary, body) : Bool × Bool × List Char := match cs with
    | '0' :: x :: r =>
      if x == 'x' || x == 'X' then (true, false, r)
      else if x == 'b' || x == 'B' then (false, true, r)
      else (false, false, cs)
    | _ => (false, false, cs)
  let digit : Char → Bool := if hex then isHexChar else Char.isDigit
  -- Separators in a run must have a digit of the run's class on each side.
  let runOk (cls : Char → Bool) (run : List Char) : Bool :=
    let a := run.toArray
    (List.range a.size).all fun i =>
      a[i]! != '\'' || (i > 0 && cls a[i-1]! && i + 1 < a.size && cls a[i+1]!)
  let mantissa := body.takeWhile fun c => digit c || c == '.' || c == '\''
  let rest := body.dropWhile fun c => digit c || c == '.' || c == '\''
  let isExp (c : Char) : Bool :=
    if hex then c == 'p' || c == 'P' else !binary && (c == 'e' || c == 'E')
  let (exponent, suffix) : List Char × List Char := match rest with
    | c :: r =>
      if isExp c then
        let r' := match r with
          | '+' :: r'' | '-' :: r'' => r''
          | _ => r
        -- A separator directly after the marker or sign has no digit before it.
        if r'.head? == some '\'' then (['\''], [])
        else (r'.takeWhile fun c => c.isDigit || c == '\'', r'.dropWhile fun c => c.isDigit || c == '\'')
      else ([], rest)
    | [] => ([], [])
  runOk digit mantissa && runOk Char.isDigit exponent && !suffix.contains '\''

/-- The lexer's state. -/
structure LexState where
  /-- The presumed file of the current line. -/
  file : String
  /-- The presumed line number of the current line. -/
  line : Nat
  /-- Byte index of the start of the current physical line. -/
  lineStart : Nat
  sysHeader : Bool
  /-- The presumed file is a system header by its include context: the
  last line marker that entered or returned to it (flag 1 or 2, or one
  naming another file) had flag 3 (`Token.sysFile`). -/
  sysFile : Bool := false
  tokens : Array Token
  diags : Array LexDiag
  /-- The offsets in the files' texts (`lex`): `base` is subtracted from a
  byte's place in the text to give its offset in its presumed file's text;
  `counted`, the bytes of each presumed file's text before its current
  line, when another file is being read; `content`, whether the current
  line has more than white space. (In the state, which the loop updates in
  place, rather than in variables of their own, #539.) -/
  base : Nat := 0
  counted : Std.HashMap String Nat := {}
  content : Bool := false
  /-- The indices in `diags` of the diagnostics about an escape (or byte)
  in a string literal, at the literal for now: `lex` moves them to the
  token after it (`atNextToken`). -/
  strDiags : Array Nat := #[]
  /-- The first output entry (`lex`'s `outs`) that may be at or after the
  next literal (`lex`'s `escSys`). -/
  siteK : Nat := 0
  /-- The string literals read differently with a system header's rules
  than with the program's (`lexQuoted`): the index of the token, and
  whether it was read with a system header's. `lex` reads one again when
  the token after it and the literals concatenated with it, where its
  diagnostics are, is in the other (`bySiteOfNext`). -/
  sysDep : Array (Nat × Bool) := #[]
  /-- Keep the indices of the literal tokens (`lits`): with `lex`'s `ends`,
  which `withEnds` gives them and the tokens after the string literals. -/
  lits? : Bool := false
  lits : Array Nat := #[]

/-- Whether a pragma is one whose position GCC's parser checks, so that it
may only appear between declarations, statements or members, or before a
sub-statement: `pack`, `weak`, `redefine_extname`, `scalar_storage_order`,
`message`, and the `GCC` pragmas `visibility`, `diagnostic`, `optimize`,
`push_options`, `pop_options`, `reset_options`, `target`, `ivdep`,
`unroll`, `novector` and `pch_preprocess`. GCC ignores every other pragma
(it names no pragma it knows, or is handled by the preprocessor), wherever
it appears. -/
def positionalPragma (text : String) : Bool :=
  let spaced := text.map fun c => if c.isWhitespace then ' ' else c
  let words := (spaced.splitOn " ").filter (!·.isEmpty) |>.map fun w =>
    (w.splitOn "(").headD ""
  match words with
  | w :: rest =>
    ["pack", "weak", "redefine_extname", "scalar_storage_order", "message"].contains w ||
    (w == "GCC" && match rest with
      | w2 :: _ => ["visibility", "diagnostic", "optimize", "push_options", "pop_options",
          "reset_options", "target", "ivdep", "unroll", "novector", "pch_preprocess"].contains w2
      | [] => false)
  | [] => false

/-- The literal elements for the bytes below 0x80, built once. -/
def asciiUnits : Array StrElem := (Array.range 128).map StrElem.unit

/-- Lex `src`. `file` is the initial presumed file name. With `cols` and
`outs`, the text is the built-in preprocessor's, whose `k`-th output entry
(a token, or a `#pragma` line) is at column `cols[k]` (0: its column in the text) and
at the place `outs[k]` in the text (`InternalCpp.packOut`). A token lexed
at exactly that place (the same offset and length) is that output token: it
gets its column and `Token.pp` `k + 1`. Any other token, one the lexer
reads differently from the preprocessor, keeps its column in the text and
has no provenance; see `Frontend.lexPreprocessed`. (A pp-number that is no
constant, `08`, `1é` or `1\u00e9`, is one token, `errorConstant`.) With
`sysHeader`, the text starts in a system header, as after a line marker
with flag 3 (the preprocessor's `#if` reads a character constant of one so,
#626). With `sites` (`InternalCpp.Provenance.sites`, for the same output
entries as `outs`), the escapes of a literal that is an output token are
read with the rules of its expansion site, the file of the outermost macro
name for one produced by macro replacement, rather than of the file it was
spelled in (the line markers' flag), as GCC 14 reads them: a literal from
a system header's macro used in the program is the program's, and one
from the program's macro used in a system header is the header's (#628).
With `ends` (`InternalCpp.Provenance.ends`, for the same output entries),
a literal, and a token after a string literal, that is an output token
produced by an invocation that ends at a `)` in the file gets that place
(`Token.invEnd`), where GCC 14 reports a diagnostic about the literal
(`Token.litAt`, #634; `Frontend.lexPreprocessed` places the lexer's).
With `endSys`, the end of the text is in a system header (`some true`) or
not (`some false`) for the string literals at its end, whose diagnostics
are there, as if the text went on with a token in that context; without,
it is where the text ends. The reconstruction test (`Reconstruct`) lexes a
node's text so, with the context of the token after the node (#654).

Each token's `SrcPos.offset` is its offset in its presumed file's text
(#402): the lines of `src` that the line markers assign to that file, one
after another, without the line markers themselves and without the blank
lines (those with nothing but white space). So the text before a header,
the names of other files and the blank lines that a preprocessor writes to
keep the line numbers (which depend on what it wrote before) do not move a
header's offsets. The lexer counts as it goes: `LexState.base` is
subtracted from a byte's place in `src` to give its offset in its file, and
changes only at the end of a blank line or of a line marker, after the
tokens and diagnostics before it, so each gets its offset as it is made. -/
def lex (d : Dialect) (file : String) (src : String) (cols outs : Array Nat := #[])
    (sysHeader : Bool := false) (sites : Array Nat := #[])
    (ends : Array (Nat × Nat × Nat × Nat) := #[]) (endSys : Option Bool := none) :
    Array Token × Array LexDiag := Id.run do
  let bs := src.toUTF8
  let n := bs.size
  let kws := keywordTable d
  let get (i : Nat) : UInt8 := if i < n then bs[i]! else 0
  -- Whether the escapes of the literal at `start` in the text are read
  -- with a system header's rules: by its expansion site, if it is an
  -- output token with one (`sites`), else by the line markers. Literals
  -- are met in text order, as the output entries are, so `LexState.siteK`
  -- only moves forward.
  let escSys (st : LexState) (start : Nat) : LexState × Bool := Id.run do
    if sites.isEmpty then return (st, st.sysHeader)
    let mut k := st.siteK
    while k < outs.size && outs[k]! / 16777216 < start do k := k + 1
    let st := { st with siteK := k }
    if k < outs.size && outs[k]! / 16777216 == start then
      let s := sites[k]?.getD 0
      if s ≥ 2 then return (st, s % 2 == 1)
    return (st, st.sysHeader)
  let mut st : LexState :=
    { file, line := 1, lineStart := 0, sysHeader, tokens := #[], diags := #[], lits? := !ends.isEmpty }
  let mut i := 0
  let mut atLineStart := true
  -- `fuel` bounds the loop: every iteration consumes at least one byte.
  for _ in [0:n+1] do
    if i ≥ n then break
    let b := get i
    if b == 10 then
      -- A blank line is not part of its file's text.
      let base := if st.content then st.base else st.base + (i + 1 - st.lineStart)
      i := i + 1
      st := { st with line := st.line + 1, lineStart := i, base, content := false }
      atLineStart := true
      continue
    if isHSpace b then
      -- (The whole run of white space at once, #539.)
      let mut j := i + 1
      while j < n && isHSpace (get j) do j := j + 1
      i := j
      continue
    let here := i
    let pos : SrcPos :=
      { file := st.file, line := max st.line 1, col := i - st.lineStart + 1, offset := i - st.base }
    let push (st : LexState) (k : TokKind) (stop : Nat) : LexState :=
      { st with tokens := st.tokens.push { kind := k, pos, start := here, stop, sysHeader := st.sysHeader, sysFile := st.sysFile } }
    let err (st : LexState) (id msg : String) : LexState :=
      { st with diags := st.diags.push { pos, id, message := msg, start := here } }
    if !st.content then st := { st with content := true }
    -- Directive lines: line markers, `#pragma`, `#ident`. The preprocessor
    -- writes these at column 1; a `#` elsewhere (for example one produced
    -- by macro expansion after leading spaces) is an ordinary punctuator.
    if b == 35 && atLineStart && i == st.lineStart then
      let mut j := i + 1
      while j < n && isHSpace (get j) do j := j + 1
      let mut e := j
      while e < n && get e != 10 do e := e + 1
      let lineText := String.fromUTF8? (bs.extract j e) |>.getD ""
      let mut k := j
      while k < n && isAlpha (get k) do k := k + 1
      let word := String.fromUTF8? (bs.extract j k) |>.getD ""
      if isDigit (get j) || word == "line" then
        -- `# N "file" flags` or `#line N "file"`.
        let mut p := if word == "line" then k else j
        while p < e && isHSpace (get p) do p := p + 1
        let mut num := 0
        let numStart := p
        while p < e && isDigit (get p) do
          num := num * 10 + (get p - 48).toNat
          p := p + 1
        -- A marker needs its line number; a malformed one is reported and
        -- leaves the presumed location unchanged.
        if numStart == p || (p < e && !isHSpace (get p)) then
          st := err st "lex.bad-line-marker" s!"malformed line marker '#{lineText}'"
          i := if e < n then e + 1 else e
          st := { st with line := st.line + 1, lineStart := i, content := false }
          atLineStart := true
          continue
        while p < e && isHSpace (get p) do p := p + 1
        let mut fname := st.file
        if p < e && get p == 34 then
          -- File name with C escapes.
          let mut q := p + 1
          let mut out : ByteArray := .empty
          while q < e && get q != 34 do
            if get q == 92 && q + 1 < e then
              let c := get (q + 1)
              if c ≥ 48 && c ≤ 55 then
                let mut v := 0
                let mut r := q + 1
                let mut cnt := 0
                while cnt < 3 && r < e && get r ≥ 48 && get r ≤ 55 do
                  v := v * 8 + (get r - 48).toNat
                  r := r + 1
                  cnt := cnt + 1
                out := out.push v.toUInt8
                q := r
              else
                -- GCC writes a newline as `\n` (and `\\`, `\"`); Clang
                -- writes other characters as C escapes too. As
                -- `External.lineMarkerFile?` decodes them.
                let v : UInt8 := match c with
                  | 97 => 7 | 98 => 8 | 102 => 12 | 110 => 10 | 114 => 13
                  | 116 => 9 | 118 => 11 | c => c
                out := out.push v
                q := q + 2
            else
              out := out.push (get q)
              q := q + 1
          fname := String.fromUTF8? out |>.getD fname
          p := q + 1
        let flags := (String.fromUTF8? (bs.extract p e) |>.getD "").splitOn " "
        -- GCC emits `# 0 "file"` for its initial pseudo-lines; positions are
        -- clamped to line 1 below, so every location is valid.
        let sys := flags.contains "3"
        -- A marker that enters or returns to a file (flag 1 or 2), or names
        -- another file, gives the file's include context; one within the
        -- same file (around the expansion of a macro defined in a header of
        -- the other kind) changes only the tokens' own flag.
        let sysFile := if flags.contains "1" || flags.contains "2" || fname != st.file then sys
          else st.sysFile
        -- The marker is not part of any file's text: the text of the file
        -- it names continues after it, from where that file's text stopped.
        let me := if e < n then e + 1 else e
        let counted := st.counted
        st := { st with counted := {} }
        let counted := counted.insert st.file (i - st.base)
        st := { st with file := fname, line := num, sysHeader := sys, sysFile,
                        base := me - (counted.getD fname 0), counted, content := false }
        -- The marker's own newline does not advance the line.
        i := me
        st := { st with lineStart := i }
        atLineStart := true
        continue
      else if word == "pragma" then
        let text := (String.fromUTF8? (bs.extract k e) |>.getD "").trimAscii.toString
        st := push st (.pragma text) e
        i := e
        continue
      else if word == "ident" || word == "sccs" then
        i := e
        continue
      else if word.isEmpty && (j ≥ e) then
        -- A null directive.
        i := e
        continue
      else
        st := err st "lex.directive" s!"unexpected directive '#{lineText}' in preprocessed input"
        i := e
        continue
    atLineStart := false
    -- Comments.
    if b == 47 && get (i + 1) == 42 then
      let mut j := i + 2
      let mut closed := false
      -- Whether the comment's current line has more than white space: a
      -- blank line in it is not part of the file's text either.
      let mut lineContent := true
      while j + 1 < n + 1 && !closed do
        if j + 1 < n && get j == 42 && get (j + 1) == 47 then
          closed := true
          j := j + 2
        else
          if get j == 10 then
            let base := if lineContent then st.base else st.base + (j + 1 - st.lineStart)
            lineContent := false
            st := { st with line := st.line + 1, lineStart := j + 1, base }
          else if !isHSpace (get j) then
            lineContent := true
          j := j + 1
      if !closed then st := err st "lex.unterminated-comment" "unterminated comment"
      i := j
      continue
    if b == 47 && get (i + 1) == 47 then
      let mut j := i + 2
      while j < n && get j != 10 do j := j + 1
      i := j
      continue
    -- Identifiers, keywords and prefixed literals.
    -- A universal character name in an identifier: `\u` or `\U` (also an
    -- incomplete or invalid one, reported below), and in the GNU dialects
    -- GCC 14's delimited and named ones (`\u{e9}`, `\N{...}`), which it
    -- reads there only (in the ISO dialects `\u{` is a stray `\`).
    let ucnAt (k : Nat) : Bool :=
      get k == 92 &&
        (if get (k + 2) == 123 && (get (k + 1) == 117 || get (k + 1) == 78) then
          d.gnu && delimitedUcnLen bs k > 0
        else get (k + 1) == 117 || get (k + 1) == 85)
    -- A character from 0x80 continues an identifier if it may be part of
    -- one (C11 Annex D.1, `utf8IdentLen`); another is a stray character,
    -- as in GCC 14 (#628).
    let utf8At (k : Nat) : Bool := get k ≥ 0x80 && utf8IdentLen bs k > 0
    if isIdStart b || utf8At i || ucnAt i then
      -- A combining mark first (`\u0301`), as GCC 14 (#626).
      if b == 92 || b ≥ 0x80 then
        if let some msg := badIdentStart? bs i d.gnu then st := err st "lex.bad-ident-start" msg
      let mut j := i
      let mut name : ByteArray := .empty
      while j < n && (isIdCont (get j) || utf8At j || ucnAt j) do
        let c := get j
        if c == 92 && get (j + 2) == 123 && (get (j + 1) == 117 || get (j + 1) == 78) then
          -- A delimited or named universal character name (GNU): a valid
          -- `\u{...}` is its character; an invalid one is reported and kept
          -- as written, as the others are below; a named one is not
          -- supported (it needs the names of Unicode).
          let len := delimitedUcnLen bs j
          match ucnValue? bs j len with
          | some v =>
            if validUcn v then
              -- One outside C11 Annex D.1 is an error, as in GCC 14 (#628).
              if let some msg := identUcnProblem? v (spellAt bs j (j + len)) then
                st := err st "lex.bad-ucn" msg
              for x in encodeUtf8 v do name := name.push x
            else
              st := err st "lex.bad-ucn" "invalid universal character name in identifier"
              for t in [0:len] do name := name.push (get (j + t))
          | none =>
            let sp := String.fromUTF8? (bs.extract j (j + len)) |>.getD "\\N{...}"
            st := err st "unsupported.named-escape"
              s!"the named universal character {sp} is not supported"
            for t in [0:len] do name := name.push (get (j + t))
          j := j + len
        else if c == 92 then
          -- A universal character name.
          let len := if get (j + 1) == 117 then 4 else 8
          let mut v := 0
          let mut good := true
          for t in [0:len] do
            let h := get (j + 2 + t)
            if isHexDigit h then v := v * 16 + hexVal h else good := false
          if !good || !validUcn v then
            -- Reported, and kept as written (its hex digits too), so the
            -- rest is the same identifier, as in GCC (#583): `a\u0001b` is
            -- one, and `\u0001` alone is one.
            st := err st "lex.bad-ucn" "invalid universal character name in identifier"
            name := name.push c |>.push (get (j + 1))
            j := j + 2
            let mut t := 0
            while t < len && isHexDigit (get j) do
              name := name.push (get j)
              j := j + 1
              t := t + 1
          else
            -- One outside C11 Annex D.1 is an error, as in GCC 14 (#628).
            if let some msg := identUcnProblem? v (spellAt bs j (j + 2 + len)) then
              st := err st "lex.bad-ucn" msg
            for x in encodeUtf8 v do name := name.push x
            j := j + 2 + len
        else if c ≥ 0x80 then
          match decodeUtf8 bs j with
          | some (_, len) =>
            for t in [0:len] do name := name.push (get (j + t))
            j := j + len
          | none =>
            st := err st "lex.bad-utf8" "invalid UTF-8 in identifier"
            name := name.push 63
            j := j + 1
        else
          name := name.push c
          j := j + 1
      if j == i then j := i + 1  -- unreachable: guarantees progress
      let s := String.fromUTF8? name |>.getD "?"
      -- Encoding prefixes of literals.
      let nextQ := get j
      let pfx? : Option EncPrefix :=
        if nextQ == 34 || nextQ == 39 then
          match s with
          | "L" => some .wide
          -- C11's prefixes; in `c99` GCC lexes them as identifiers.
          | "u" => if d.hasUnicodeLiterals then some .utf16 else none
          | "U" => if d.hasUnicodeLiterals then some .utf32 else none
          | "u8" => if d.hasUnicodeLiterals then some .utf8 else none
          | _ => none
        else none
      match pfx? with
      | some pfx =>
        i := j
        -- Fall through to the literal code below, with the prefix.
        let (st', sys) := escSys st here
        let (st', i') := lexQuoted d bs i pfx pos here sys st'
        st := st'
        i := i'
      | none =>
        let kind := match kws.get? s with
          | some k => TokKind.kw k
          | none => .ident s
        if !d.hasC11 && !d.gnu && c11Keywords.contains s then
          -- A C11 keyword in `c99`: GCC accepts it, and `-pedantic`
          -- diagnoses it ("ISO C99 does not support"), except under
          -- `__extension__` and in a system header (see `Token.gnuOnly`).
          let g := some ("dialect.c11-keyword",
            s!"'{s}' is a C11 keyword: ISO C99 does not support it (it requires -std=c11, a GNU dialect or '__extension__')")
          st := { st with tokens := st.tokens.push { kind, pos, start := here, stop := j, sysHeader := st.sysHeader, sysFile := st.sysFile, gnuOnly := g } }
        else st := push st kind j
        i := j
      continue
    -- Character constants and string literals without a prefix.
    if b == 34 || b == 39 then
      let (st', sys) := escSys st here
      let (st', i') := lexQuoted d bs i .none pos here sys st'
      st := st'
      i := i'
      continue
    -- Preprocessing numbers.
    if isDigit b || (b == 46 && isDigit (get (i + 1))) then
      let mut j := i + 1
      let mut text : ByteArray := ByteArray.empty.push b
      let mut hasSep := false
      while j < n && (isIdCont (get j) || utf8At j || get j == 46 ||
          ((get j == 43 || get j == 45) &&
            (let p := get (j - 1); p == 101 || p == 69 || p == 112 || p == 80)) ||
          (get j == 39 && (isIdCont (get (j + 1)) || utf8At (j + 1))) ||
          (get j == 92 && ucnLen bs j d.gnu > 0)) do
        if get j == 39 then
          -- A digit separator (C23 6.4.4.1), validated below.
          hasSep := true
          j := j + 1
        else if get j == 92 then
          -- A universal character name continues the pp-number (C11
          -- 6.4.8), as in GCC (`1\u00e9` is one, with an invalid suffix),
          -- kept as written; in the GNU dialects, so do GCC 14's delimited
          -- and named ones (`1\u{e9}`). One that is not valid in an
          -- identifier (also one outside C11 Annex D.1, #628) is also
          -- reported, as GCC reports it.
          let len := ucnLen bs j d.gnu
          if let some msg := (ucnValue? bs j len).bind (identUcnProblem? · (spellAt bs j (j + len))) then
            st := err st "lex.bad-ucn" msg
          for t in [0:len] do text := text.push (get (j + t))
          j := j + len
        else if get j ≥ 0x80 then
          -- A UTF-8 character that may be part of an identifier (C11
          -- Annex D.1), whole (#628).
          let len := max 1 (utf8IdentLen bs j)
          for t in [0:len] do text := text.push (get (j + t))
          j := j + len
        else
          text := text.push (get j)
          j := j + 1
      let s := String.fromUTF8? text |>.getD "0"
      let badSep := hasSep && (d.std != .c23 ||
        !digitSeparatorsValid (String.fromUTF8? (bs.extract i j) |>.getD "").toList)
      if badSep then
        st := err st "lex.digit-separator" s!"invalid digit separator in '{s}' (C23 only, between digits)"
        st := push st errorConstant j
      else
        match parsePPNumber d s with
        | .ok k =>
          match k with
          | .int { base := .binary, .. } =>
            if d.gnu || d.std == .c23 then st := push st k j
            else
              let g := some ("lex.binary-constant",
                s!"binary constant '{s}' requires C23, a GNU dialect or '__extension__'")
              let t : Token := { kind := k, pos, start := here, stop := j, sysHeader := st.sysHeader, sysFile := st.sysFile, gnuOnly := g }
              st := { st with tokens := st.tokens.push t }
          | .float { imaginary := true, .. } =>
            if d.gnu then st := push st k j
            else
              let g := some ("lex.imaginary-constant",
                s!"imaginary constant '{s}' requires a GNU dialect or '__extension__'")
              let t : Token := { kind := k, pos, start := here, stop := j, sysHeader := st.sysHeader, sysFile := st.sysFile, gnuOnly := g }
              st := { st with tokens := st.tokens.push t }
          | _ => st := push st k j
        | .error (id, msg) =>
          st := err st id msg
          st := push st errorConstant j
      i := j
      continue
    -- Punctuators, longest match first.
    let c1 := get (i + 1)
    let c2 := get (i + 2)
    let c3 := get (i + 3)
    let p3? : Option Punct :=
      if b == 46 && c1 == 46 && c2 == 46 then some .ellipsis
      else if b == 60 && c1 == 60 && c2 == 61 then some .shlAssign
      else if b == 62 && c1 == 62 && c2 == 61 then some .shrAssign
      else none
    -- `%:%:` is the digraph for `##`.
    if b == 37 && c1 == 58 && c2 == 37 && c3 == 58 then
      st := push st (.punct .hashhash) (i + 4)
      i := i + 4
      continue
    match p3? with
    | some p =>
      st := push st (.punct p) (i + 3)
      i := i + 3
      continue
    | none => pure ()
    let p2? : Option Punct :=
      match b.toNat, c1.toNat with
      | 45, 62 => some .arrow    -- ->
      | 43, 43 => some .inc
      | 45, 45 => some .dec
      | 60, 60 => some .shl
      | 62, 62 => some .shr
      | 60, 61 => some .le
      | 62, 61 => some .ge
      | 61, 61 => some .eqeq
      | 33, 61 => some .ne
      | 38, 38 => some .ampamp
      | 124, 124 => some .pipepipe
      | 42, 61 => some .mulAssign
      | 47, 61 => some .divAssign
      | 37, 61 => some .modAssign
      | 43, 61 => some .addAssign
      | 45, 61 => some .subAssign
      | 38, 61 => some .andAssign
      | 94, 61 => some .xorAssign
      | 124, 61 => some .orAssign
      | 35, 35 => some .hashhash
      | 58, 58 => if d.std == .c23 then some .coloncolon else none
      | 60, 58 => some .lbracket  -- <:
      | 58, 62 => some .rbracket  -- :>
      | 60, 37 => some .lbrace    -- <%
      | 37, 62 => some .rbrace    -- %>
      | 37, 58 => some .hash      -- %:
      | _, _ => none
    match p2? with
    | some p =>
      st := push st (.punct p) (i + 2)
      i := i + 2
      continue
    | none => pure ()
    let p1? : Option Punct :=
      match b.toNat with
      | 91 => some .lbracket | 93 => some .rbracket | 40 => some .lparen
      | 41 => some .rparen | 123 => some .lbrace | 125 => some .rbrace
      | 46 => some .dot | 38 => some .amp | 42 => some .star | 43 => some .plus
      | 45 => some .minus | 126 => some .tilde | 33 => some .bang | 47 => some .slash
      | 37 => some .percent | 60 => some .lt | 62 => some .gt | 94 => some .caret
      | 124 => some .pipe | 63 => some .question | 58 => some .colon | 59 => some .semi
      | 61 => some .assign | 44 => some .comma | 35 => some .hash
      | _ => none
    match p1? with
    | some p =>
      st := push st (.punct p) (i + 1)
      i := i + 1
    | none =>
      -- A UTF-8 character that may not be part of an identifier (C11 Annex
      -- D.1: U+00A0) is one stray character, as in GCC 14 (#628).
      let (cp, len) := if b ≥ 0x80 then (decodeUtf8 bs i).getD (0, 1) else (0, 1)
      let shown := if b ≥ 32 && b < 127 then s!"'{Char.ofNat b.toNat}'"
        else if len > 1 then s!"'{Char.ofNat cp}' (U+{(String.ofList (Nat.toDigits 16 cp)).toUpper})"
        else s!"byte 0x{String.ofList (Nat.toDigits 16 b.toNat)}"
      st := err st "lex.stray-character" s!"stray {shown} in program"
      i := i + len
  -- A last line of white space alone, without a newline, is blank too.
  let base := if !st.content && st.lineStart < i then st.base + (i - st.lineStart) else st.base
  let eofPos : SrcPos := { file := st.file, line := max st.line 1, col := i - st.lineStart + 1, offset := i - base }
  if !st.sysDep.isEmpty then st := bySiteOfNext d bs outs sites (endSys.getD st.sysHeader) st
  if !st.strDiags.isEmpty then
    st := { st with diags := atNextToken st.tokens eofPos i st.diags st.strDiags }
  if !outs.isEmpty then
    st := { st with tokens := withCols cols outs st.tokens, diags := diagCols cols outs st.diags }
    if !ends.isEmpty then st := { st with tokens := withEnds ends st.lits st.tokens }
  let toks := st.tokens.push { kind := .eof, pos := eofPos, start := i, sysHeader := st.sysHeader, sysFile := st.sysFile }
  return (toks, st.diags)
where
  /-- A string literal, or a pragma that GCC ignores wherever it is
  (`positionalPragma`), which the parser takes out of the stream: the
  literals on either side of one are concatenated (`atNextToken`). -/
  concatenated (k : TokKind) : Bool :=
    match k with
    | .str _ => true
    | .pragma text => !positionalPragma text
    | _ => false
  /-- Move each diagnostic about an escape (or byte) in a string literal,
  the diagnostics `ds` at the indices `idx` (in text order; each at its
  literal), to the first token after the literal and the string literals
  that follow it (and the pragmas the parser ignores between them,
  `concatenated`), which are concatenated with it: there GCC 14 reports it
  (also through a macro or a line splice, where that token's place is
  exact as the place of a byte inside a literal is not), or to the end of
  the text (`eof`, at `eofStart`). A literal that is no token (an
  unterminated one) keeps its diagnostics. The diagnostics stay in text
  order, as `diagCols` reads them. -/
  atNextToken (toks : Array Token) (eof : SrcPos) (eofStart : Nat) (ds : Array LexDiag)
      (idx : Array Nat) : Array LexDiag := Id.run do
    let mut ds := ds
    let mut t := 0
    -- The token after the run of literals the last one moved was in: the
    -- literals of a run share it, so each token is passed once.
    let mut u := 0
    let mut moved := false
    for di in idx do
      let d := ds[di]!
      while t < toks.size && toks[t]!.start < d.start do t := t + 1
      if t < toks.size && toks[t]!.start == d.start && toks[t]!.kind matches .str _ then
        if u ≤ t then
          u := t + 1
          while u < toks.size && concatenated toks[u]!.kind do u := u + 1
        let (pos, start) := if h : u < toks.size then (toks[u].pos, toks[u].start) else (eof, eofStart)
        ds := ds.set! di { d with pos, start }
        moved := true
    -- Back in text order (a stray character, which is no token, may be
    -- between the literal and the token after it).
    if moved && !(List.range (ds.size - 1)).all (fun k => ds[k]!.start ≤ ds[k + 1]!.start) then
      ds := ArraySort.mergeSortBy (fun a b => a.start < b.start) ds
    return ds
  /-- Whether the token at `start` in the text is in a system header, for
  the escapes of a literal whose diagnostics are there: by its expansion
  site, if it is an output token with one (`sites`, for the entries
  `outs`), else by the line markers' flag `flag` (`escSys`). -/
  siteSys (outs sites : Array Nat) (start : Nat) (flag : Bool) : Bool := Id.run do
    if sites.isEmpty then return flag
    -- The entries are in text order: the first that starts at or after it.
    let mut lo := 0
    let mut hi := outs.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if outs[mid]! / 16777216 < start then lo := mid + 1 else hi := mid
    if lo < outs.size && outs[lo]! / 16777216 == start then
      let s := sites[lo]?.getD 0
      if s ≥ 2 then return s % 2 == 1
    return flag
  /-- Read again, with the other rules, each string literal that is read
  differently with a system header's rules than with the program's
  (`LexState.sysDep`) and was read with those of the other context than
  that of the token after it and the literals concatenated with it (or of
  the end of the text), where GCC 14 reports its diagnostics, so that
  GCC 14 suppresses them as in a system header exactly when that place is
  in one (by its expansion site with the built-in preprocessor, by the
  line markers' flag without, as GCC 14 reads its own preprocessed output,
  #634); at the end of the text, `atEnd` (`lex`'s `endSys`). Its
  diagnostics are replaced, and stay in text order. -/
  bySiteOfNext (d : Dialect) (bs : ByteArray) (outs sites : Array Nat) (atEnd : Bool)
      (st : LexState) : LexState := Id.run do
    let toks := st.tokens
    let mut st := st
    let mut redo : Array (Nat × Bool) := #[]
    -- The token after the run of literals the last one was in, and its
    -- context: the literals of a run share it (`LexState.sysDep` is in
    -- order), so each token is passed once, as in `atNextToken`.
    let mut u := 0
    let mut here := st.sysHeader
    for (ti, sys) in st.sysDep do
      if u ≤ ti then
        u := ti + 1
        while u < toks.size && concatenated toks[u]!.kind do u := u + 1
        here := match toks[u]? with
          | some t => siteSys outs sites t.start t.sysHeader
          | none => atEnd
      if here != sys then redo := redo.push (ti, here)
    if redo.isEmpty then return st
    -- The diagnostics, each with whether it is about a string literal
    -- (`LexState.strDiags`).
    let strSet : Std.HashSet Nat := st.strDiags.foldl (·.insert ·) {}
    let mut tokens := st.tokens
    -- The literals read again, by their place in the text, and their new
    -- diagnostics, which replace theirs once all are read.
    let mut redone : Std.HashSet Nat := {}
    let mut added : Array (LexDiag × Bool) := #[]
    for (ti, ctx) in redo do
      let t := tokens[ti]!
      let .str s := t.kind | continue
      -- The opening quote, after the prefix.
      let mut qi := t.start
      while qi < t.stop && bs[qi]! != 34 do qi := qi + 1
      let scratch : LexState := { st with tokens := #[], diags := #[], strDiags := #[], sysDep := #[] }
      let (r, _) := lexQuoted d bs qi s.pfx t.pos t.start ctx scratch
      let some nt := r.tokens[0]? | continue
      tokens := tokens.set! ti { t with kind := nt.kind, gnuOnly := nt.gnuOnly }
      redone := redone.insert t.start
      added := added ++ r.diags.map (·, true)
    let ds : Array (LexDiag × Bool) := (st.diags.mapIdx fun k x => (x, strSet.contains k)).filter
      (fun (x, str) => !(str && x.lit && redone.contains x.start))
    let ds := ds ++ added
    let sorted := ArraySort.mergeSortBy (fun a b => a.1.start < b.1.start) ds
    let mut strDiags := #[]
    for h : k in [0:sorted.size] do
      if sorted[k].2 then strDiags := strDiags.push k
    return { st with tokens, diags := sorted.map (·.1), strDiags, sysDep := #[] }
  /-- Join the tokens to the preprocessor's output tokens by their place in
  the text (both are in text order): correct the column of each token that
  is an output token, and set its `Token.pp`. -/
  withCols (cols outs : Array Nat) (toks : Array Token) : Array Token := Id.run do
    let mut toks := toks
    let mut k := 0
    for i in [0:toks.size] do
      let t := toks[i]!
      if t.kind matches .eof then continue
      let here := 16777216 * t.start
      while k < outs.size && outs[k]! < here do k := k + 1
      if k < outs.size && outs[k]! == here + min (t.stop - t.start) 16777215 then
        toks := toks.set! i default
        let col := cols[k]?.getD 0
        let t := if col != 0 && col != t.pos.col then { t with pos := { t.pos with col } } else t
        toks := toks.set! i { t with pp := k + 1 }
        k := k + 1
    return toks
  /-- Give each literal, the tokens `lits` (in order), and each token after
  a string literal (and the pragmas after it), that is an output token
  (`Token.pp`) produced by an invocation that ends at a `)` in the file,
  where it ends (`ends`, `Token.invEnd`). Only these tokens are read. -/
  withEnds (ends : Array (Nat × Nat × Nat × Nat)) (lits : Array Nat) (toks : Array Token) :
      Array Token := Id.run do
    let mut toks := toks
    for ti in lits do
      let some t := toks[ti]? | continue
      if t.pp != 0 then
        if let some e := endOf ends (t.pp - 1) then toks := toks.set! ti { t with invEnd := some e }
      if t.kind matches .str _ then
        let mut u := ti + 1
        while u < toks.size && toks[u]!.kind matches .pragma _ do u := u + 1
        if let some n := toks[u]? then
          if n.pp != 0 && !(n.kind matches .str _) then
            if let some e := endOf ends (n.pp - 1) then toks := toks.set! u { n with invEnd := some e }
    return toks
  /-- The place of the output entry `k` in `ends` (`Token.invEnd`): the
  runs are in order, and do not overlap. -/
  endOf (ends : Array (Nat × Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat) := Id.run do
    -- The first run that does not end before `k`.
    let mut lo := 0
    let mut hi := ends.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if ends[mid]!.2.1 < k then lo := mid + 1 else hi := mid
    match ends[lo]? with
    | some (k0, _, line, col) => return if k0 ≤ k then some (line, col) else none
    | none => return none
  /-- Join the diagnostics to the preprocessor's output tokens they are in
  (both are in text order), as `withCols` joins the tokens: a diagnostic
  in an output token gets `LexDiag.pp`, and, at its start, its column. -/
  diagCols (cols outs : Array Nat) (ds : Array LexDiag) : Array LexDiag := Id.run do
    let mut ds := ds
    let mut k := 0
    for i in [0:ds.size] do
      let d := ds[i]!
      -- Past the output tokens that start before the diagnostic and end
      -- at or before it.
      while k < outs.size && outs[k]! / 16777216 < d.start &&
          outs[k]! / 16777216 + outs[k]! % 16777216 ≤ d.start do
        k := k + 1
      if k < outs.size then
        let first := outs[k]! / 16777216
        if first == d.start then
          let col := cols[k]?.getD 0
          let d := if col != 0 && col != d.pos.col then { d with pos := { d.pos with col } } else d
          ds := ds.set! i { d with pp := k + 1 }
        else if first < d.start then ds := ds.set! i { d with pp := k + 1 }
    return ds
  /-- The element for a source byte below 0x80, shared rather than allocated
  for each occurrence. -/
  asciiUnit (c : UInt8) : StrElem := asciiUnits[c.toNat]!
  /-- Push the element of each byte of the run of plain bytes from `j` (below
  0x80, and not the quote `q`, a backslash or a newline) to `elems`, and
  return the index after it, with `elems`. Most of a literal is such runs:
  they are lexed here rather than one byte per round of `lexQuoted`'s loop,
  whose state for the escapes is rebuilt on every round. -/
  asciiRun (bs : ByteArray) (q : UInt8) (j : Nat) (elems : Array StrElem) :
      Nat × Array StrElem :=
    if h : j < bs.size then
      let c := bs[j]
      if c < 0x80 && c != q && c != 92 && c != 10 then asciiRun bs q (j + 1) (elems.push (asciiUnit c))
      else (j, elems)
    else (j, elems)
  termination_by bs.size - j
  /-- A diagnostic about an escape (or byte) in the literal whose token is
  at `pos` and at `start` in the text, where GCC 14 reports it (#625): at
  the literal for a character constant (`str` false); for a string
  literal, at the token after it, where `lex` moves it
  (`LexState.strDiags`, `atNextToken`). -/
  errAtPos (pos : SrcPos) (start : Nat) (str : Bool) (st : LexState) (id msg : String) : LexState :=
    let st := if str then { st with strDiags := st.strDiags.push st.diags.size } else st
    { st with diags := st.diags.push { pos, id, message := msg, start, lit := true } }
  /-- The message about the universal character name `spell` of value `v`
  in a literal that is not valid (`validUcn`). One from U+110000 to
  U+7FFFFFFF is outside the UCS codespace: GCC 14 accepts it with a warning
  in the GNU dialects (in the ISO dialects its -pedantic-errors rejects it),
  which the frontend does not, as that warning is not among PLAN.md's
  (docs/DIALECTS.md, *Escape sequences*, #628). -/
  badUcnMessage (v : Nat) (spell : String) : String :=
    if 0x110000 ≤ v && v ≤ 0x7FFFFFFF then s!"{spell} is outside the UCS codespace"
    else "invalid universal character name"
  /-- The bytes from `a` to `b` in `bs`, as written (for a diagnostic). -/
  spellAt (bs : ByteArray) (a b : Nat) : String := String.fromUTF8? (bs.extract a b) |>.getD "\\"
  /-- Lex a character constant or string literal whose opening quote is at
  `i`; with `sys`, its escapes are read with a system header's rules (`lex`'s
  `escSys`). -/
  lexQuoted (d : Dialect) (bs : ByteArray) (i : Nat) (pfx : EncPrefix) (pos : SrcPos) (start : Nat)
      (sys : Bool) (st : LexState) : LexState × Nat := Id.run do
    let n := bs.size
    let get (k : Nat) : UInt8 := if k < n then bs[k]! else 0
    let q := get i
    let isChar := q == 39
    let mut st := st
    let err (st : LexState) (id msg : String) : LexState :=
      { st with diags := st.diags.push { pos, id, message := msg, start } }
    if isChar && pfx == .utf8 && d.std != .c23 then
      st := err st "lex.u8-char" "'u8' character constants require C23"
    let mut j := i + 1
    -- At most one element per source byte up to the closing quote or the
    -- end of the line: reserve that much, so that a long literal costs one
    -- pointer per element rather than the slack of repeated doubling.
    let mut bound := 0
    let mut scan := j
    while scan < n && get scan != q && get scan != 10 do
      scan := scan + (if get scan == 92 then 2 else 1)
      bound := bound + 1
    let mut elems : Array StrElem := Array.mkEmpty bound
    let mut closed := false
    let mut bad := false
    -- The first GNU escape outside the GNU dialects (see `Token.gnuOnly`),
    -- as written: `\e`, `\E`, `\(`, `\[`, `\{`, `\%`, and GCC 14's
    -- delimited escapes `\o{...}`, `\x{...}` and `\u{...}`. GCC 14 accepts
    -- them, and `-pedantic` diagnoses them except under `__extension__` and
    -- in a system header.
    let mut gnuEscape : Option String := none
    -- The literal is read differently with a system header's rules (an
    -- unknown escape, `\` and a character from 0x80, a GNU escape).
    let mut dep := false
    while j < n && !closed do
      let c := get j
      if c == q then
        closed := true
        j := j + 1
      else if c == 10 then
        break
      else if c == 92 then
        let e := get (j + 1)
        let simple : Option Nat :=
          match e.toNat with
          | 39 => some 39 | 34 => some 34 | 63 => some 63 | 92 => some 92
          | 97 => some 7 | 98 => some 8 | 102 => some 12 | 110 => some 10
          | 114 => some 13 | 116 => some 9 | 118 => some 11
          | 101 | 69 => some 27   -- GNU \e (tagged below outside the GNU dialects)
          | 40 | 91 | 123 | 37 => some e.toNat   -- GNU \( \[ \{ \% (likewise)
          | _ => none
        match simple with
        | some v =>
          if (e == 101 || e == 69 || e == 40 || e == 91 || e == 123 || e == 37) && !d.gnu &&
              gnuEscape.isNone then
            gnuEscape := some (spellAt bs j (j + 2))
          elems := elems.push (.unit v)
          j := j + 2
        | none =>
          if e ≥ 48 && e ≤ 55 then
            let mut v := 0
            let mut k := j + 1
            let mut cnt := 0
            while cnt < 3 && get k ≥ 48 && get k ≤ 55 do
              v := v * 8 + (get k - 48).toNat
              k := k + 1
              cnt := cnt + 1
            elems := elems.push (.unit v)
            j := k
          else if (e == 120 || e == 111 || e == 117) && get (j + 2) == 123 then
            -- GCC 14's delimited escapes, in every dialect: `\o{...}` (octal),
            -- `\x{...}` (hexadecimal) and `\u{...}` (a universal character
            -- name), with one or more digits. A value out of range for the
            -- code unit is as for `\x` (`const.escape-out-of-range`).
            let digit (b : UInt8) := if e == 111 then b ≥ 48 && b ≤ 55 else isHexDigit b
            let mut v := 0
            let mut k := j + 3
            let ucn := e == 117
            while k < n && digit (get k) do
              v := v * (if e == 111 then 8 else 16) + hexVal (get k)
              -- (A universal character name above U+7FFFFFFF is invalid
              -- whatever its digits: the work stays linear in them.)
              if ucn then v := min v 0x80000000
              k := k + 1
            let what := if ucn then "lex.bad-ucn" else "lex.bad-escape"
            if get k != 125 || k ≥ n then
              st := errAtPos pos start (!isChar) st what
                s!"'\\{Char.ofNat e.toNat}\{' not terminated with '}' after {spellAt bs j k}"
              bad := true
              j := k
            else if k == j + 3 then
              st := errAtPos pos start (!isChar) st what "empty delimited escape sequence"
              bad := true
              j := k + 1
            else if ucn && !validUcn v then
              st := errAtPos pos start (!isChar) st "lex.bad-ucn" (badUcnMessage v (spellAt bs j (k + 1)))
              bad := true
              j := k + 1
            else
              if !d.gnu && gnuEscape.isNone then gnuEscape := some (spellAt bs j (k + 1))
              elems := elems.push (if ucn && v ≥ 0x80 then .codePoint v else .unit v)
              j := k + 1
          else if e == 111 then
            st := errAtPos pos start (!isChar) st "lex.bad-escape" "'\\o' not followed by '{'"
            bad := true
            j := j + 2
          else if e == 78 then
            -- A named universal character name, `\N{...}`: GCC 14 accepts it
            -- in every dialect, and the frontend does not support it (it
            -- needs the names of Unicode), as in a `#line` file name.
            let mut k := j + 2
            if get k == 123 then
              k := k + 1
              while k < n && isUcnNameChar (get k) do k := k + 1
            if get (j + 2) != 123 then
              st := errAtPos pos start (!isChar) st "lex.bad-escape" "'\\N' not followed by '{'"
              j := j + 2
            else if get k != 125 || k ≥ n then
              st := errAtPos pos start (!isChar) st "lex.bad-escape" s!"'\\N\{' not terminated with '}' after {spellAt bs j k}"
              j := k
            else if k == j + 3 then
              st := errAtPos pos start (!isChar) st "lex.bad-escape" "empty named universal character escape sequence"
              j := k + 1
            else
              st := errAtPos pos start (!isChar) st "unsupported.named-escape"
                s!"the named universal character {spellAt bs j (k + 1)} is not supported"
              j := k + 1
            bad := true
          else if e == 120 then
            let mut v := 0
            let mut k := j + 2
            while k < n && isHexDigit (get k) do
              v := v * 16 + hexVal (get k)
              k := k + 1
            if k == j + 2 then
              st := errAtPos pos start (!isChar) st "lex.bad-escape" "\\x used with no following hex digits"
              bad := true
            elems := elems.push (.unit v)
            j := k
          else if e == 117 || e == 85 then
            let len := if e == 117 then 4 else 8
            let mut v := 0
            let mut good := true
            for t in [0:len] do
              let h := get (j + 2 + t)
              if isHexDigit h then v := v * 16 + hexVal h else good := false
            if !good || !validUcn v then
              st := errAtPos pos start (!isChar) st "lex.bad-ucn"
                (if good then badUcnMessage v (spellAt bs j (j + 2 + len)) else "invalid universal character name")
              bad := true
              j := j + 2
            else
              elems := elems.push (if v < 0x80 then .unit v else .codePoint v)
              j := j + 2 + len
          else if sys && j + 1 < n && e != 10 && e < 0x80 then
            -- An unknown escape in a system header: GCC 14 gives no
            -- diagnostic there (elsewhere it warns, in every dialect) and
            -- takes the character itself. (Not a malformed `\o` or `\N`,
            -- above, which GCC 14 rejects even in a system header.)
            elems := elems.push (.unit e.toNat)
            dep := true
            j := j + 2
          else
            -- A character from 0x80 after the backslash is read whole: in a
            -- system header, in a literal without a prefix or with `u8`, as
            -- in GCC 14, it is that character (`"\é"` is `"é"`, #626); with
            -- another prefix GCC 14 rejects it there too.
            let (cp, len) := if e ≥ 0x80 then (decodeUtf8 bs (j + 1)).getD (0, 1) else (0, 1)
            if sys && len > 1 && (pfx == .none || pfx == .utf8) then
              elems := elems.push (.codePoint cp)
              dep := true
            else
              if (j + 1 < n && e != 10 && e < 0x80) || (len > 1 && (pfx == .none || pfx == .utf8)) then
                dep := true
              let shown := if e ≥ 32 && e < 127 then s!"\\{Char.ofNat e.toNat}"
                else if len > 1 then "\\" ++ spellAt bs (j + 1) (j + 1 + len) else "\\"
              st := errAtPos pos start (!isChar) st "lex.bad-escape" s!"unknown escape sequence '{shown}'"
              bad := true
            j := j + 1 + len
      else if c ≥ 0x80 then
        match decodeUtf8 bs j with
        | some (cp, len) =>
          elems := elems.push (.codePoint cp)
          j := j + len
        | none =>
          st := errAtPos pos start (!isChar) st "lex.bad-utf8" "invalid UTF-8 in literal"
          bad := true
          j := j + 1
      else
        -- A run of plain bytes, in one call (`asciiRun`).
        let (j', elems') := asciiRun bs q j elems
        elems := elems'
        j := j'
    if !closed then
      st := err st (if isChar then "lex.unterminated-char" else "lex.unterminated-string")
        (if isChar then "missing terminating ' character" else "missing terminating \" character")
      return (st, j)
    -- A literal with an error is still a token, as in GCC, so that the
    -- parser gives no follow-on error where it was written (its value is
    -- never used: the diagnostic makes the unit fail). An unterminated one
    -- is not: GCC too takes the rest of the line for it.
    if isChar && elems.isEmpty then
      if !bad then
        let d : LexDiag := { pos, id := "lex.empty-char", message := "empty character constant", start, lit := true }
        st := { st with diags := st.diags.push d }
      elems := elems.push (.unit 0)
    let kind : TokKind := if isChar then .char { pfx, elems } else .str { pfx, elems }
    -- None with a system header's rules (`sys`), which the parser does not
    -- check again for a literal, whose line markers' flag need not be its
    -- context (`Parser.gnuStep`).
    let gnuOnly := if sys then none else gnuEscape.map fun e =>
        ("lex.bad-escape", s!"the escape sequence '{e}' requires a GNU dialect or '__extension__'")
    if !isChar && (dep || gnuEscape.isSome) then
      st := { st with sysDep := st.sysDep.push (st.tokens.size, sys) }
    if st.lits? then st := { st with lits := st.lits.push st.tokens.size }
    st := { st with tokens := st.tokens.push { kind, pos, start, stop := j, sysHeader := st.sysHeader, sysFile := st.sysFile, gnuOnly } }
    return (st, j)

end LeanCFrontend.Syntax
