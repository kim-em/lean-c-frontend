/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.Token
import LeanCFrontend.Util.Str
import LeanCFrontend.Syntax.Lexer

/-!
# Translation phases 1 to 3

The built-in preprocessor reads a source file as bytes and splits it into
logical lines of preprocessing tokens:

* phase 1: trigraphs are replaced, in the ISO dialects before C23 only (as
  GCC does; C23 removed them). A line ending is `\n`, `\r\n` or a lone
  `\r`;
* phase 2: a backslash followed by a line ending is deleted (a splice). As in
  GCC, white space between the backslash and the line ending is allowed;
* phase 3: comments become white space, and the text is split into
  preprocessing tokens (C11 6.4), longest match first. Header names are
  recognised only after `#include`, `#include_next`, `#import` and
  `#embed`, and inside `__has_include(`, `__has_include_next(` and
  `__has_embed(`.

Each token records its exact location: the physical line where it starts
(mapped to the presumed line by the caller's `#line` offset) and its 1-based
byte column in that line. The spelling of a token that contains a splice or
a trigraph has them removed.

Phases 1 and 2 are done once per file (`Src.ofBytes`), giving a buffer
without trigraphs or splices and tables that map its positions back to
physical lines and columns. Phase 3 then works on that buffer by index. The
functions here are pure.
-/

namespace LeanCFrontend.InternalCpp

/-- What the lexer needs to know about the file being read. -/
structure LexCfg where
  trigraphs : Bool
  /-- C23: digit separators, `::`, `u8` character constants. -/
  c23 : Bool
  /-- The C11 encoding prefixes `u`, `U` and `u8` (not in `c99`, where GCC
  reads them as identifiers). -/
  unicodePrefixes : Bool := true
  /-- A GNU dialect: GCC 14's delimited and named universal character names
  (`\u{e9}`, `\N{...}`) in identifiers and pp-numbers (`ucnEnd?`). -/
  gnu : Bool := false
  /-- The presumed file id given to the tokens. -/
  sfile : Nat
  /-- Presumed line minus physical line (from `#line`). -/
  lineDelta : Int := 0
  sys : Bool := false
  /-- The physical file given to the tokens' spelling ranges (`Tok.ofile`):
  0 for a text that is not a file's. -/
  ofile : Nat := 0
  /-- `Tok.site` of the tokens lexed. -/
  site : Nat := 0
  /-- The text spells bytes that are not UTF-8 with the private-use
  characters of `Str.encodeNonUtf8` (a paste or a `_Pragma` operand of a
  token marked `Tok.nonUtf8`): those characters are identifier characters,
  as the bytes are (`idCharLen`). -/
  encoded : Bool := false

/-- A position in a file's buffer (`Src.buf`) and the physical line
(1-based) of that position. -/
structure LexPos where
  pos : Nat
  line : Nat
  deriving Inhabited, Repr, BEq

/-- A lexical diagnostic, at a physical line and column. -/
structure LexDiag where
  id : String
  msg : String
  line : Nat
  col : Nat
  warning : Bool
  deriving Inhabited, Repr

/-- A logical line. -/
structure LineOut where
  toks : Array Tok
  next : LexPos
  diags : Array LexDiag := #[]
  /-- No line was read: the position was already at the end of the file. -/
  eof : Bool := false
  /-- The line contains an unterminated character constant or string
  literal (diagnosed only in active text, by the caller). -/
  unterminated : Option LexDiag := none
  deriving Inhabited

@[inline] def rawAt (bs : ByteArray) (i : Nat) : UInt8 := if h : i < bs.size then bs[i] else 0

/-- The character that the trigraph `??c` stands for, or 0. -/
def triMap (c : UInt8) : UInt8 :=
  match c.toNat with
  | 61 => 35   -- ??= #
  | 40 => 91   -- ??( [
  | 47 => 92   -- ??/ \
  | 41 => 93   -- ??) ]
  | 39 => 94   -- ??' ^
  | 60 => 123  -- ??< {
  | 33 => 124  -- ??! |
  | 62 => 125  -- ??> }
  | 45 => 126  -- ??- ~
  | _ => 0

@[inline] def isDigitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57
@[inline] def isAlphaB (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122)
/-- An identifier character below 0x80 that may start one. -/
@[inline] def isIdStartB (b : UInt8) : Bool := isAlphaB b || b == 95 || b == 36
@[inline] def isIdContB (b : UInt8) : Bool := isIdStartB b || isDigitB b

/-- The length of the identifier character at `i` in `bs` (one that may
continue an identifier; with `start`, one that may start it), or 0: below
0x80 as `isIdStartB` and `isIdContB`, and from 0x80 as
`Syntax.utf8IdentLen` (a UTF-8 character outside C11 Annex D.1 is no
identifier character, as in GCC 14, #628), but for the characters that
stand for bytes that are not UTF-8 in a spelling lexed again (`enc`: a
paste, `Str.encodeNonUtf8`), which are, as those bytes are. -/
@[inline] def idCharLen (bs : ByteArray) (i : Nat) (start := false) (enc := false) : Nat :=
  let b := rawAt bs i
  if i ≥ bs.size then 0
  else if b < 0x80 then (if (if start then isIdStartB b else isIdContB b) then 1 else 0)
  else if enc && b == 0xF4 then
    match Syntax.decodeUtf8 bs i with
    | some (cp, len) => if cp ≥ 0x10FF80 then len else Syntax.utf8IdentLen bs i
    | none => 1
  else Syntax.utf8IdentLen bs i
@[inline] def isHSpaceB (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 11 || b == 12 || b == 13 || b == 0
@[inline] def isHexB (b : UInt8) : Bool :=
  isDigitB b || (b ≥ 65 && b ≤ 70) || (b ≥ 97 && b ≤ 102)

/-- The first index from `i` whose byte satisfies `stop` (or the size). -/
@[inline] def rawSkip (bs : ByteArray) (i : Nat) (stop : UInt8 → Bool) : Nat := Id.run do
  let mut j := i
  while h : j < bs.size do
    if stop bs[j] then return j
    j := j + 1
  return j

/-- Whether a backslash is among the bytes from `i` to `stop`. -/
@[inline] def hasBackslash (bs : ByteArray) (i stop : Nat) : Bool := Id.run do
  let mut j := i
  while h : j < stop ∧ j < bs.size do
    if bs[j]'h.2 == 92 then return true
    j := j + 1
  return false

/-- A string from bytes, with invalid UTF-8 replaced by U+FFFD. -/
def bytesToString (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => Id.run do
    -- Decode byte by byte, keeping valid sequences.
    let mut out := ""
    let mut i := 0
    for _ in [0:b.size] do
      if i ≥ b.size then break
      let b0 := b[i]!
      let len := if b0 < 0x80 then 1 else if b0 &&& 0xE0 == 0xC0 then 2
        else if b0 &&& 0xF0 == 0xE0 then 3 else if b0 &&& 0xF8 == 0xF0 then 4 else 0
      let ok := len > 0 && i + len ≤ b.size
      match (if ok then String.fromUTF8? (b.extract i (i + len)) else none) with
      | some s => out := out ++ s; i := i + len
      | none => out := out.push '�'; i := i + 1
    return out

/-- Directive names after which a header name may follow. -/
def headerDirective (s : String) : Bool :=
  s == "include" || s == "include_next" || s == "import" || s == "embed"

/-- Operators whose parenthesised operand may be a header name. -/
def headerOperator (s : String) : Bool :=
  s == "__has_include" || s == "__has_include_next" || s == "__has_embed"

/-- The longest punctuator at the cursor (C11 6.4.6), as its length in
characters, or 0. -/
def punctLen (c1 c2 c3 c4 : UInt8) (c23 : Bool) : Nat :=
  let ch (n : Nat) : UInt8 := n.toUInt8
  if c1 == ch 37 && c2 == ch 58 && c3 == ch 37 && c4 == ch 58 then 4  -- %:%:
  else if c1 == ch 46 && c2 == ch 46 && c3 == ch 46 then 3            -- ...
  else if c1 == ch 60 && c2 == ch 60 && c3 == ch 61 then 3            -- <<=
  else if c1 == ch 62 && c2 == ch 62 && c3 == ch 61 then 3            -- >>=
  else
    let two : Bool := match c1.toNat, c2.toNat with
      | 45, 62 | 43, 43 | 45, 45 | 60, 60 | 62, 62 | 60, 61 | 62, 61 | 61, 61 | 33, 61
      | 38, 38 | 124, 124 | 42, 61 | 47, 61 | 37, 61 | 43, 61 | 45, 61 | 38, 61 | 94, 61
      | 124, 61 | 35, 35 | 60, 58 | 58, 62 | 60, 37 | 37, 62 | 37, 58 => true
      | 58, 58 => c23
      | _, _ => false
    if two then 2 else
    match c1.toNat with
    | 91 | 93 | 40 | 41 | 123 | 125 | 46 | 38 | 42 | 43 | 45 | 126 | 33 | 47 | 37 | 60 | 62
    | 94 | 124 | 63 | 58 | 59 | 61 | 44 | 35 => 1
    | _ => 0

/-- A file after translation phases 1 and 2. -/
structure Src where
  /-- The text without trigraphs (when they are on) and without splices. -/
  buf : ByteArray
  /-- The buffer index where each physical line starts (index 0 is line 1).
  After a splice, the next physical line starts where the splice was. -/
  lineStarts : Array Nat
  /-- The byte offset in the file where each physical line starts. -/
  origStarts : Array Nat
  /-- Where buffer and file offsets diverge: from buffer index `p` on, the
  file offset is the buffer index plus `d`, for each `(p, d)` (sorted). Empty
  for a file without trigraphs or splices. -/
  shifts : Array (Nat × Nat) := #[]
  /-- Some trigraph was replaced (only these move columns within a line). -/
  trigraphs : Bool := false
  /-- The buffer index just after each replaced trigraph, in order. -/
  triEnds : Array Nat := #[]
  /-- The buffer as a string, when it is valid UTF-8 (token boundaries are
  always character boundaries, so spellings are cut from it directly). -/
  str? : Option String := none
  deriving Inhabited

/-- The splice length at `j` (just after a backslash): white space then a
line ending, or 0 when it is not a splice. -/
@[inline] def spliceEnd (bs : ByteArray) (j : Nat) : Option Nat := Id.run do
  let mut k := j
  while k < bs.size && (rawAt bs k == 32 || rawAt bs k == 9) do k := k + 1
  if k < bs.size && rawAt bs k == 10 then return some (k + 1)
  if k + 1 < bs.size && rawAt bs k == 13 && rawAt bs (k + 1) == 10 then return some (k + 2)
  return none

/-- The file offsets where physical lines start, after `i`. -/
partial def lineStartsFrom (bs : ByteArray) (i : USize) (acc : Array Nat) : Array Nat :=
  if h : i.toNat < bs.size then
    if bs.uget i h == 10 then lineStartsFrom bs (i + 1) (acc.push (i + 1).toNat)
    else lineStartsFrom bs (i + 1) acc
  else acc

/-- The next backslash, or `?` when trigraphs are on, from `i`. -/
partial def nextSpecialU (bs : ByteArray) (tri : Bool) (i : USize) : USize :=
  if h : i.toNat < bs.size then
    let b := bs.uget i h
    if b == 92 || (tri && b == 63) then i else nextSpecialU bs tri (i + 1)
  else i

@[inline] def nextSpecial (bs : ByteArray) (tri : Bool) (i : Nat) : Nat :=
  if i ≥ bs.size then i else (nextSpecialU bs tri i.toUSize).toNat

/-- The index of the first carriage return from `i` that is not followed by
a line feed, or the size. -/
partial def loneCRFrom (bs : ByteArray) (i : USize) : Nat :=
  if h : i.toNat < bs.size then
    if bs.uget i h == 13 && (i.toNat + 1 ≥ bs.size || bs[i.toNat + 1]! != 10) then i.toNat
    else loneCRFrom bs (i + 1)
  else bs.size

/-- A carriage return not followed by a line feed is a line ending, as in
GCC (and old Mac OS files): it becomes a line feed, so that the byte
offsets and columns stay the same. A `\r` before `\n` is white space. -/
def normaliseLoneCR (bs : ByteArray) : ByteArray := Id.run do
  let first := loneCRFrom bs 0
  if first ≥ bs.size then return bs
  let mut out := bs
  for i in [first:bs.size] do
    if out[i]! == 13 && (i + 1 ≥ bs.size || out[i + 1]! != 10) then out := out.set! i 10
  return out

/-- Phases 1 and 2 on the bytes of a file. The scan moves from one line
ending, backslash or `?` to the next, so that it is fast on ordinary text;
when there is no splice and no trigraph the buffer is the file itself. -/
def Src.ofBytes (bs : ByteArray) (tri : Bool) : Src := Id.run do
  let bs := normaliseLoneCR bs
  let n := bs.size
  let starts := lineStartsFrom bs 0 #[0]
  -- The changes: `(i, e, c)` replaces the bytes from `i` to `e` by the
  -- character `c` (0 for none).
  let mut changes : Array (Nat × Nat × UInt8) := #[]
  let mut i := nextSpecial bs tri 0
  while i < n do
    let b := rawAt bs i
    -- A backslash, or a trigraph (which may be `??/`, a backslash).
    let (c, w) :=
      if b == 63 then
        if rawAt bs (i + 1) == 63 then
          let m := triMap (rawAt bs (i + 2))
          if m != 0 then (m, 3) else (0, 1)
        else (0, 1)
      else (b, 1)
    if c == 0 then
      i := nextSpecial bs tri (i + 1)
      continue
    if c == 92 then
      if let some e := spliceEnd bs (i + w) then
        changes := changes.push (i, e, 0)
        i := nextSpecial bs tri e
        continue
    if w > 1 then changes := changes.push (i, i + w, c)
    i := nextSpecial bs tri (i + w)
  if changes.isEmpty then
    return { buf := bs, lineStarts := starts, origStarts := starts, str? := String.fromUTF8? bs }
  -- Build the buffer, and map the line starts into it.
  let mut out : ByteArray := ByteArray.emptyWithCapacity n
  let mut shifts : Array (Nat × Nat) := #[]
  let mut triEnds : Array Nat := #[]
  let mut from_ := 0
  for (a, e, c) in changes do
    out := bs.copySlice from_ out out.size (a - from_)
    if c != 0 then
      out := out.push c
      triEnds := triEnds.push out.size
    from_ := e
    shifts := shifts.push (out.size, e - out.size)
  out := bs.copySlice from_ out out.size (n - from_)
  -- A file offset that starts a line is never inside a change, except the
  -- end of a splice, which maps to where the splice was.
  let mut ls : Array Nat := Array.mkEmpty starts.size
  let mut k := 0
  let mut removed := 0
  for st in starts do
    while h : k < changes.size do
      let (a, e, c) := changes[k]
      if e ≤ st then
        removed := removed + (e - a) - (if c != 0 then 1 else 0)
        k := k + 1
      else break
    ls := ls.push (st - removed)
  return { buf := out, lineStarts := ls, origStarts := starts, shifts,
           trigraphs := !triEnds.isEmpty, triEnds, str? := String.fromUTF8? out }

/-- The physical line index (0-based) of buffer index `p`, searching forward
from line index `l`, which must not be after it. -/
@[inline] def Src.lineFrom (s : Src) (l p : Nat) : Nat := Id.run do
  let mut l := l
  while h : l + 1 < s.lineStarts.size do
    if s.lineStarts[l + 1] ≤ p then l := l + 1 else break
  return l

/-- The file offset of buffer index `p`. -/
def Src.orig (s : Src) (p : Nat) : Nat := Id.run do
  if s.shifts.isEmpty then return p
  -- The last shift at or before `p` (binary search).
  let mut lo := 0
  let mut hi := s.shifts.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if s.shifts[mid]!.1 ≤ p then lo := mid + 1 else hi := mid
  if lo == 0 then return p
  return p + s.shifts[lo - 1]!.2

/-- The file offset just after the character that ends at buffer index
`stop` (exclusive), which is on physical line index `l` or after it: a
splice after the character is not included, a trigraph is. -/
def Src.origEnd (s : Src) (l stop : Nat) : Nat :=
  if stop == 0 then 0 else
  let p := stop - 1
  if s.trigraphs then
    let tri := s.triEnds.binSearchContains stop (· < ·)
    s.orig p + (if tri then 3 else 1)
  else
    -- Within a physical line, buffer and file offsets differ by a constant.
    let l := s.lineFrom l p
    p - s.lineStarts[l]! + s.origStarts[l]! + 1

/-- The file's last logical line (C17 5.1.1.2p1, phase 2), for where GCC
goes on after the end of the file when a line marker with flag 2 returned
past its includer (#538, #556): the physical line (1-based) where it starts,
and the line GCC goes on at, which is that line, unless the logical line
contains a splice or ends in CR LF; then the line after its last physical
line. (A last line of `k` physical lines that starts on line `p` gives
`p + k` in that case: with a splice, whether or not the file ends in a
new-line, and for a last line made of splices only, which phase 2 leaves
empty.) -/
def Src.lastLine (s : Src) : Nat × Nat := Id.run do
  let b := s.buf
  let n := b.size
  let lf := n > 0 && rawAt b (n - 1) == 10
  let crlf := lf && n > 1 && rawAt b (n - 2) == 13
  -- The physical lines that start at the end of the buffer: after a final
  -- line ending, the line after it, and the lines of a last logical line
  -- made only of splices, which start where those splices were.
  let mut z := 0
  while z < s.lineStarts.size && s.lineStarts[s.lineStarts.size - 1 - z]! == n do z := z + 1
  if lf && z ≥ 2 then
    let p := s.lineStarts.size - z + 1
    return (p, p + z)
  -- Otherwise the last logical line is the buffer from `start` to `e` (its
  -- line ending excluded): splices are already removed from the buffer.
  let e := if lf then n - 1 else n
  let mut start := e
  while start > 0 && rawAt b (start - 1) != 10 do start := start - 1
  -- Its physical lines: those that start in it, from `start` to `e` (a
  -- line that a splice continues starts where the splice was).
  let mut l := s.lineStarts.size
  let mut k := 0
  while l > 0 && s.lineStarts[l - 1]! ≥ start do
    if s.lineStarts[l - 1]! ≤ e then k := k + 1
    l := l - 1
  let p := l + 1
  return (p, if k > 1 || crlf then p + max k 1 else p)

/-- The 1-based byte column of buffer index `p` on physical line index `l`. -/
@[inline] def Src.col (s : Src) (l p : Nat) : Nat :=
  if s.trigraphs then s.orig p - s.origStarts[l]! + 1 else p - s.lineStarts[l]! + 1

/-- The buffer index after a universal character name (`\u` or `\U` and
hexadecimal digits) at `i`, if there is one. With `gnu`, also GCC 14's
delimited and named ones, `\u{...}` (hexadecimal digits) and `\N{...}`,
which it reads in identifiers and pp-numbers in the GNU dialects only (in
the ISO dialects `\u{` is a `\` and an identifier); an empty or
unterminated one is none (GCC 14: separate tokens), as the lexer reads them
(`Syntax.ucnLen`). -/
def ucnEnd? (bs : ByteArray) (i : Nat) (gnu : Bool := false) : Option Nat := Id.run do
  if rawAt bs i != 92 then return none
  let u := rawAt bs (i + 1)
  if rawAt bs (i + 2) == 123 && (u == 117 || u == 78) then
    let len := if gnu then Syntax.delimitedUcnLen bs i else 0
    return if len > 0 then some (i + len) else none
  let k := if u == 117 then 4 else if u == 85 then 8 else 0
  if k == 0 then return none
  for j in [i + 2 : i + 2 + k] do
    if !isHexB (rawAt bs j) || j ≥ bs.size then return none
  return some (i + 2 + k)

/-- The errors about the universal character names between `i` and `stop`
in `bs` (an identifier or pp-number) that are not valid in an identifier
(`Syntax.identUcnProblem?`: `\u0041`, `\u{41}`, and outside C11 Annex
D.1, `\u00a0`, #628), in order: GCC 14 reports each. `what` ends the
message about one that is not valid at all. -/
def invalidUcns (bs : ByteArray) (gnu : Bool) (i stop : Nat) (what : String) : List String :=
  (List.range (stop - i)).filterMap fun k =>
    let len := Syntax.ucnLen bs (i + k) gnu
    if len == 0 then none else
    (Syntax.ucnValue? bs (i + k) len).bind fun v =>
      Syntax.identUcnProblem? v (bytesToString (bs.extract (i + k) (i + k + len))) what

/-- The end of an identifier (or of the identifier characters of a
pp-number) from `i`. With `enc`, as `idCharLen`. -/
partial def identEnd (bs : ByteArray) (gnu : Bool) (i : Nat) (enc := false) : Nat :=
  let b := rawAt bs i
  let len := idCharLen bs i (enc := enc)
  if len > 0 then identEnd bs gnu (i + len) enc
  else if b == 92 then
    match ucnEnd? bs i gnu with
    | some j => identEnd bs gnu j enc
    | none => i
  else i

/-- The end of a pp-number whose first character is at `i`. -/
partial def numberEnd (bs : ByteArray) (c23 gnu : Bool) (i : Nat) (enc := false) : Nat :=
  if i ≥ bs.size then i else
  let x := rawAt bs i
  if x == 101 || x == 69 || x == 112 || x == 80 then
    let y := rawAt bs (i + 1)
    if (y == 43 || y == 45) && i + 1 < bs.size then numberEnd bs c23 gnu (i + 2) enc
    else numberEnd bs c23 gnu (i + 1) enc
  else if x == 46 then numberEnd bs c23 gnu (i + 1) enc
  else if idCharLen bs i (enc := enc) > 0 then numberEnd bs c23 gnu (i + idCharLen bs i (enc := enc)) enc
  else if x == 92 then
    match ucnEnd? bs i gnu with
    | some j =>
      -- As in GCC 14, a sign after a universal character name whose last
      -- hex digit is `e` or `E` continues the pp-number (`1\u00ee+2` is
      -- one), as the lexer reads it (`Syntax.lex`).
      let l := rawAt bs (j - 1)
      let y := rawAt bs j
      if (l == 101 || l == 69) && (y == 43 || y == 45) && j < bs.size then numberEnd bs c23 gnu (j + 1) enc
      else numberEnd bs c23 gnu j enc
    | none => i
  else if x == 39 && c23 && i + 1 < bs.size && idCharLen bs (i + 1) (enc := enc) > 0 then
    numberEnd bs c23 gnu (i + 1 + idCharLen bs (i + 1) (enc := enc)) enc
  else i

/-- The end of a character constant or string literal whose opening quote
`q` is at `i`: the index after the closing quote, and whether it was
closed. An unterminated one ends at the line ending. -/
partial def quotedEnd (bs : ByteArray) (q : UInt8) (i : Nat) : Nat × Bool :=
  let rec go (j : Nat) : Nat × Bool :=
    if j ≥ bs.size then (j, false) else
    let x := rawAt bs j
    if x == 10 then (j, false)
    else if x == q then (j + 1, true)
    else if x == 92 then
      if j + 1 < bs.size && rawAt bs (j + 1) != 10 then go (j + 2) else go (j + 1)
    else go (j + 1)
  go (i + 1)

/-- The index after the `*/` of a comment whose `/*` is at `i`, or `none`
when it is unterminated. -/
partial def blockCommentEnd (bs : ByteArray) (i : Nat) : Option Nat :=
  let rec go (j : Nat) : Option Nat :=
    if j + 1 ≥ bs.size then none
    else if rawAt bs j == 42 && rawAt bs (j + 1) == 47 then some (j + 2)
    else go (j + 1)
  go (i + 2)

/-- The index of the line ending (or the end) from `i`. -/
@[inline] def lineEnd (bs : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while h : j < bs.size do
    if bs[j] == 10 then return j
    j := j + 1
  return j

/-- The spelling from `i` to `stop` in a file that is not UTF-8 text, and
whether its bytes are not UTF-8 (the spelling is then `Str.encodeNonUtf8`). -/
def spellBytes (bs : ByteArray) (i stop : Nat) : String × Bool :=
  if (Str.firstNonUtf8 bs i stop).isSome then (Str.encodeNonUtf8 bs i stop, true)
  else (bytesToString (bs.extract i stop), false)

/-- A token spelled from `i` to `stop`, starting on physical line index
`l` at byte column `col`. In a file that is not UTF-8 text (`Src.str?`), a
token whose bytes are not UTF-8 is marked (`Tok.nonUtf8`). -/
@[inline] def tokAt (s : Src) (cfg : LexCfg) (k : TK) (i stop : Nat) (ws : Bool)
    (l pres col : Nat) : Tok :=
  -- No pair is built for a UTF-8 file (this runs for every token).
  let text := match s.str? with
    | some str => String.Pos.Raw.extract str ⟨i⟩ ⟨stop⟩
    | none => (spellBytes s.buf i stop).1
  let nonUtf8 := s.str?.isNone && (Str.firstNonUtf8 s.buf i stop).isSome
  { kind := k, text, enc := if nonUtf8 then .nonUtf8 else .plain, ws, sys := cfg.sys,
    sfile := cfg.sfile, sline := pres, col, pfile := cfg.sfile, pline := pres, pcol := col,
    ofile := cfg.ofile, obeg := s.origStarts[l]! + col - 1, oend := s.origEnd l stop,
    site := cfg.site }

/-- The state of `lexLine` between tokens. -/
structure LexAcc where
  toks : Array Tok := #[]
  diags : Array LexDiag := #[]
  unterminated : Option LexDiag := none

/-- Lex one logical line starting at `lp`. The line ending is consumed. -/
partial def lexLine (s : Src) (cfg : LexCfg) (lp : LexPos) : LineOut :=
  let bs := s.buf
  let n := bs.size
  if lp.pos ≥ n then { toks := #[], next := lp, eof := true } else
  let rec go (i l : Nat) (ws : Bool) (acc : LexAcc) : LineOut :=
    if i ≥ n then
      { toks := acc.toks, diags := acc.diags, unterminated := acc.unterminated,
        next := { pos := n, line := s.lineFrom l n + 1 } } else
    let ch := rawAt bs i
    if ch == 10 then
      { toks := acc.toks, diags := acc.diags, unterminated := acc.unterminated,
        -- The next physical line is the one after the line of the line
        -- ending, even when a splice at its start makes the physical line
        -- after it start at the same place (`Src.lineStarts`).
        next := { pos := i + 1, line := s.lineFrom l i + 2 } }
    else if isHSpaceB ch then go (i + 1) l true acc
    else if ch == 47 && rawAt bs (i + 1) == 42 && i + 1 < n then
      match blockCommentEnd bs i with
      | some j => go j l true acc
      | none =>
        let l := s.lineFrom l i
        let d : LexDiag := { id := "cpp.unterminated-comment", msg := "unterminated comment",
                             line := l + 1, col := s.col l i, warning := false }
        go n l true { acc with diags := acc.diags.push d }
    else if ch == 47 && rawAt bs (i + 1) == 47 && i + 1 < n then go (lineEnd bs i) l true acc
    else
      -- A token starts here.
      let l := s.lineFrom l i
      let col := s.col l i
      let pres := (Int.ofNat (l + 1) + cfg.lineDelta).toNat
      let mk (k : TK) (stop : Nat) : Tok := tokAt s cfg k i stop ws l pres col
      let toks := acc.toks
      -- Header names.
      let hdrMode := (ch == 60 || ch == 34) &&
        ((toks.size == 2 && toks[0]!.isHash && toks[1]!.kind == .ident &&
            headerDirective toks[1]!.text) ||
         (toks.size ≥ 2 && toks.back!.isPunct "(" && toks[toks.size - 2]!.kind == .ident &&
            headerOperator toks[toks.size - 2]!.text))
      let hdrEnd : Option Nat := if !hdrMode then none else
        let close : UInt8 := if ch == 60 then 62 else 34
        let j := rawSkip bs (i + 1) fun b => b == close || b == 10
        if j < n && rawAt bs j == close then some (j + 1) else none
      match hdrEnd with
      | some j => go j l false { acc with toks := toks.push (mk .header j) }
      | none =>
      -- Identifiers, and literals with an encoding prefix.
      let ucn0 := if ch == 92 then ucnEnd? bs i cfg.gnu else none
      let idEnd : Option Nat :=
        if idCharLen bs i (start := true) (enc := cfg.encoded) > 0 then
          some (identEnd bs cfg.gnu i cfg.encoded)
        else ucn0.map (identEnd bs cfg.gnu · cfg.encoded)
      let qStart : Option Nat := match idEnd with
        | some d =>
          let q := rawAt bs d
          let isQuote := (q == 34 || q == 39) && d < n
          let pfxLen := d - i
          let isPfx := isQuote &&
            ((pfxLen == 1 && (ch == 76 || (cfg.unicodePrefixes && (ch == 117 || ch == 85)))) ||
             (pfxLen == 2 && cfg.unicodePrefixes && ch == 117 && rawAt bs (i + 1) == 56 &&
               (q == 34 || cfg.c23)))
          if isPfx then some d else none
        | none => if ch == 34 || ch == 39 then some i else none
      match idEnd, qStart with
      | some d, none =>
        let t := mk .ident d
        -- An identifier with a universal character name (`\` is not
        -- otherwise part of one).
        let ucn := hasBackslash bs i d
        let t := if ucn then { t with enc := Tok.encIf t.nonUtf8 .ucn } else t
        -- A named universal character name (`\N{...}`, GNU) is not
        -- supported: it needs the names of Unicode, which tell which
        -- identifier it spells (`a\N{LATIN SMALL LETTER E WITH ACUTE}` is
        -- `aé`), so it is refused where it is lexed, even in a macro name.
        let named := ucn && (List.range (d - i)).any fun k =>
          rawAt bs (i + k) == 92 && rawAt bs (i + k + 1) == 78 && rawAt bs (i + k + 2) == 123
        let nd : LexDiag :=
          { id := "unsupported.named-escape", line := l + 1, col := col, warning := false,
            msg := s!"the named universal character in the identifier '{t.text}' is not supported" }
        let acc := if named then { acc with diags := acc.diags.push nd } else acc
        -- One that is not valid in an identifier (`\u0041`, `\u{41}`) is an
        -- error, as in GCC 14, also in an unused macro definition, before
        -- it can name a macro (`Tok.name` would read it as `A`).
        let acc := (if ucn then invalidUcns bs cfg.gnu i d " in an identifier" else []).foldl (init := acc)
          fun acc msg =>
            let bd : LexDiag := { id := "lex.bad-ucn", line := l + 1, col := col, warning := false, msg }
            { acc with diags := acc.diags.push bd }
        -- A combining mark first (`\u0301`, or in UTF-8), as GCC 14
        -- (#626), also where the identifier is not used.
        let acc := match if ch == 92 || ch ≥ 0x80 then Syntax.badIdentStart? bs i cfg.gnu else none with
          | some msg =>
            let sd : LexDiag := { id := "lex.bad-ident-start", line := l + 1, col := col, warning := false, msg }
            { acc with diags := acc.diags.push sd }
          | none => acc
        go d l false { acc with toks := toks.push t }
      | _, some qi =>
        -- Character constants and string literals (possibly after a prefix).
        let q := rawAt bs qi
        let (j, closed) := quotedEnd bs q qi
        if closed then go j l false { acc with toks := toks.push (mk (if q == 34 then .string else .char) j) }
        else
          -- The rest of the line, as one token (as GCC does).
          let qc := if q == 34 then "\"" else "'"
          let ud : LexDiag :=
            { id := "cpp.unterminated-literal", msg := s!"missing terminating {qc} character",
              line := l + 1, col, warning := true }
          go j l false { acc with toks := toks.push (mk .other j), unterminated := some ud }
      | none, none =>
      -- Preprocessing numbers.
      if isDigitB ch || (ch == 46 && isDigitB (rawAt bs (i + 1)) && i + 1 < n) then
        let j := numberEnd bs cfg.c23 cfg.gnu (i + 1) cfg.encoded
        -- A universal character name in it that is not valid in an
        -- identifier (`1\u0041`; 6.4.3p2) is an error, as in GCC 14 and
        -- as in an identifier, also where the pp-number is not used (#626).
        let acc := (if hasBackslash bs i j then invalidUcns bs cfg.gnu i j "" else []).foldl (init := acc)
          fun acc msg =>
            let bd : LexDiag := { id := "lex.bad-ucn", line := l + 1, col := col, warning := false, msg }
            { acc with diags := acc.diags.push bd }
        go j l false { acc with toks := toks.push (mk .number j) }
      else
      -- Punctuators.
      let len := punctLen ch (rawAt bs (i + 1)) (rawAt bs (i + 2)) (rawAt bs (i + 3)) cfg.c23
      let len := min len (n - i)
      if len > 0 then go (i + len) l false { acc with toks := toks.push (mk .punct (i + len)) }
      -- Any other character: a UTF-8 one whole (one outside C11 Annex D.1,
      -- U+00A0, which is no identifier character, #628).
      else
        let len := if ch < 0x80 then 1 else
          match Syntax.decodeUtf8 bs i with
          | some (_, len) => len
          | none => 1
        go (i + len) l false { acc with toks := toks.push (mk .other (i + len)) }
  go lp.pos (lp.line - 1) true {}

/-- Skip one logical line in a skipped group. Returns the position after it,
whether the line starts with `#` (or `%:`), so that it may be a directive
(such a line is then lexed again with `lexLine`), the position (physical
line and column) of an unterminated comment: comments are recognised before
conditional inclusion (C11 5.1.1.2), so one is an error even in a skipped
group; and whether the line may have an identifier or pp-number that
`lexLine` rejects (`lex.bad-ucn`, `lex.bad-ident-start`): a backslash
followed by `u` or `U`, or a byte from 0x80, outside comments and
literals. Universal character names
are formed in translation phase 3, before conditional inclusion, so GCC 14
rejects such an identifier in a skipped group too (#628). In C23
(`c23`) identifiers and pp-numbers are read whole, so that a digit
separator (`1'000\u0041`) does not start a character constant. -/
partial def skipLine (s : Src) (lp : LexPos) (c23 gnu : Bool) :
    LexPos × Bool × Option (Nat × Nat) × Bool :=
  let bs := s.buf
  let n := bs.size
  -- Whether bytes `i` to `j` may form an identifier `lexLine` rejects.
  let esc (i j : Nat) : Bool := (List.range (j - i)).any fun k =>
    let b := rawAt bs (i + k)
    b == 92 || b ≥ 0x80
  let rec go (i : Nat) (first check : Bool) : LexPos × Bool × Option (Nat × Nat) × Bool :=
    if i ≥ n then ({ pos := n, line := s.lineFrom (lp.line - 1) n + 1 }, false, none, check) else
    let ch := rawAt bs i
    if ch == 10 then ({ pos := i + 1, line := s.lineFrom (lp.line - 1) i + 2 }, false, none, check)
    else if isHSpaceB ch then go (i + 1) first check
    else if ch == 47 && rawAt bs (i + 1) == 42 && i + 1 < n then
      match blockCommentEnd bs i with
      | some j => go j first check
      | none =>
        let l := s.lineFrom (lp.line - 1) i
        ({ pos := n, line := s.lineFrom l n + 1 }, false, some (l + 1, s.col l i), check)
    else if ch == 47 && rawAt bs (i + 1) == 47 && i + 1 < n then go (lineEnd bs i) first check
    else if first && (ch == 35 || (ch == 37 && rawAt bs (i + 1) == 58)) then (lp, true, none, false)
    else if ch == 34 || ch == 39 then go (quotedEnd bs ch i).1 false check
    else if c23 && (isDigitB ch || (ch == 46 && isDigitB (rawAt bs (i + 1)))) then
      let j := numberEnd bs true gnu i
      go j false (check || esc i j)
    else if c23 && (idCharLen bs i (start := true) > 0 || (ucnEnd? bs i gnu).isSome) then
      let j := max (identEnd bs gnu i) (i + 1)
      go j false (check || esc i j)
    else if c23 && ch < 0x80 && ch != 92 then go (i + 1) false check
    else if ch == 92 then
      let e := rawAt bs (i + 1)
      go (i + 1) false (check || e == 117 || e == 85)
    else if ch ≥ 0x80 then go (i + 1) false true
    else go (rawSkip bs (i + 1) fun b => b == 10 || b == 34 || b == 39 || b == 47 || b == 92 || b ≥ 0x80) false check
  go lp.pos true false

/-- Lex a whole text (a `-D` definition, a pasted spelling, or a
destringised `_Pragma` operand) into tokens, as if it were one logical line
of a file with id `sfile`. Line endings inside are treated as white
space. -/
def lexText (str : String) (cfg : LexCfg) : Array Tok × Array LexDiag × Bool := Id.run do
  let s := Src.ofBytes str.toUTF8 cfg.trigraphs
  let mut lp : LexPos := { pos := 0, line := 1 }
  let mut toks : Array Tok := #[]
  let mut diags : Array LexDiag := #[]
  let mut unterminated := false
  for _ in [0:s.buf.size + 1] do
    let o := lexLine s cfg lp
    if o.eof then break
    let ts := if toks.isEmpty then o.toks else
      o.toks.modify 0 fun t => { t with ws := true }
    toks := toks ++ ts
    diags := diags ++ o.diags
    if o.unterminated.isSome then unterminated := true
    lp := o.next
  return (toks, diags, unterminated)

end LeanCFrontend.InternalCpp
