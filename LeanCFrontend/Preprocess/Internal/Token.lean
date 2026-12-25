/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Diagnostic

/-!
# Preprocessing tokens of the built-in preprocessor

A preprocessing token (C11 6.4) with everything the built-in preprocessor
tracks about it:

* its spelling, after translation phases 1 and 2 (trigraphs and line
  splices removed);
* whether white space precedes it, which `#` and the output need;
* whether it is "painted blue" (C11 6.10.3.4p2): an identifier that named a
  macro being replaced when it was found, and that is never replaced again;
* its exact spelling location (presumed file, presumed line and byte
  column);
* the position it occupies in the output: for a token produced by macro
  expansion, the position of the outermost macro invocation, as in the
  host preprocessors' output;
* its macro-expansion record (`exp`), an index into the table of expansion
  records, 0 for a token that no macro produced;
* its spelling range (`ofile`, `obeg`, `oend`): the bytes of its spelling
  in the source file that was read, for a token with one, or, for a token
  that the preprocessor made (`origin`), the range of what it was made
  from (see `SpellKind`).
-/

namespace LeanCFrontend.InternalCpp

/-- The kinds of preprocessing tokens (C11 6.4p1), plus the placemarker
used during `##` processing (C11 6.10.3.3p2). -/
inductive TK where
  | ident
  | number
  | char
  | string
  | punct
  /-- Any other non-white-space character, and the rest of a line after an
  unmatched `'` or `"`. -/
  | other
  /-- A header name, `<...>` or `"..."` in `#include` and friends. -/
  | header
  | placemarker
  deriving BEq, DecidableEq, Repr, Inhabited

/-- How a token is spelled, when its spelling is not plain UTF-8 text that
is also its name (one field, as every token is copied often):
* `ucn`: an identifier spelled with a universal character name
  (`\u00E9`): its name (`Tok.name`) is not its spelling;
* `nonUtf8`: the token's bytes are not UTF-8 (lean-c-frontend#264): its
  text is `Str.encodeNonUtf8` of them, and it is an error when it reaches
  the preprocessed text or is evaluated (docs/PREPROCESSING.md, *Source
  bytes*). -/
inductive Enc where
  | plain
  | ucn
  | nonUtf8
  deriving BEq, DecidableEq, Repr, Inhabited

structure Tok where
  kind : TK
  text : String
  /-- White space (or a comment, or a line break) precedes the token. -/
  ws : Bool := false
  /-- Painted blue: never replaced as a macro name again. -/
  painted : Bool := false
  /-- The token belongs to a system header. -/
  sys : Bool := false
  /-- Spelling location: presumed file id, presumed line, byte column. -/
  sfile : Nat := 0
  sline : Nat := 0
  col : Nat := 0
  /-- Output position: presumed file id, presumed line and column. -/
  pfile : Nat := 0
  pline : Nat := 0
  pcol : Nat := 0
  /-- The expansion record that produced the token (0: none). -/
  exp : Nat := 0
  /-- How the token is spelled (`Enc`). -/
  enc : Enc := .plain
  /-- The physical file of the spelling range: 1 + the name id of the path
  the file was read from (`#line` does not change it); 0 for none (a token
  lexed from the text of a predefined or command-line macro, or one made
  from such a token). -/
  ofile : Nat := 0
  /-- The spelling range, bytes `obeg` to `oend` (exclusive) of the file as
  read, before trigraphs and line splices are removed. -/
  obeg : Nat := 0
  oend : Nat := 0
  origin : SpellKind := .spelled
  /-- The expansion site, for declaration provenance: for a token lexed
  from a file, that file's source of bytes (`FileState.source`) and
  whether it was a system header by its include context when the token's
  line was read, as `2 * (1 + source) + sys`; for a token produced by macro
  replacement, that of the outermost invocation's name; 0 for none (a
  token lexed from the text of a predefined or command-line macro). -/
  site : Nat := 0
  /-- With `Config.track`, for a token that a predefined macro computed
  (`__LINE__`) or that `_Pragma` made, where no macro produced the name: the
  expansion record of that invocation (`St.trackDirect`). It is kept apart
  from `exp`, which gives the diagnostics their expansion notes. -/
  brec : Nat := 0
  deriving Inhabited, Repr

/-- The identifier that a spelling with universal character names denotes
(C11 6.4.3, 6.4.2.1): each `\uXXXX` and `\UXXXXXXXX` replaced by the
character it names, so that `\u00E9`, `\U000000E9` and `é` are the same
identifier; so is GCC 14's delimited `\u{E9}` (in the GNU dialects, the only
ones where an identifier has one). A named one (`\N{...}`) is kept as
written: it is refused (`unsupported.named-escape`). -/
def ucnName (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let hex (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
    else none
  let mut o := ""
  let mut i := 0
  for _ in [0:cs.size + 1] do
    if i ≥ cs.size then break
    let c := cs[i]!
    if c == '\\' && i + 2 < cs.size && cs[i+1]! == 'u' && cs[i+2]! == '{' then
      -- `\u{...}`: hexadecimal digits and `}` (as the lexer read it).
      let mut j := i + 3
      let mut v := 0
      while j < cs.size do
        match hex cs[j]! with
        | some h => v := min (v * 16 + h) 0x110000; j := j + 1
        | none => break
      if j > i + 3 && j < cs.size && cs[j]! == '}' then
        o := o.push (Char.ofNat v)
        i := j + 1
        continue
    let k := if c == '\\' && i + 1 < cs.size then
        (if cs[i+1]! == 'u' then 4 else if cs[i+1]! == 'U' then 8 else 0) else 0
    if k > 0 && i + 2 + k ≤ cs.size then
      let v := (cs.extract (i + 2) (i + 2 + k)).foldl (fun (acc : Option Nat) d =>
        acc.bind fun a => (hex d).map (a * 16 + ·)) (some 0)
      if let some v := v then
        o := o.push (Char.ofNat v)
        i := i + 2 + k
        continue
    o := o.push c
    i := i + 1
  return o

/-- `Tok.ofile` and `Tok.origin` as one number, `8 * ofile + origin`. -/
@[inline] def packSpell (ofile : Nat) (k : SpellKind) : Nat := 8 * ofile + k.code

@[inline] def unpackSpell (n : Nat) : Nat × SpellKind := (n / 8, SpellKind.ofCode (n % 8))

/-- An output token's place in the preprocessed text, its byte offset and
length, as one number: `2^24 * offset + length`, the length capped at
`2^24 - 1`. The lexer of the text joins a token to the output token at
its offset and of its length (`Syntax.lex`). -/
@[inline] def packOut (offset len : Nat) : Nat := 16777216 * offset + min len 16777215

/-- Where a directive starts, its `#`: byte `offset` of the physical file
`ofile` (`Tok.ofile`), as one number, `2^24 * offset + ofile`. -/
@[inline] def packDir (ofile offset : Nat) : Nat := 16777216 * offset + ofile

namespace Tok

/-- The identifier a token denotes, for macro names and parameters: its
spelling, with universal character names replaced (`ucnName`). -/
@[inline] def name (t : Tok) : String :=
  match t.enc with
  | .plain => t.text
  | .ucn => ucnName t.text
  -- A name that is not UTF-8 is kept apart from every UTF-8 name (none has
  -- a NUL), and from the others by its exact bytes (`Str.encodeNonUtf8`).
  | .nonUtf8 => "\x00" ++ t.text

/-- The token's bytes are not UTF-8 (`Enc.nonUtf8`). -/
@[inline] def nonUtf8 (t : Tok) : Bool := t.enc == .nonUtf8

/-- `.nonUtf8` when `b`, else `e`. -/
@[inline] def encIf (b : Bool) (e : Enc) : Enc := if b then .nonUtf8 else e

@[inline] def isPunct (t : Tok) (s : String) : Bool := t.kind == .punct && t.text == s
@[inline] def isIdent (t : Tok) (s : String) : Bool := t.kind == .ident && t.name == s
/-- `#` or its digraph `%:`. -/
@[inline] def isHash (t : Tok) : Bool := t.kind == .punct && (t.text == "#" || t.text == "%:")
/-- `##` or its digraph `%:%:`. -/
@[inline] def isHashHash (t : Tok) : Bool :=
  t.kind == .punct && (t.text == "##" || t.text == "%:%:")

end Tok

/-- One expansion record: a macro invocation (or the passage of a token
through an argument of one). -/
structure ExpRec where
  /-- The macro's name. -/
  name : String
  /-- The location of the invoking macro name: presumed file id, line and
  column. -/
  file : Nat
  line : Nat
  col : Nat
  /-- The record of the invoking macro name itself (0: written in the
  source). -/
  parent : Nat
  /-- The token reached the expansion as (part of) an argument, rather than
  from the macro's replacement list. -/
  arg : Bool := false
  /-- For an argument record: the token's record before it became an
  argument (how it was spelled). -/
  inner : Nat := 0
  /-- For an argument record: every record of the chain down from it is an
  argument record, to a token read from the file (`inner` is 0, or such a
  record), so that its tokens are spelled in the arguments where they are
  read (`writtenInArgs`, #642). Kept when the record is made. -/
  argOnly : Bool := false
  /-- The physical range of the invocation (PLAN.md, *Source fidelity*):
  bytes `obeg` to `oend` of the file `ofile` (as `Tok.ofile`: 1 + a name
  id, 0 for none), from the macro name through the closing `)` of its
  arguments when both are spelled in that file, otherwise the name's
  range. When the arguments of a macro invoked from a replacement list
  run on past the end of the outermost invocation's text (`#define F G`,
  `F(1)` with `G` function-like), that outermost record is extended to
  cover them. An argument record has none: its invocation's record
  (`inv`) has the range. -/
  ofile : Nat := 0
  obeg : Nat := 0
  oend : Nat := 0
  /-- With `Config.track`, for an argument record: the record of the
  invocation whose argument it is. -/
  inv : Nat := 0
  /-- With `Config.track`: the record of the outermost invocation in its
  chain (`outermostRec`), kept when the record is made. -/
  root : Nat := 0
  deriving Inhabited, Repr

end LeanCFrontend.InternalCpp
