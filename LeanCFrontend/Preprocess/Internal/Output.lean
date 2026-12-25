/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.Token

/-!
# Preprocessed text

The built-in preprocessor writes the same kind of text as the host
preprocessors, which the lexer (`LeanCFrontend/Syntax/Lexer.lean`) reads:

* line markers `# N "file" flags` in column 1, with flag `1` on entering an
  included file, `2` on returning to the includer and `3` in a system
  header. A marker is written whenever the presumed file or the system
  status changes, for every `#line` directive or line marker of the source,
  and whenever the next token's presumed line cannot be reached with at
  most 8 line breaks;
* each token on the line of its presumed position (a token produced by
  macro expansion: that of the outermost macro name, as GCC writes it);
* the first token of a line, and every token that comes directly from the
  source, at its original column when possible, so that the lexer's
  columns are exact;
* a space between two tokens when white space separated them, or when
  writing them together would make the lexer read different tokens;
* `#pragma` lines, one per pragma, followed by a line marker when the line
  continues.
-/

namespace LeanCFrontend.InternalCpp

structure Writer where
  buf : String := ""
  curFile : Nat := 0
  curLine : Nat := 0
  curSys : Bool := false
  /-- The column (1-based) where the next character goes. -/
  col : Nat := 1
  atBol : Bool := true
  prevKind : TK := .placemarker
  prevText : String := ""
  /-- Where the previous token's spelling ends (presumed file, line, column
  after it). -/
  prevSfile : Nat := 0
  prevSline : Nat := 0
  prevEnd : Nat := 0
  started : Bool := false
  /-- Padding beyond this column is not written. -/
  maxPad : Nat := 4096

/-- Escape a file name for a line marker. -/
def escapeFileName (s : String) : String := Id.run do
  let mut o := ""
  for c in s.toList do
    if c == '\\' || c == '"' then o := (o.push '\\').push c
    else if c.toNat < 0x20 || c.toNat == 0x7f then
      let d := Nat.toDigits 8 c.toNat
      o := o ++ "\\" ++ String.ofList (List.replicate (3 - d.length) '0' ++ d)
    else o := o.push c
  return o

/-- Characters that can start or continue a multi-character punctuator or a
comment. -/
def punctChars : String := "+-*/%&|^=!<>#.:"

/-- Would writing `b` directly after `a` change how the text lexes? -/
def pasteHazard (ak : TK) (at_ : String) (bk : TK) (bt : String) : Bool :=
  if ak == .placemarker || at_.isEmpty || bt.isEmpty then false else
  let a := at_.back
  let b := bt.front
  let word (k : TK) := k == .ident || k == .number
  if word ak && word bk then true
  else if ak == .number && (b == '.' || b == '+' || b == '-' || b == '\'') then true
  else if ak == .ident && (bk == .string || bk == .char) then true
  else if ak == .punct && a == '.' && bk == .number then true
  else if ak == .other || bk == .other then true
  else if (ak == .punct) && (bk == .punct) then punctChars.contains a && punctChars.contains b
  else false

namespace Writer

variable (names : Array String)

def marker (w : Writer) (file line : Nat) (sys : Bool) (flag : String := "") : Writer :=
  let w := if w.atBol then w else { w with buf := w.buf.push '\n' }
  let name := escapeFileName (names[file]?.getD "")
  let fl := (if flag.isEmpty then "" else " " ++ flag) ++ (if sys then " 3" else "")
  { w with buf := w.buf ++ s!"# {line} \"{name}\"{fl}\n", curFile := file, curLine := line,
           curSys := sys, col := 1, atBol := true, started := true, prevKind := .placemarker }

/-- Move to a fresh line whose presumed position is `(file, line)`. -/
def startLine (w : Writer) (file line : Nat) (sys : Bool) : Writer :=
  if !w.started || file != w.curFile || sys != w.curSys then marker names w file line sys
  else
    let w := if w.atBol then w else
      { w with buf := w.buf.push '\n', curLine := w.curLine + 1, atBol := true, col := 1,
               prevKind := .placemarker }
    if line == w.curLine then w
    else if line > w.curLine && line - w.curLine ≤ 8 then
      { w with buf := w.buf.pushn '\n' (line - w.curLine), curLine := line }
    else marker names w file line sys

def token (w : Writer) (t : Tok) : Writer :=
  -- After a line marker in the middle of a line (a change between system
  -- and user code), GCC writes the token one column to the left.
  let midLine := w.started && !w.atBol && t.pline == w.curLine
  let w :=
    if !w.started || t.pfile != w.curFile || t.sys != w.curSys then
      marker names w t.pfile t.pline t.sys
    else if w.atBol && t.pline != w.curLine then startLine names w t.pfile t.pline t.sys
    -- Also a source token that follows another without white space (after
    -- a spliced string literal), which GCC writes on that one's line: so
    -- that the text alone gives it its line (#628).
    else if !w.atBol && t.pline > w.curLine then
      startLine names w t.pfile t.pline t.sys
    -- And a token on an earlier presumed line than the one written (after
    -- an invocation whose arguments have a `#line` that moves the line
    -- back), on a line of its own after a line marker, as GCC writes it
    -- (#642).
    else if !w.atBol && t.pline < w.curLine then
      marker names w t.pfile t.pline t.sys
    else w
  -- A `#` at the start of a line would be read as a line marker.
  let col := if midLine && w.atBol && t.pcol > 1 then t.pcol - 1 else t.pcol
  let target := min (max col (if t.kind == .punct && w.atBol && (t.text == "#" ||
    t.text == "%:" || t.text == "##" || t.text == "%:%:") then 2 else 1)) w.maxPad
  -- Tokens spelled next to each other are written next to each other (as
  -- GCC does), even where the lexer reads them differently in some
  -- dialects.
  let adjacent := !t.ws && t.sfile == w.prevSfile && t.sline == w.prevSline && t.col == w.prevEnd
  let w :=
    if w.atBol && target > 1 then
      { w with buf := w.buf.pushn ' ' (target - 1), col := target }
    else if !w.atBol && t.exp == 0 && target > w.col + 1 then
      { w with buf := w.buf.pushn ' ' (target - w.col), col := target }
    else if !w.atBol && (t.ws || (!adjacent && pasteHazard w.prevKind w.prevText t.kind t.text)) then
      { w with buf := w.buf.push ' ', col := w.col + 1 }
    else w
  let len := t.text.utf8ByteSize
  { w with buf := w.buf ++ t.text, col := w.col + len, atBol := false,
           prevKind := t.kind, prevText := t.text, prevSfile := t.sfile, prevSline := t.sline,
           prevEnd := t.col + len }

/-- A line of its own, such as `#pragma ...` or `#ident ...`, at the given
presumed position. The following line is `line + 1`. -/
def directiveLine (w : Writer) (text : String) (file line : Nat) (sys : Bool) : Writer :=
  let w := startLine names w file line sys
  { w with buf := w.buf ++ text ++ "\n", curLine := line + 1, atBol := true, col := 1,
           prevKind := .placemarker }

def enter (w : Writer) (file : Nat) (sys : Bool) : Writer := marker names w file 1 sys "1"

def leave (w : Writer) (file line : Nat) (sys : Bool) : Writer := marker names w file line sys "2"

def finish (w : Writer) : String := if w.atBol then w.buf else w.buf.push '\n'

end Writer

end LeanCFrontend.InternalCpp
