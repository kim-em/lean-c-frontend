/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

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
  records, 0 for a token that no macro produced.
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
  deriving Inhabited, Repr

namespace Tok

@[inline] def isPunct (t : Tok) (s : String) : Bool := t.kind == .punct && t.text == s
@[inline] def isIdent (t : Tok) (s : String) : Bool := t.kind == .ident && t.text == s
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
  deriving Inhabited, Repr

end LeanCFrontend.InternalCpp
