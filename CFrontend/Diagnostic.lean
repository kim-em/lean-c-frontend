/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Diagnostics

Every diagnostic has a stable identifier, a severity, an optional source
range and a short message. Must-fail tests assert the identifier, never the
text.
-/

namespace CFrontend

/-- A source position. Lines and columns are 1-based; column 0 means that
the column is unknown (a host diagnostic that gives only a line). With the
external preprocessor, columns are columns in the preprocessed text. -/
structure SrcPos where
  file : String
  line : Nat
  col : Nat
  /-- The byte offset of the token in the text the lexer read (the
  preprocessed translation unit), which identifies the token occurrence
  even when `#line` gives two tokens the same presumed position; 0 for a
  position that is not a token's. -/
  offset : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

instance : ToString SrcPos :=
  ⟨fun p => if p.col == 0 then s!"{p.file}:{p.line}" else s!"{p.file}:{p.line}:{p.col}"⟩

/-- A source range; `stop` is the position of the last character. -/
structure SrcRange where
  start : SrcPos
  stop : SrcPos
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

inductive Severity where
  | error
  | warning
  | note
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

instance : ToString Severity :=
  ⟨fun | .error => "error" | .warning => "warning" | .note => "note"⟩

/-- A note attached to a diagnostic. -/
structure DiagNote where
  range : Option SrcRange := none
  message : String
  deriving DecidableEq, Repr, Inhabited, BEq

structure Diagnostic where
  /-- The stable identifier, for example `cpp.failed`. -/
  id : String
  severity : Severity
  range : Option SrcRange := none
  message : String
  notes : List DiagNote := []
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Diagnostic

def error (id msg : String) (range : Option SrcRange := none) : Diagnostic :=
  { id, severity := .error, range, message := msg }

def warning (id msg : String) (range : Option SrcRange := none) : Diagnostic :=
  { id, severity := .warning, range, message := msg }

/-- The human-readable form: `file:line:col: error: message [id]`. -/
def render (d : Diagnostic) : String :=
  let loc := match d.range with
    | some r => toString r.start ++ ": "
    | none => "lean-cfront: "
  let main := s!"{loc}{d.severity}: {d.message} [{d.id}]"
  let notes := d.notes.map fun n =>
    let l := match n.range with
      | some r => toString r.start ++ ": "
      | none => ""
    s!"\n{l}note: {n.message}"
  main ++ String.join notes

end Diagnostic

end CFrontend
