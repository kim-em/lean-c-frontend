/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Util.Json

/-!
# Diagnostics

Every diagnostic has a stable identifier, a severity, an optional source
range and a short message, plus notes and the chain of macro expansions it
arose in. Must-fail tests assert the identifier, never the text.

`Diagnostic.toJson` is the machine-readable form written by
`--diagnostics=json`, documented in `docs/INTERFACE.md` (section
*Diagnostics*) and described by `docs/diagnostics.schema.json`.
-/

namespace LeanCFrontend

/-- A source position. Lines and columns are 1-based; column 0 means that
the column is unknown (a host diagnostic that gives only a line). With the
external preprocessor, columns are columns in the preprocessed text. -/
structure SrcPos where
  file : String
  line : Nat
  col : Nat
  /-- The token's byte offset in its file's text (#402): in the lines of
  the text the lexer read (the preprocessed translation unit) that the
  line markers assign to `file`, without the line markers and the blank
  lines, one after another. So it does not depend on what comes before
  the file in the unit, or on the names of other files: a header's
  tokens have the same offsets in every unit that includes it alike. In
  one unit, `file` and `offset` identify the token occurrence, even when
  `#line` gives two tokens the same presumed position, and order the
  tokens of one file; `Ast.Program.sections` orders the tokens of
  different files. 0 also for a position that is not a token's. -/
  offset : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- How a token's text relates to the source (PLAN.md, *Source fidelity*).
A token with a spelling range is `spelled`; the others were made by the
preprocessor, and their range is that of what they were made from instead:

* `pasted`: by `##`, the range of the `##` operator with its operands in
  the replacement list (and of the earlier operands, for a chain of
  pastes);
* `stringised`: by `#`, the range of the `#` and its parameter in the
  replacement list;
* `predefined`: by a predefined or command-line macro (`__LINE__`,
  `__x86_64__`, `-DN=1`), the range of the macro's name where it was
  invoked;
* `embedded`: by `#embed`, from the bytes of a resource, the range of the
  directive name;
* `pragma`: by `_Pragma`, a pragma, the range of `_Pragma ( ... )` (a
  `#pragma` directive is `spelled`: its range is the directive's, from
  the `#` to its last token). -/
inductive SpellKind where
  | spelled
  | pasted
  | stringised
  | predefined
  | embedded
  | pragma
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

def SpellKind.name : SpellKind → String
  | .spelled => "spelled" | .pasted => "pasted" | .stringised => "stringised"
  | .predefined => "predefined" | .embedded => "embedded" | .pragma => "pragma"

def SpellKind.code : SpellKind → Nat
  | .spelled => 0 | .pasted => 1 | .stringised => 2 | .predefined => 3 | .embedded => 4
  | .pragma => 5

def SpellKind.ofCode : Nat → SpellKind
  | 1 => .pasted | 2 => .stringised | 3 => .predefined | 4 => .embedded | 5 => .pragma
  | _ => .spelled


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

/-- One step of the chain of macro expansions that produced the tokens a
diagnostic is about: the expansion of `macro` at `range`. -/
structure MacroExpansion where
  «macro» : String
  range : Option SrcRange := none
  deriving DecidableEq, Repr, Inhabited, BEq

structure Diagnostic where
  /-- The stable identifier, for example `cpp.failed`. -/
  id : String
  severity : Severity
  range : Option SrcRange := none
  message : String
  notes : List DiagNote := []
  /-- The macro expansions the diagnostic arose in, innermost first. Only
  the built-in preprocessor records them; with the external preprocessor
  this is always empty. -/
  expansion : List MacroExpansion := []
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

/-- The `format` member of a diagnostic in JSON. -/
def jsonFormat : String := "cfrontend/diagnostic"
/-- The version of the JSON form of diagnostics. -/
def jsonVersion : Nat := 1

def posJson (p : SrcPos) : Json :=
  .obj #[("file", .str p.file), ("line", .num p.line), ("col", .num p.col)]

def rangeJson : Option SrcRange → Json
  | some r => .obj #[("start", posJson r.start), ("end", posJson r.stop)]
  | none => .null

/-- The JSON form of a diagnostic (`--diagnostics=json`), one object per
diagnostic. -/
def toJson (d : Diagnostic) : Json :=
  .obj #[("format", .str jsonFormat), ("version", .num jsonVersion), ("id", .str d.id),
    ("severity", .str (toString d.severity)), ("message", .str d.message),
    ("range", rangeJson d.range),
    ("notes", .arr (d.notes.toArray.map fun n =>
      .obj #[("message", .str n.message), ("range", rangeJson n.range)])),
    ("expansion", .arr (d.expansion.toArray.map fun e =>
      .obj #[("macro", .str e.macro), ("range", rangeJson e.range)]))]

end Diagnostic

end LeanCFrontend
