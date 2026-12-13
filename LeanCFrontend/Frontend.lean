/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Preprocess.Internal
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Elab.Decl
import LeanCFrontend.Util.Str

/-!
# The frontend driver

Preprocessing, followed by the later phases. Until the parser exists
(milestone 2), only translation units that are empty after preprocessing
are accepted.
-/

namespace LeanCFrontend

/-- Whether a line of preprocessed text is a line marker, in the form the
host preprocessor writes it: in column 1, `# `, a decimal line number, and
then either the end of the line or a space and a `"`-quoted file name,
optionally followed by flags (each a space and digits). A `#` produced by
macro expansion is never written in column 1, so it is not a marker. -/
def isLineMarker (line : String) : Bool :=
  let isDigits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit
  -- A quoted name: `"`, then characters with `\` escapes, then `"`; returns
  -- what follows the closing quote.
  let rec quoted : List Char → Option (List Char)
    | '\\' :: _ :: cs => quoted cs
    | '"' :: cs => some cs
    | _ :: cs => quoted cs
    | [] => none
  let flags : List Char → Bool
    | [] => true
    | ' ' :: cs => ((String.ofList cs).splitOn " ").all fun f => isDigits f.toList
    | _ => false
  -- Every other line is rejected before it is decoded: a line can be as long
  -- as the whole preprocessed text (a string literal of many megabytes).
  if !line.startsWith "# " then false else
  match (Str.trimRight line).toList with
  | '#' :: ' ' :: cs =>
    let (num, rest) := cs.span Char.isDigit
    isDigits num && match rest with
      | [] => true
      | ' ' :: '"' :: name => match quoted name with
        | some after => flags after
        | none => false
      | _ => false
  | _ => false

/-- Whether a line of preprocessed text carries no tokens: blank, or a
line marker. -/
def isTokenFreeLine (line : String) : Bool :=
  line.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c') ||
    isLineMarker line

/-- Whether preprocessed text is an empty translation unit. The lines are
views into `text`, and only line markers are copied, so a long line costs no
memory. -/
def isEmptyTranslationUnit (text : String) : Bool := Id.run do
  for line in text.split '\n' do
    let blank := line.all fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c'
    if !blank && !(line.startsWith "# " && isLineMarker line.toString) then return false
  return true

/-- The outcome of running the frontend on a file. -/
structure FrontendResult where
  diagnostics : Array Diagnostic
  /-- The syntax tree, when preprocessing succeeded. -/
  tu : Option Syntax.TranslationUnit
  /-- Files flagged as system headers by the preprocessor. -/
  systemFiles : Std.HashSet String := {}

/-- How a file is named in messages: `-` is the standard input. -/
def displayName (file : String) : String := if file == "-" then "<stdin>" else file

/-- Preprocess a file only. The text is present when preprocessing
succeeded. The environment comes from `ExternalCpp.probeChecked`, for the
target of `opts`. -/
def preprocessFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option String) := do
  if opts.cpp == .internal then
    -- The same guard as `ExternalCpp.run`: the search list was probed and
    -- checked for the target of the options.
    if env.target.name != opts.target.name then
      return (#[Diagnostic.error "cpp.target"
        s!"the preprocessing environment was checked for {env.target.name}, not for \
          {opts.target.name}"], none)
    let r ← InternalCpp.run env.env opts file
    return (r.diagnostics, if r.ok then some r.text else none)
  let r ← ExternalCpp.run env opts file
  return (r.diagnostics, if r.ok then some r.text else none)

/-- Run the preprocessor, lexer and parser on a file, with the external
preprocessor environment already probed and checked
(`ExternalCpp.probeChecked`). `-` is the standard input. -/
def parseFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO FrontendResult := do
  let (diags, text?) ← preprocessFile env opts file
  let some text := text? | return { diagnostics := diags, tu := none }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect (displayName file) text
  return { diagnostics := diags ++ ds, tu := some tu, systemFiles := sys }

/-- Preprocess, parse and elaborate a file. Elaboration runs only when
parsing produced no errors. -/
def elaborateFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option Ast.Program) := do
  let r ← parseFile env opts file
  let some tu := r.tu | return (r.diagnostics, none)
  if r.diagnostics.any (·.severity == .error) then return (r.diagnostics, none)
  let (p, ds) := Elab.elaborate opts r.systemFiles tu
  return (r.diagnostics ++ ds, some p)

end LeanCFrontend
