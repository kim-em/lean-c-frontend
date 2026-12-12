/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Util.Str

/-!
# The frontend driver

Preprocessing, followed by the later phases. Until the parser exists
(milestone 2), only translation units that are empty after preprocessing
are accepted.
-/

namespace LeanCFrontend

/-- Whether a line of preprocessed text carries no tokens: blank, or a
line marker `# <digits> ...`. -/
def isTokenFreeLine (line : String) : Bool :=
  let l := Str.trim line
  l.isEmpty ||
    (l.startsWith "#" && ((Str.firstChar? (Str.trimLeft (Str.drop l 1))).map Char.isDigit).getD false)

/-- Whether preprocessed text is an empty translation unit. -/
def isEmptyTranslationUnit (text : String) : Bool :=
  (text.splitOn "\n").all isTokenFreeLine

/-- The outcome of running the frontend on a file. -/
structure FrontendResult where
  diagnostics : Array Diagnostic
  /-- The number of external declarations, when elaboration succeeded. -/
  declarations : Option Nat

/-- Run the frontend on a file, with the external preprocessor environment
already probed. -/
def runFile (env : ExternalCpp.CppEnv) (opts : Options) (file : String) :
    IO FrontendResult := do
  if opts.cpp == .internal then
    let d := Diagnostic.error "unsupported.cpp-internal"
      "the built-in preprocessor (--cpp=internal) is not implemented yet"
    return { diagnostics := #[d], declarations := none }
  let r ← ExternalCpp.run env opts file
  if !r.ok then return { diagnostics := r.diagnostics, declarations := none }
  if isEmptyTranslationUnit r.text then
    return { diagnostics := r.diagnostics, declarations := some 0 }
  let d := Diagnostic.error "unsupported.parser"
    s!"{file}: only empty translation units are accepted until the parser is implemented"
  return { diagnostics := r.diagnostics.push d, declarations := none }

end LeanCFrontend
