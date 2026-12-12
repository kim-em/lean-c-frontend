/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the MIT licence, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Syntax.Parser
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
  /-- The syntax tree, when preprocessing succeeded. -/
  tu : Option Syntax.TranslationUnit

/-- Run the preprocessor, lexer and parser on a file, with the external
preprocessor environment already probed. -/
def parseFile (env : ExternalCpp.CppEnv) (opts : Options) (file : String) :
    IO FrontendResult := do
  if opts.cpp == .internal then
    let d := Diagnostic.error "unsupported.cpp-internal"
      "the built-in preprocessor (--cpp=internal) is not implemented yet"
    return { diagnostics := #[d], tu := none }
  let r ← ExternalCpp.run env opts file
  if !r.ok then return { diagnostics := r.diagnostics, tu := none }
  let (tu, ds) := Syntax.parseText opts.dialect file r.text
  return { diagnostics := r.diagnostics ++ ds, tu := some tu }

end LeanCFrontend
