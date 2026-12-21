/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target
import LeanCFrontend.Dialect
import LeanCFrontend.Profile
import LeanCFrontend.MacroOption
import LeanCFrontend.Ast.Expr
import LeanCFrontend.Warnings

/-!
# Options
-/

namespace LeanCFrontend

/-- Which preprocessor to use. -/
inductive CppMode where
  /-- The host `cc -E`, invoked as documented in `docs/PREPROCESSING.md`. -/
  | external
  /-- The built-in preprocessor (milestone 11). -/
  | internal
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The default limit on the size of the preprocessed text: 64 MiB, several
times the largest real translation units (the SQLite amalgamation is about
9 MB preprocessed). -/
def defaultMaxPreprocessedBytes : Nat := 64 * 1024 * 1024

/-- The limit on the size of the external preprocessor's diagnostics (its
standard error): 16 MiB, room for a hundred thousand diagnostic lines. -/
def defaultMaxDiagnosticBytes : Nat := 16 * 1024 * 1024

/-- Options that determine the meaning of a translation unit. -/
structure Options where
  target : Target := Target.x86_64_linux
  dialect : Dialect := Dialect.default
  /-- The built-in preprocessor by default (milestone 11); `--cpp=external`
  selects the host's. -/
  cpp : CppMode := .internal
  /-- The host C compiler: the external preprocessor, and the probe of the
  `#include <...>` search list for both preprocessors. -/
  hostCC : String := "cc"
  includeDirs : Array String := #[]
  macros : Array MacroOption := #[]
  /-- `-include` files, in order. -/
  preIncludes : Array String := #[]
  /-- `-fpermissive`. -/
  permissive : Bool := false
  /-- `-w`: suppress warnings. -/
  noWarnings : Bool := false
  /-- `--max-preprocessed-size=BYTES`: the largest preprocessed text accepted
  from the external preprocessor (diagnostic `cpp.output-limit` beyond it). -/
  maxPreprocessedBytes : Nat := defaultMaxPreprocessedBytes
  /-- The most diagnostic text (standard error) accepted from the external
  preprocessor (diagnostic `cpp.diagnostic-limit` beyond it). -/
  maxDiagnosticBytes : Nat := defaultMaxDiagnosticBytes
  /-- Record every integer constant expression the elaborator folds, with
  its value (`--emit=constfold-check`). -/
  recordFolds : Bool := false
  /-- Check, at the end of each function body, that its typed tree
  declares every automatic object typing made, each in its scope
  (`TypedSource.checkDecls`; `--emit=locals-check`, a test aid): a
  mismatch is the error `internal.locals`. -/
  checkLocals : Bool := false
  /-- The elaboration profile (`--reject=`): the feature classes rejected
  with `profile.*` diagnostics, whose predefined macros both preprocessors
  see. -/
  profile : Profile := {}
  /-- Builtins the embedder declares (`Env.builtins`). -/
  builtins : Array Ast.BuiltinDecl := #[]
  /-- `--elementwise-builtins`: accept Clang's
  `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}` on
  `float` and `double` (`Ast.Builtin.elementwise`), for which
  `__has_builtin` is then 1 in both preprocessors (`Env.elementwiseBuiltins`). -/
  elementwiseBuiltins : Bool := false
  /-- `--minimal-math`: the minimal variant of the frontend's `<math.h>`,
  which defines only `isnan` and `signbit`, on functions that test the
  bits (`Env.minimalMath`). -/
  minimalMath : Bool := false
  /-- `-fcommon` (GCC's; `-fno-common`, the default since GCC 10, turns it
  off again): every external tentative definition that is not thread-local,
  weak or in a named section, and whose last tentative definition does not
  have the attribute `nocommon`, is a common symbol (`GlobalVar.common`), as
  if that definition had the attribute `common` (docs/INTERFACE.md,
  *Tentative definitions*). -/
  fcommon : Bool := false
  /-- `--empty-params-as-void` (#430, #460): it only refuses programs. A
  call with arguments whose callee designates a function whose *definition*
  has an empty identifier list (`void f() { ... }`, which C23 6.7.6.3p13
  makes `(void)`) is `expr.call-args`, before or after the definition. The
  definition keeps its C17 type, without a prototype, so a program without
  such a call elaborates as without the option. No effect in the C23
  dialects, where `()` is `(void)` already (docs/INTERFACE.md, *Empty
  parameter lists*). -/
  emptyParamsAsVoid : Bool := false
  /-- The warning options (#473): `-WNAME`, `-Wno-NAME`, `-Werror=NAME`,
  `-Wno-error=NAME`, `-Werror`, `-Wno-error` and `-pedantic-errors`, in the
  order given, which GCC's meaning depends on (`warningState`). Elaboration
  refuses the options it cannot carry out (`WarningOption.refusal`:
  `option.unknown-warning`, `option.unsupported-warning`); the others give
  the diagnostics of the supported names (`WarningName`) GCC 14's kinds
  (docs/INTERFACE.md, *Warning options*). -/
  warnings : Array WarningOption := #[]

instance : Inhabited Options := ⟨{}⟩

/-- The state of the supported warning `n` under the options
(`warningState`). -/
def Options.warningState (o : Options) (n : WarningName) : WarningState :=
  LeanCFrontend.warningState o.warnings n

end LeanCFrontend
