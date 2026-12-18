/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Frontend
import LeanCFrontend.Check.Checker

/-!
# The library entry points

`LeanCFrontend.elaborate env source` runs the built-in preprocessor, the lexer,
the parser, the elaborator and the checker (`Check.checkWellTyped`) on a
source text, in an explicit environment (`Env`), and gives either the
checked program or the diagnostics. It is a pure function: the
preprocessor reads headers from `env.files` (and the frontend's own headers
from memory), never from the disk.

`LeanCFrontend.elaborateIO` does the same but reads the headers that `env.files`
lacks from the disk, when the preprocessor first asks for them, and returns
the environment with those files added: `elaborate` on that environment and
the same text gives the same result.

`Env.probe` builds the environment that `lean-cfront` uses, from the host
compiler's search list (`ExternalCpp.probeChecked`).

`docs/INTERFACE.md`, *The Lean API*, describes these functions.
-/

namespace LeanCFrontend

/-- A successful elaboration. -/
structure Elaborated where
  /-- The elaborated program, which the checker has accepted. -/
  program : Ast.Program
  /-- The diagnostics (warnings and their notes; none is an error), in
  order. -/
  diagnostics : Array Diagnostic := #[]

/-- The diagnostics without warnings and the notes that follow a warning
(`-w`; the notes of an error are kept). -/
def withoutWarnings (ds : Array Diagnostic) : Array Diagnostic := Id.run do
  let mut out := #[]
  let mut inWarning := false
  for d in ds do
    match d.severity with
    | .warning => inWarning := true
    | .note => if !inWarning then out := out.push d
    | .error => inWarning := false; out := out.push d
  return out

/-- A successful typing (`typeSource`): the typed source tree (PLAN.md,
*Staged elaboration*). -/
structure Typed where
  /-- The typed source tree, which `TypedSource.lower` lowers. -/
  program : TypedSource.Program
  /-- The diagnostics (warnings and their notes; none is an error), in
  order: every diagnostic of the elaboration but the checker's. -/
  diagnostics : Array Diagnostic := #[]

/-- The elaboration that follows typing: `TypedSource.lower` and the
checker (`Check.checkWellTyped`), on the result of a typing entry point.
An error from typing is returned as it is; on success the warnings are
kept; a lowering failure is the internal diagnostic `internal.lower`, and
a checker failure `internal.check`, both bugs in the frontend, after the
warnings. -/
def finishTyped (r : Except (Array Diagnostic) Typed) : Except (Array Diagnostic) Elaborated :=
  match r with
  | .error ds => .error ds
  | .ok t =>
    match TypedSource.lower t.program with
    | .error e => .error (t.diagnostics.push e.toDiagnostic)
    | .ok p =>
      match Check.checkWellTyped t.program.target p with
      | .ok () => .ok { program := p, diagnostics := t.diagnostics }
      | .error e => .error (t.diagnostics.push (Diagnostic.error "internal.check"
          s!"internal error: the elaborated program is not well typed ({e.msg}); this is a bug in lean-cfront"
          (e.loc.map fun l => ⟨l, l⟩)))

/-- Lex, parse and type preprocessed text (`name` is the main file's
name), after the preprocessor's diagnostics `cppDiags`. The declarations
get their provenance (`annotateProvenanceTyped`, with the digests `known`
of the files read, when the caller has them). -/
def typePreprocessed (opts : Options) (name text : String)
    (prov? : Option InternalCpp.Provenance) (cppDiags : Array Diagnostic := #[])
    (known : String → Option String := fun _ => none) :
    Except (Array Diagnostic) Typed :=
  let shown (ds : Array Diagnostic) := if opts.noWarnings then withoutWarnings ds else ds
  let (toks, lexDiags, origins) := lexPreprocessed opts.dialect name text prov?
  let sys := Syntax.systemFiles toks
  let (tu, parseDiags) := Syntax.parse opts.dialect toks
  let front := cppDiags ++ TokenOrigins.annotate origins (lexDiags.map (lexDiagnostic opts) ++ parseDiags)
  if front.any (·.severity == .error) then .error (shown front) else
  let (t, ds) := Elab.typeTranslationUnit opts sys tu
  let t := annotateScopesTyped toks tu (annotateProvenanceTyped toks origins t known)
  let diags := front ++ TokenOrigins.annotate origins ds
  if diags.any (·.severity == .error) then .error (shown diags) else
  .ok { program := t, diagnostics := shown diags }

/-- Lex, parse, elaborate and check preprocessed text: `typePreprocessed`,
then `finishTyped`. -/
def elaboratePreprocessed (opts : Options) (name text : String)
    (prov? : Option InternalCpp.Provenance) (cppDiags : Array Diagnostic := #[])
    (known : String → Option String := fun _ => none) :
    Except (Array Diagnostic) Elaborated :=
  finishTyped (typePreprocessed opts name text prov? cppDiags known)

/-- Type the bytes `source`, the main file `file`, in the environment
`env`: the built-in preprocessor (reading only `env.files` and the
frontend's own headers), the lexer, the parser and typing. The result is
the typed source tree with its warnings, or every diagnostic when there is
an error. As `elaborateBytes`, which is this followed by `finishTyped`. -/
def typeSourceBytes (env : Env) (source : ByteArray) (file : String := "<input>") :
    Except (Array Diagnostic) Typed :=
  let r := InternalCpp.runPure env file source (track := true)
  if !r.ok then .error (if env.noWarnings then withoutWarnings r.diagnostics else r.diagnostics)
  else typePreprocessed env.toOptions (displayName file) r.text r.provenance r.diagnostics

/-- `typeSourceBytes` on the UTF-8 bytes of the source text `source`. -/
def typeSource (env : Env) (source : String) (file : String := "<input>") :
    Except (Array Diagnostic) Typed :=
  typeSourceBytes env source.toUTF8 file

/-- Elaborate the bytes `source`, the main file `file`, in the environment
`env`: the built-in preprocessor (reading only `env.files` and the
frontend's own headers), the lexer, the parser, typing, lowering and the
checker (`typeSourceBytes`, then `finishTyped`). The result is the checked
program with its warnings, or every diagnostic when there is an error.
`#include "..."` looks first in the directory of `file` (none for the
default name). The source is read as bytes, as the preprocessor reads every
file, so a byte that is not UTF-8 (in a comment, say) is accepted where the
preprocessor accepts it. -/
def elaborateBytes (env : Env) (source : ByteArray) (file : String := "<input>") :
    Except (Array Diagnostic) Elaborated :=
  finishTyped (typeSourceBytes env source file)

/-- `elaborateBytes` on the UTF-8 bytes of the source text `source`. -/
def elaborate (env : Env) (source : String) (file : String := "<input>") :
    Except (Array Diagnostic) Elaborated :=
  elaborateBytes env source.toUTF8 file

/-- `typeSourceBytes`, but with the preprocessor reading files through
`host` instead of `env.files` (`env` still gives everything else). After
preprocessing, `digests` may give the SHA-256 of the bytes `host` gave for
each file name, which the declarations' provenance then uses instead of
hashing them again (`annotateProvenanceTyped`). -/
def typeSourceBytesWith (host : InternalCpp.Host IO.RealWorld) (env : Env) (source : ByteArray)
    (file : String := "<input>") (digests : IO (String → Option String) := pure fun _ => none) :
    IO (Except (Array Diagnostic) Typed) := do
  let cfg := env.config (track := true) (collect := false)
  let (r, _) ← InternalCpp.runCore host cfg env.predefined env.macros env.preIncludes file (some source)
  if !r.ok then
    return .error (if env.noWarnings then withoutWarnings r.diagnostics else r.diagnostics)
  return typePreprocessed env.toOptions (displayName file) r.text r.provenance r.diagnostics
    (← digests)

/-- `elaborateBytes`, but with the preprocessor reading files through
`host` (`typeSourceBytesWith`, then `finishTyped`). -/
def elaborateBytesWith (host : InternalCpp.Host IO.RealWorld) (env : Env) (source : ByteArray)
    (file : String := "<input>") (digests : IO (String → Option String) := pure fun _ => none) :
    IO (Except (Array Diagnostic) Elaborated) :=
  finishTyped <$> typeSourceBytesWith host env source file digests

/-- `typeSourceBytes`, but a file that the environment lacks is read from
the disk (relative names from the working directory) when the
preprocessor first asks for it. Returns the result and the environment
with every file read from the disk added, with its canonical name and
`__TIMESTAMP__` when the preprocessor asked for them: `typeSourceBytes` on
it, with the same bytes and file name, gives the same result. -/
def typeSourceBytesIO (env : Env) (source : ByteArray) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Typed × Env) := do
  let record ← IO.mkRef ({} : InternalCpp.Recorded)
  let r ← typeSourceBytesWith (InternalCpp.ioHost env.lookup (some record) (onDisk := env.onDiskIO)) env source file
  let read := (← record.get).toFiles
  return (r, { env with files := read.fold (init := env.files) fun m p e => m.insert p e })

/-- `typeSourceBytesIO` on the UTF-8 bytes of the source text `source`. -/
def typeSourceIO (env : Env) (source : String) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Typed × Env) :=
  typeSourceBytesIO env source.toUTF8 file

/-- `elaborateBytes`, but a file that the environment lacks is read from
the disk (relative names from the working directory) when the
preprocessor first asks for it (`typeSourceBytesIO`, then `finishTyped`).
Returns the result and the environment with every file read from the disk
added, with its canonical name and `__TIMESTAMP__` when the preprocessor
asked for them: `elaborateBytes` on it, with the same bytes and file name,
gives the same result. -/
def elaborateBytesIO (env : Env) (source : ByteArray) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Elaborated × Env) :=
  (fun (r, e) => (finishTyped r, e)) <$> typeSourceBytesIO env source file

/-- `elaborateBytesIO` on the UTF-8 bytes of the source text `source`:
`elaborate` on the returned environment, with the same text and file name,
gives the same result. -/
def elaborateIO (env : Env) (source : String) (file : String := "<input>") :
    IO (Except (Array Diagnostic) Elaborated × Env) :=
  elaborateBytesIO env source.toUTF8 file


/-! ## Elaboration is typing followed by lowering

PLAN.md, milestone 18: for every elaboration entry point, a successful
result's program `p` satisfies `TypedSource.lower t = .ok p`, where `t` is
the typed source tree that the corresponding typing entry point gives on
the same input, and the warnings are typing's. Each entry point is
`finishTyped` of its typing entry point (by definition); the theorems
below state it, and what `finishTyped` does with each outcome. -/

/-- An error from typing (preprocessing, parsing or typing) is returned as
it is. -/
theorem finishTyped_error (ds : Array Diagnostic) : finishTyped (.error ds) = .error ds := rfl

/-- A lowering failure is the internal diagnostic `internal.lower`, after
typing's warnings. -/
theorem finishTyped_lowerError (t : Typed) (e : TypedSource.LowerError)
    (h : TypedSource.lower t.program = .error e) :
    finishTyped (.ok t) = .error (t.diagnostics.push e.toDiagnostic) := by
  simp [finishTyped, h]

/-- A successful elaboration's program is the lowering of the typed source
tree, and its diagnostics are typing's warnings. -/
theorem finishTyped_ok {r : Except (Array Diagnostic) Typed} {e : Elaborated}
    (h : finishTyped r = .ok e) :
    ∃ t, r = .ok t ∧ TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics := by
  unfold finishTyped at h
  split at h
  · cases h
  · rename_i t
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h; exact ⟨t, rfl, hp, rfl⟩
      · cases h

theorem elaboratePreprocessed_eq (opts : Options) (name text : String)
    (prov? : Option InternalCpp.Provenance) (cppDiags : Array Diagnostic)
    (known : String → Option String) :
    elaboratePreprocessed opts name text prov? cppDiags known =
      finishTyped (typePreprocessed opts name text prov? cppDiags known) := rfl

theorem elaborateBytes_eq (env : Env) (source : ByteArray) (file : String) :
    elaborateBytes env source file = finishTyped (typeSourceBytes env source file) := rfl

theorem elaborate_eq (env : Env) (source : String) (file : String) :
    elaborate env source file = finishTyped (typeSource env source file) := rfl

theorem elaborateBytesWith_eq (host : InternalCpp.Host IO.RealWorld) (env : Env) (source : ByteArray)
    (file : String) (digests : IO (String → Option String)) :
    elaborateBytesWith host env source file digests =
      finishTyped <$> typeSourceBytesWith host env source file digests := rfl

theorem elaborateBytesIO_eq (env : Env) (source : ByteArray) (file : String) :
    elaborateBytesIO env source file =
      (fun (r, e) => (finishTyped r, e)) <$> typeSourceBytesIO env source file := rfl

theorem elaborateIO_eq (env : Env) (source : String) (file : String) :
    elaborateIO env source file =
      (fun (r, e) => (finishTyped r, e)) <$> typeSourceIO env source file := rfl

/-- **Elaboration lowers the typed source tree** (`elaborateBytes`). -/
theorem elaborateBytes_lower {env : Env} {source : ByteArray} {file : String} {e : Elaborated}
    (h : elaborateBytes env source file = .ok e) :
    ∃ t, typeSourceBytes env source file = .ok t ∧ TypedSource.lower t.program = .ok e.program ∧
      e.diagnostics = t.diagnostics :=
  finishTyped_ok h

/-- **Elaboration lowers the typed source tree** (`elaborate`). -/
theorem elaborate_lower {env : Env} {source : String} {file : String} {e : Elaborated}
    (h : elaborate env source file = .ok e) :
    ∃ t, typeSource env source file = .ok t ∧ TypedSource.lower t.program = .ok e.program ∧
      e.diagnostics = t.diagnostics :=
  finishTyped_ok h

/-- **Elaboration lowers the typed source tree** (`elaboratePreprocessed`,
the form the external preprocessor's path uses). -/
theorem elaboratePreprocessed_lower {opts : Options} {name text : String}
    {prov? : Option InternalCpp.Provenance} {cppDiags : Array Diagnostic}
    {known : String → Option String} {e : Elaborated}
    (h : elaboratePreprocessed opts name text prov? cppDiags known = .ok e) :
    ∃ t, typePreprocessed opts name text prov? cppDiags known = .ok t ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics :=
  finishTyped_ok h

/-- The diagnostic of `elaborateOpts` for options that select the external
preprocessor. -/
def externalCppUnavailable : Diagnostic :=
  Diagnostic.error "cpp.external-unavailable"
    "the pure entry point uses the built-in preprocessor; the options select the external one (--cpp=external), which needs IO"

/-- Elaborate the source text `source` with the options `opts`, as
`elaborate` in the environment `Env.ofOptions opts`: the built-in
preprocessor, with the options' target, dialect, profile, macros,
`-include` files and `-I` directories, and no header files but the
frontend's own (so `#include` of a host header fails). The result is the
checked program. Options that select the external preprocessor
(`cpp := .external`) give the error `cpp.external-unavailable`, since
running it needs IO. Warnings are dropped; `elaborate` returns them. -/
def elaborateOpts (opts : Options) (source : String) : Except (Array Diagnostic) Ast.Program :=
  if opts.cpp == .external then .error #[externalCppUnavailable] else
  (·.program) <$> elaborate (Env.ofOptions opts) source

/-- **Elaboration lowers the typed source tree** (`elaborateOpts`): for
the options' environment, with the built-in preprocessor. -/
theorem elaborateOpts_lower {opts : Options} {source : String} {p : Ast.Program}
    (h : elaborateOpts opts source = .ok p) :
    ∃ t, typeSource (Env.ofOptions opts) source = .ok t ∧ TypedSource.lower t.program = .ok p := by
  unfold elaborateOpts at h
  split at h
  · cases h
  · cases he : elaborate (Env.ofOptions opts) source with
    | error ds => rw [he] at h; cases h
    | ok e =>
      rw [he] at h
      cases h
      obtain ⟨t, ht, hl, _⟩ := elaborate_lower he
      exact ⟨t, ht, hl⟩

/-- The environment that `lean-cfront` uses for the options `opts`, from a
checked probe of the host compiler (`ExternalCpp.probeChecked`): the
search list of the built-in preprocessor (`InternalCpp.envOf`), and the
options' target, dialect, profile, macros and `-include` files. Its files
are empty: `elaborateIO` reads them from the disk. Fails with the
diagnostic of `CheckedEnv.mismatch?` when `checked` was not probed for
these options. -/
def ExternalCpp.CheckedEnv.toEnv (checked : ExternalCpp.CheckedEnv) (opts : Options) :
    IO (Except Diagnostic Env) := do
  if let some d := checked.mismatch? opts then return .error d
  -- (`envOf` fails only when the minimal headers cannot be written.)
  try return .ok (← InternalCpp.envOf checked.env opts)
  catch e => return .error (Diagnostic.error "cpp.frontend-headers" (toString e))

/-- Probe the host compiler for `opts` and build its environment
(`ExternalCpp.probeChecked`, then `CheckedEnv.toEnv`). -/
def Env.probe (opts : Options := {}) : IO (Except Diagnostic Env) := do
  match ← ExternalCpp.probeChecked opts with
  | .error d => return .error d
  | .ok checked => checked.toEnv opts

end LeanCFrontend
