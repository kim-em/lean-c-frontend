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

/-- The internal diagnostic of a checker failure on the lowered program
(`internal.check`): a frontend bug. -/
def checkErrorDiagnostic (e : Check.CheckError) : Diagnostic :=
  Diagnostic.error "internal.check"
    s!"internal error: the elaborated program is not well typed ({e.msg}); this is a bug in lean-cfront"
    (e.loc.map fun l => ⟨l, l⟩)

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
      | .error e => .error (t.diagnostics.push (checkErrorDiagnostic e))

/-- Lex, parse and type preprocessed text (`name` is the main file's
name), after the preprocessor's diagnostics `cppDiags`. The declarations
get their scopes and provenance as typing declares them (`declSource`,
with the digests `known` of the files read, when the caller has them). -/
def typePreprocessed (opts : Options) (name text : String)
    (prov? : Option InternalCpp.Provenance) (cppDiags : Array Diagnostic := #[])
    (known : String → Option String := fun _ => none) :
    Except (Array Diagnostic) Typed :=
  let shown (ds : Array Diagnostic) := if opts.noWarnings then withoutWarnings ds else ds
  let (toks, lexDiags, origins) := lexPreprocessed opts.dialect name text prov?
  let sys := Syntax.systemFiles toks
  let (tu, parseDiags) := Syntax.parse opts.dialect toks (opts.target.arch == "x86_64")
  let front := cppDiags ++ TokenOrigins.annotate origins (lexDiags.map (lexDiagnostic opts) ++ parseDiags)
  if front.any (·.severity == .error) then .error (shown front) else
  let (t, ds) := Elab.typeTranslationUnit opts sys tu (declSource toks origins known)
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
hashing them again (`declSource`). -/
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
below state it, and what `finishTyped` does with each outcome:
`elaborate_lower`, `elaborateBytes_lower`, `elaboratePreprocessed_lower`
and `elaborateOpts_lower` for the pure forms; `elaborateBytesWith_lower`,
`elaborateBytesIO_lower` and `elaborateIO_lower` for the IO forms, about a
run, with what the run did (`TypedRun`, `RecordedRun`, and
`typeSourceBytesWith_run` and `typeSourceBytesIO_run`; *The IO forms*
below); `elaborateFile_lower`, `Elab.elaborate_lower`,
`Elab.elaborateFull_lower` and `Elab.lowerOrReport_lower` for the
lower-level entry points, which do not run the checker, whose failures
always carry an error (and their corollaries `elaborateFile_lower_ok`,
`Elab.elaborate_lower_ok`, `Elab.elaborateFull_lower_ok` and
`Elab.lowerOrReport_ok`, for a result without one); and
`Pinned.runFrom_lower`, `Pinned.checked_lower`,
`Pinned.runInline_checkRun_lower` and `Pinned.checkRun_lower` for the
pinned environments of `include_c` and `inline_c`. -/

/-- An error from typing (preprocessing, parsing or typing) is returned as
it is. -/
theorem finishTyped_error (ds : Array Diagnostic) : finishTyped (.error ds) = .error ds := rfl

/-- A lowering failure is the internal diagnostic `internal.lower`, after
typing's warnings. -/
theorem finishTyped_lowerError (t : Typed) (e : TypedSource.LowerError)
    (h : TypedSource.lower t.program = .error e) :
    finishTyped (.ok t) = .error (t.diagnostics.push e.toDiagnostic) := by
  simp [finishTyped, h]

/-- A checker failure on the lowered program is the internal diagnostic
`internal.check` (`checkErrorDiagnostic`), after typing's warnings. -/
theorem finishTyped_checkError (t : Typed) (p : Ast.Program) (e : Check.CheckError)
    (hl : TypedSource.lower t.program = .ok p)
    (hc : Check.checkWellTyped t.program.target p = .error e) :
    finishTyped (.ok t) = .error (t.diagnostics.push (checkErrorDiagnostic e)) := by
  simp [finishTyped, hl, hc]

/-- A program that lowers and that the checker accepts is the result, with
typing's warnings. -/
theorem finishTyped_checked (t : Typed) (p : Ast.Program)
    (hl : TypedSource.lower t.program = .ok p)
    (hc : Check.checkWellTyped t.program.target p = .ok ()) :
    finishTyped (.ok t) = .ok { program := p, diagnostics := t.diagnostics } := by
  simp [finishTyped, hl, hc]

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

/-! ### The IO forms

What an IO entry point returns depends on what its actions read (the disk,
through the preprocessor's host), which no proof can know, so its theorem
is about a run: the action applied to a state of the world `w`, ending in
`w'` (`IO α` is `EST IO.Error IO.RealWorld α`, a function of the state).
When a run of an `elaborate` form succeeds, the run of its typing form from
the same state ends in the same state, with the same environment for the
recording forms, with a typed source tree `t` whose lowering is the
program, with typing's warnings; and `t` is the pure typing
(`typePreprocessed`) of what the preprocessor gave: its text, provenance
and diagnostics, and the digests of the files it read. That the recording
forms' `t` is also `typeSourceBytes` on the environment they return is
tested, not proved (`docs/INTERFACE.md`, *Staged elaboration*). -/

/-- A run of `f <$> x`: `x`'s, with its value mapped. -/
theorem io_map_run {α β : Type} (f : α → β) (x : IO α) (w : ST.Internal.Void IO.RealWorld) :
    (f <$> x) w = match x w with
      | .ok a w' => .ok (f a) w'
      | .error err w' => .error err w' := by
  show EST.bind x (EST.pure ∘ f) w = _
  simp only [EST.bind]
  cases x w <;> rfl

/-- A run of `x >>= f`: `x`'s, then `f`'s on its value. -/
theorem io_bind_run {α β : Type} (x : IO α) (f : α → IO β) (w : ST.Internal.Void IO.RealWorld) :
    (x >>= f) w = match x w with
      | .ok a w' => f a w'
      | .error err w' => .error err w' := by
  show EST.bind x f w = _
  simp only [EST.bind]
  cases x w <;> rfl

/-- A successful run of `x >>= f`: a successful run of `x`, then of `f` on
its value. -/
theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {w w' : ST.Internal.Void IO.RealWorld} {b : β}
    (h : (x >>= f) w = .ok b w') : ∃ a w₁, x w = .ok a w₁ ∧ f a w₁ = .ok b w' := by
  rw [io_bind_run] at h
  split at h
  next a w₁ hx => exact ⟨a, w₁, hx, h⟩
  next => cases h

/-- A run of `try x catch e => hd e`. -/
theorem io_tryCatch_run {α : Type} (x : IO α) (hd : IO.Error → IO α) (w : ST.Internal.Void IO.RealWorld) :
    (tryCatch x hd : IO α) w = match x w with
      | .ok a w' => .ok a w'
      | .error e w' => hd e w' := by
  show EST.tryCatch x hd w = _
  simp only [EST.tryCatch]
  cases x w <;> rfl

/-- A run of `pure a`. -/
theorem io_pure_run {α : Type} (a : α) (w : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) w = .ok a w := rfl

/-- What a successful run of `typeSourceBytesWith host env source file
digests` from `w` to `w'` giving the tree `t` did: the preprocessor's run
(`InternalCpp.runCore` through `host`) from `w` succeeded with the result
`r`, ending in `w₁`; `digests` ran from `w₁` to `w'`, giving `known`; and
`t` is the pure typing (`typePreprocessed`) of `r`'s text, provenance and
diagnostics, with `known`. -/
def TypedRun (host : InternalCpp.Host IO.RealWorld) (env : Env) (source : ByteArray) (file : String)
    (digests : IO (String → Option String)) (w w' : ST.Internal.Void IO.RealWorld) (t : Typed) : Prop :=
  ∃ r w₁ known,
    InternalCpp.runCore host (env.config (track := true) (collect := false)) env.predefined env.macros
      env.preIncludes file (some source) w = .ok r w₁ ∧
    r.1.ok = true ∧ digests w₁ = .ok known w' ∧
    typePreprocessed env.toOptions (displayName file) r.1.text r.1.provenance r.1.diagnostics known = .ok t

/-- A successful run of `typeSourceBytesWith` is a `TypedRun`. -/
theorem typeSourceBytesWith_run {host : InternalCpp.Host IO.RealWorld} {env : Env}
    {source : ByteArray} {file : String} {digests : IO (String → Option String)}
    {w w' : ST.Internal.Void IO.RealWorld} {t : Typed}
    (h : typeSourceBytesWith host env source file digests w = .ok (.ok t) w') :
    TypedRun host env source file digests w w' t := by
  simp only [typeSourceBytesWith] at h
  obtain ⟨⟨r, x⟩, w₁, hr, h⟩ := io_bind_ok h
  by_cases hok : r.ok
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨known, w₂, hk, h⟩ := io_bind_ok h
    simp only [io_pure_run, EST.Out.ok.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨(r, x), w₁, known, hr, hok, hk, h1⟩
  · simp [hok, io_pure_run] at h

/-- What a successful run of `typeSourceBytesIO env source file` from `w`
to `w'` giving the tree `t` and the environment `env'` did: it made the
record `record` (from `w` to `w₀`); `typeSourceBytesWith` through the disk
host recording into it (`InternalCpp.ioHost`) ran from `w₀` to `w₁` as
`TypedRun` says; reading the record (from `w₁` to `w'`) gave `rec`; and
`env'` is `env` with `rec`'s files added. -/
def RecordedRun (env : Env) (source : ByteArray) (file : String) (w w' : ST.Internal.Void IO.RealWorld)
    (t : Typed) (env' : Env) : Prop :=
  ∃ record w₀ w₁ rec,
    (IO.mkRef ({} : InternalCpp.Recorded) : IO _) w = .ok record w₀ ∧
    TypedRun (InternalCpp.ioHost env.lookup (some record) (onDisk := env.onDiskIO)) env source file
      (pure fun _ => none) w₀ w₁ t ∧
    (record.get : IO _) w₁ = .ok rec w' ∧
    env' = { env with files := rec.toFiles.fold (init := env.files) fun m p e => m.insert p e }

/-- A successful run of `typeSourceBytesIO` is a `RecordedRun`. -/
theorem typeSourceBytesIO_run {env env' : Env} {source : ByteArray} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {t : Typed}
    (h : typeSourceBytesIO env source file w = .ok (.ok t, env') w') :
    RecordedRun env source file w w' t env' := by
  simp only [typeSourceBytesIO] at h
  obtain ⟨record, w₀, h0, h⟩ := io_bind_ok h
  obtain ⟨r, w₁, hr, h⟩ := io_bind_ok h
  obtain ⟨rec, w₂, hg, h⟩ := io_bind_ok h
  simp only [io_pure_run, EST.Out.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨record, w₀, w₁, rec, h0, typeSourceBytesWith_run hr, hg, rfl⟩

/-- **Elaboration lowers the typed source tree** (`elaborateBytesWith`):
for a successful run, the run of `typeSourceBytesWith` from the same state
gives a tree `t`, the pure typing of the preprocessor's output on that run
(`TypedRun`), whose lowering is the program, with typing's warnings. -/
theorem elaborateBytesWith_lower {host : InternalCpp.Host IO.RealWorld} {env : Env}
    {source : ByteArray} {file : String} {digests : IO (String → Option String)}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated}
    (h : elaborateBytesWith host env source file digests w = .ok (.ok e) w') :
    ∃ t, typeSourceBytesWith host env source file digests w = .ok (.ok t) w' ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      TypedRun host env source file digests w w' t := by
  rw [elaborateBytesWith_eq, io_map_run] at h
  split at h
  next r w₁ hr =>
    simp only [EST.Out.ok.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨t, rfl, hl, hd⟩ := finishTyped_ok h1
    exact ⟨t, hr, hl, hd, typeSourceBytesWith_run hr⟩
  next => simp at h

/-- **Elaboration lowers the typed source tree** (`elaborateBytesIO`): for
a successful run, the run of `typeSourceBytesIO` from the same state gives
a tree `t` and the same environment, as `RecordedRun` says: the pure
typing of the preprocessor's output on that run, with the files it
recorded; the program is `t`'s lowering, with typing's warnings. -/
theorem elaborateBytesIO_lower {env env' : Env} {source : ByteArray} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated}
    (h : elaborateBytesIO env source file w = .ok (.ok e, env') w') :
    ∃ t, typeSourceBytesIO env source file w = .ok (.ok t, env') w' ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      RecordedRun env source file w w' t env' := by
  rw [elaborateBytesIO_eq, io_map_run] at h
  split at h
  next p w₁ hp =>
    obtain ⟨r, env₁⟩ := p
    simp only [EST.Out.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    obtain ⟨t, rfl, hl, hd⟩ := finishTyped_ok h1
    exact ⟨t, hp, hl, hd, typeSourceBytesIO_run hp⟩
  next => simp at h

/-- **Elaboration lowers the typed source tree** (`elaborateIO`): as
`elaborateBytesIO_lower`, with `typeSourceIO`, on the text's UTF-8 bytes. -/
theorem elaborateIO_lower {env env' : Env} {source : String} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated}
    (h : elaborateIO env source file w = .ok (.ok e, env') w') :
    ∃ t, typeSourceIO env source file w = .ok (.ok t, env') w' ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      RecordedRun env source.toUTF8 file w w' t env' :=
  elaborateBytesIO_lower h

/-- `Elab.lowerOrReport` (the lowering of `finishFile`, `Elab.elaborate`
and `lean-cfront`'s own pipeline): its program is the tree's lowering,
with the diagnostics given, unless lowering failed, and then its
diagnostics have an error (typing's, or `internal.lower`). -/
theorem Elab.lowerOrReport_lower {t : TypedSource.Program} {ds ds' : Array Diagnostic} {p : Ast.Program}
    (h : Elab.lowerOrReport t ds = (p, ds')) :
    (TypedSource.lower t = .ok p ∧ ds' = ds) ∨
      ∃ e, TypedSource.lower t = .error e ∧ ds'.any (·.severity == .error) = true := by
  simp only [Elab.lowerOrReport] at h
  split at h
  next q hq =>
    simp only [Prod.mk.injEq] at h
    exact .inl ⟨by rw [hq, h.1], h.2.symm⟩
  next e he =>
    refine .inr ⟨e, he, ?_⟩
    simp only [Prod.mk.injEq] at h
    rw [← h.2]
    split
    · assumption
    · simp only [TypedSource.LowerError.toDiagnostic, Diagnostic.error, Array.any_push, Bool.or_eq_true]
      exact .inr rfl

/-- `Elab.lowerOrReport` without an error: the program is the tree's
lowering, with the diagnostics given. -/
theorem Elab.lowerOrReport_ok {t : TypedSource.Program} {ds ds' : Array Diagnostic} {p : Ast.Program}
    (h : Elab.lowerOrReport t ds = (p, ds')) (hds : ds'.any (·.severity == .error) = false) :
    TypedSource.lower t = .ok p ∧ ds' = ds := by
  rcases Elab.lowerOrReport_lower h with h' | ⟨_, _, he⟩
  · exact h'
  · rw [hds] at he; cases he

/-- **The file's program lowers its typed source tree** (`elaborateFile`,
the file helper, with either preprocessor, of `lean-cfront --run` on
several files; `lean-cfront` on one file runs the same phases itself, to
time them, and `Elab.lowerOrReport_lower` states its lowering): for a run
that gives a program, the run of `typeFile` from the same state gives a
tree `t` and diagnostics, and the program is `t`'s lowering, with those
diagnostics, unless lowering failed (`internal.lower`, a frontend bug),
and then the diagnostics have an error. -/
theorem elaborateFile_lower {env : ExternalCpp.CheckedEnv} {opts : Options} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {ds' : Array Diagnostic} {p : Ast.Program}
    (h : elaborateFile env opts file w = .ok (ds', some p) w') :
    ∃ ds t, typeFile env opts file w = .ok (ds, some t) w' ∧
      ((TypedSource.lower t = .ok p ∧ ds' = ds) ∨
        ∃ e, TypedSource.lower t = .error e ∧ ds'.any (·.severity == .error) = true) := by
  rw [elaborateFile_eq, io_map_run] at h
  split at h
  next r w₁ hr =>
    simp only [EST.Out.ok.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨ds, ot⟩ := r
    cases ot with
    | none => simp [finishFile] at h1
    | some t =>
      cases hl : Elab.lowerOrReport t ds with
      | mk q qs =>
        simp only [finishFile, hl, Prod.mk.injEq, Option.some.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨ds, t, hr, Elab.lowerOrReport_lower hl⟩
  next => simp at h

/-- `elaborateFile_lower` for a result without an error: the program is
the lowering of the tree of the run of `typeFile` from the same state,
with its diagnostics. -/
theorem elaborateFile_lower_ok {env : ExternalCpp.CheckedEnv} {opts : Options} {file : String}
    {w w' : ST.Internal.Void IO.RealWorld} {ds' : Array Diagnostic} {p : Ast.Program}
    (h : elaborateFile env opts file w = .ok (ds', some p) w')
    (hds : ds'.any (·.severity == .error) = false) :
    ∃ ds t, typeFile env opts file w = .ok (ds, some t) w' ∧ TypedSource.lower t = .ok p ∧ ds' = ds := by
  obtain ⟨ds, t, ht, h' | ⟨_, _, he⟩⟩ := elaborateFile_lower h
  · exact ⟨ds, t, ht, h'⟩
  · rw [hds] at he; cases he

theorem Elab.elaborateFull_eq (opts : Options) (systemFiles : Std.HashSet String)
    (tu : Syntax.TranslationUnit) (src : Elab.DeclSource) :
    ((Elab.elaborateFull opts systemFiles tu src).1, (Elab.elaborateFull opts systemFiles tu src).2.1) =
      Elab.lowerOrReport (Elab.typeFull opts systemFiles tu src).1 (Elab.typeFull opts systemFiles tu src).2.1 := rfl

theorem Elab.elaborate_eq (opts : Options) (systemFiles : Std.HashSet String)
    (tu : Syntax.TranslationUnit) (src : Elab.DeclSource) :
    Elab.elaborate opts systemFiles tu src =
      Elab.lowerOrReport (Elab.typeTranslationUnit opts systemFiles tu src).1
        (Elab.typeTranslationUnit opts systemFiles tu src).2 := rfl

/-- **The elaborator's program lowers its typed source tree**
(`Elab.elaborateFull`, on a parsed translation unit): the program is the
lowering of the tree that `Elab.typeFull` gives, with its diagnostics,
unless lowering failed, and then the diagnostics have an error. -/
theorem Elab.elaborateFull_lower (opts : Options) (systemFiles : Std.HashSet String)
    (tu : Syntax.TranslationUnit) (src : Elab.DeclSource) :
    (TypedSource.lower (Elab.typeFull opts systemFiles tu src).1 = .ok (Elab.elaborateFull opts systemFiles tu src).1 ∧
      (Elab.elaborateFull opts systemFiles tu src).2.1 = (Elab.typeFull opts systemFiles tu src).2.1) ∨
    ∃ e, TypedSource.lower (Elab.typeFull opts systemFiles tu src).1 = .error e ∧
      (Elab.elaborateFull opts systemFiles tu src).2.1.any (·.severity == .error) = true :=
  Elab.lowerOrReport_lower (Elab.elaborateFull_eq opts systemFiles tu src).symm

/-- `Elab.elaborateFull_lower` for a result without an error. -/
theorem Elab.elaborateFull_lower_ok {opts : Options} {systemFiles : Std.HashSet String}
    {tu : Syntax.TranslationUnit} {src : Elab.DeclSource}
    (hds : (Elab.elaborateFull opts systemFiles tu src).2.1.any (·.severity == .error) = false) :
    TypedSource.lower (Elab.typeFull opts systemFiles tu src).1 = .ok (Elab.elaborateFull opts systemFiles tu src).1 ∧
      (Elab.elaborateFull opts systemFiles tu src).2.1 = (Elab.typeFull opts systemFiles tu src).2.1 :=
  Elab.lowerOrReport_ok (Elab.elaborateFull_eq opts systemFiles tu src).symm hds

/-- **The elaborator's program lowers its typed source tree**
(`Elab.elaborate`, on a parsed translation unit): the program is the
lowering of the tree that `Elab.typeTranslationUnit` gives, with its
diagnostics, unless lowering failed, and then the diagnostics have an
error. -/
theorem Elab.elaborate_lower (opts : Options) (systemFiles : Std.HashSet String)
    (tu : Syntax.TranslationUnit) (src : Elab.DeclSource) :
    (TypedSource.lower (Elab.typeTranslationUnit opts systemFiles tu src).1 =
        .ok (Elab.elaborate opts systemFiles tu src).1 ∧
      (Elab.elaborate opts systemFiles tu src).2 = (Elab.typeTranslationUnit opts systemFiles tu src).2) ∨
    ∃ e, TypedSource.lower (Elab.typeTranslationUnit opts systemFiles tu src).1 = .error e ∧
      (Elab.elaborate opts systemFiles tu src).2.any (·.severity == .error) = true :=
  Elab.lowerOrReport_lower (Elab.elaborate_eq opts systemFiles tu src).symm

/-- `Elab.elaborate_lower` for a result without an error. -/
theorem Elab.elaborate_lower_ok {opts : Options} {systemFiles : Std.HashSet String}
    {tu : Syntax.TranslationUnit} {src : Elab.DeclSource}
    (hds : (Elab.elaborate opts systemFiles tu src).2.any (·.severity == .error) = false) :
    TypedSource.lower (Elab.typeTranslationUnit opts systemFiles tu src).1 =
        .ok (Elab.elaborate opts systemFiles tu src).1 ∧
      (Elab.elaborate opts systemFiles tu src).2 = (Elab.typeTranslationUnit opts systemFiles tu src).2 :=
  Elab.lowerOrReport_ok (Elab.elaborate_eq opts systemFiles tu src).symm hds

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
