/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Options
import LeanCFrontend.Diagnostic
import LeanCFrontend.Preprocess.Predefined
import LeanCFrontend.Util.Str

/-!
# The external preprocessor

`--cpp=external` runs the host `cc -E` with a command line built here. The
command line is documented in `docs/PREPROCESSING.md`. In outline:

* `-undef -nostdinc`: the host compiler contributes no target macros, does
  not pre-include `stdc-predef.h`, and has no implicit include path;
* `-isystem` for each directory of the host compiler's own `#include <...>`
  search list, in its order, so the search order is pinned and visible;
* `-D` for each macro of `predefinedMacros`;
* the user's `-I`, `-D`/`-U` (in order) and `-include` options.

The host environment (compiler version, triple, sysroot and search list) is
probed once per run and recorded in `CppEnv`.
-/

namespace LeanCFrontend.ExternalCpp

/-- The probed preprocessing environment. -/
structure CppEnv where
  /-- The host compiler command. -/
  compiler : String
  /-- The first line of `compiler --version`. -/
  version : String
  /-- `compiler -dumpmachine`. -/
  triple : String
  /-- `compiler -print-sysroot` (empty when there is none). -/
  sysroot : String
  /-- `compiler -print-file-name=include`: the compiler's builtin headers. -/
  builtinIncludeDir : String
  /-- The compiler's `#include <...>` search list, in order. -/
  systemIncludeDirs : Array String
  deriving Repr, Inhabited, BEq

/-- Extract the `#include <...>` search list from the stderr of
`cc -E -v`. -/
def parseSearchList (stderr : String) : Array String := Id.run do
  let mut inList := false
  let mut dirs := #[]
  for line in stderr.splitOn "\n" do
    if line.startsWith "#include <...> search starts here:" then
      inList := true
    else if line.startsWith "End of search list." then
      inList := false
    else if inList && line.startsWith " " then
      -- Clang marks framework directories; neither target has them.
      let d := Str.trim line
      if !d.endsWith "(framework directory)" then dirs := dirs.push d
  return dirs

private def runCapture (cmd : String) (args : Array String) :
    IO (Except String IO.Process.Output) := do
  try
    let out ← IO.Process.output { cmd, args, stdin := .null }
    return .ok out
  catch e =>
    return .error s!"cannot run '{cmd}': {e}"

/-- Probe the host compiler. -/
def probe (cc : String) : IO (Except String CppEnv) := do
  let firstLine (s : String) := Str.trim ((s.splitOn "\n").headD "")
  let run1 (args : Array String) : ExceptT String IO String := do
    let out ← ExceptT.mk (runCapture cc args)
    if out.exitCode != 0 then
      throw s!"'{cc} {" ".intercalate args.toList}' failed: {Str.trim out.stderr}"
    return out.stdout
  let go : ExceptT String IO CppEnv := do
    let version := firstLine (← run1 #["--version"])
    let triple := firstLine (← run1 #["-dumpmachine"])
    let sysroot := firstLine (← run1 #["-print-sysroot"])
    let builtin := firstLine (← run1 #["-print-file-name=include"])
    let out ← ExceptT.mk (runCapture cc #["-E", "-v", "-x", "c", "/dev/null", "-o", "/dev/null"])
    if out.exitCode != 0 then
      throw s!"'{cc} -E -v' failed: {Str.trim out.stderr}"
    let dirs := parseSearchList out.stderr
    if dirs.isEmpty then
      throw s!"could not read the #include search list of '{cc}'"
    return { compiler := cc, version, triple, sysroot, builtinIncludeDir := builtin,
             systemIncludeDirs := dirs }
  go.run

/-- Check that the host compiler preprocesses for the selected target. -/
def checkTarget (env : CppEnv) (t : Target) : Except String Unit :=
  let tripleParts := env.triple.splitOn "-"
  if tripleParts.headD "" != t.arch then
    .error s!"host compiler '{env.compiler}' targets '{env.triple}', not {t.name}; \
      use --cc to select a compiler for {t.arch}"
  else if !tripleParts.contains "linux" then
    .error s!"host compiler '{env.compiler}' targets '{env.triple}', which is not Linux"
  else .ok ()

/-- The arguments (after the compiler name) of the preprocessing command for
`file`. The output goes to standard output. -/
def cppArgs (env : CppEnv) (opts : Options) (file : String) : Array String := Id.run do
  let mut args : Array String := #["-E", "-x", "c", opts.dialect.hostStdFlag,
    "-undef", "-nostdinc"]
  for d in env.systemIncludeDirs do
    args := args ++ #["-isystem", d]
  for m in predefinedMacros opts.target opts.dialect do
    args := args.push ("-D" ++ m.toDefineArg)
  -- Make sure no fortification wrapper is enabled by a distribution default.
  args := args.push "-U_FORTIFY_SOURCE"
  for d in opts.includeDirs do
    args := args.push ("-I" ++ d)
  for m in opts.macros do
    match m with
    | .define a => args := args.push ("-D" ++ a)
    | .undef n => args := args.push ("-U" ++ n)
  for f in opts.preIncludes do
    args := args ++ #["-include", f]
  args := args.push file
  return args

/-- Quote a word for a POSIX shell, only when necessary. -/
def shellQuote (s : String) : String :=
  let safe (c : Char) : Bool :=
    c.isAlphanum || "_@%+=:,./-".contains c
  if !s.isEmpty && s.all safe then s
  else "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The full command, for `--print-cpp-command`. -/
def cppCommandLine (env : CppEnv) (opts : Options) (file : String) : String :=
  " ".intercalate ((#[env.compiler] ++ cppArgs env opts file).toList.map shellQuote)

/-- A description of the probed environment, for `--print-cpp-env`. -/
def CppEnv.describe (env : CppEnv) : String :=
  s!"compiler: {env.compiler}\nversion: {env.version}\ntriple: {env.triple}\n\
    sysroot: {env.sysroot}\nbuiltin-include-dir: {env.builtinIncludeDir}\n" ++
  String.join (env.systemIncludeDirs.toList.map fun d => s!"system-include-dir: {d}\n")

/-- Turn one line of host-compiler stderr into a diagnostic. Lines of the
form `file:line:col: severity: message` keep their location. -/
def parseHostDiagnostic (line : String) : Option Diagnostic :=
  let line := Str.trimRight line
  if line.isEmpty then none else
  let parts := line.splitOn ": "
  match parts with
  | loc :: sev :: rest =>
    let sevOf : String → Option Severity
      | "error" | "fatal error" => some .error
      | "warning" => some .warning
      | "note" => some .note
      | _ => none
    match sevOf sev with
    | some s =>
      let locParts := loc.splitOn ":"
      let range : Option SrcRange :=
        match locParts.reverse with
        | c :: l :: fileRev =>
          match l.toNat?, c.toNat? with
          | some ln, some cn =>
            let p : SrcPos := { file := ":".intercalate fileRev.reverse, line := ln, col := cn }
            some ⟨p, p⟩
          | _, _ => none
        | _ => none
      let id := match s with
        | .error => "cpp.error"
        | .warning => "cpp.warning"
        | .note => "cpp.note"
      some { id, severity := s, range, message := ": ".intercalate rest }
    | none => none
  | _ => none

/-- The result of running the external preprocessor. -/
structure Result where
  /-- The preprocessed text (empty if preprocessing failed). -/
  text : String
  /-- Diagnostics reported by the host preprocessor. -/
  diagnostics : Array Diagnostic
  /-- Whether the host preprocessor succeeded. -/
  ok : Bool

/-- Run the external preprocessor on `file`. -/
def run (env : CppEnv) (opts : Options) (file : String) : IO Result := do
  match ← runCapture env.compiler (cppArgs env opts file) with
  | .error e =>
    return { text := "", diagnostics := #[Diagnostic.error "cpp.failed" e], ok := false }
  | .ok out =>
    -- Lines of the form `file:line:col: severity: message` become
    -- diagnostics; context lines ("In file included from", source excerpts)
    -- are dropped. Unrecognised output is kept whole, so nothing is lost.
    let mut diags : Array Diagnostic :=
      (out.stderr.splitOn "\n").toArray.filterMap parseHostDiagnostic
    if diags.isEmpty && !(Str.trim out.stderr).isEmpty then
      diags := #[Diagnostic.warning "cpp.output" (Str.trim out.stderr)]
    let ok := out.exitCode == 0
    if !ok && !(diags.any (·.severity == .error)) then
      diags := diags.push (Diagnostic.error "cpp.failed"
        s!"the external preprocessor exited with status {out.exitCode}")
    return { text := if ok then out.stdout else "", diagnostics := diags, ok }

end LeanCFrontend.ExternalCpp
