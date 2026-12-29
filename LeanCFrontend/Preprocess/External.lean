/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Options
import LeanCFrontend.Diagnostic
import LeanCFrontend.Preprocess.Predefined
import LeanCFrontend.Preprocess.Headers
import LeanCFrontend.Util.Str
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# The external preprocessor

`--cpp=external` runs the host `cc -E` with a command line built here. The
command line is documented in `docs/PREPROCESSING.md`. In outline:

* every host-compiler process runs with `LC_ALL=C`, and with `LANG`,
  `LANGUAGE` and the include-path variables (`CPATH`, `C_INCLUDE_PATH`,
  `CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`) removed from its environment;
* `-undef -nostdinc`: the host compiler contributes no target macros, does
  not pre-include `stdc-predef.h`, and has no implicit include path;
* `-isystem` for each `C_INCLUDE_PATH` directory, then for the directory of
  the frontend's own headers (`LeanCFrontend.Headers`), then for each
  directory of the host compiler's own `#include <...>` search list, in its
  order;
* `-D` for each standard macro whose host value differs from ours, and for
  each macro of `predefinedMacros` that the host does not already define
  with the same value;
* the user's `-I` options, then the `CPATH` directories as `-I`, then the
  user's `-D`/`-U` (in order), then `-include` of the frontend's
  `__lean_cfront_features.h` (`__has_builtin` and the like for this
  frontend) and the user's `-include` options.

The host environment is probed once per run and recorded in `CppEnv`.
-/

namespace LeanCFrontend.ExternalCpp

/-- The kind of host compiler. -/
inductive Family where
  | gcc
  | clang
  deriving DecidableEq, Repr, Inhabited, BEq

instance : ToString Family := ⟨fun | .gcc => "gcc" | .clang => "clang"⟩

/-- The probed preprocessing environment. -/
structure CppEnv where
  /-- The host compiler command. -/
  compiler : String
  /-- The first line of `compiler --version`. -/
  version : String := ""
  /-- GCC or Clang, from the host's own predefined macros. -/
  family : Family := .gcc
  /-- `__GNUC__` (GCC) or `__clang_major__` (Clang) of the host. -/
  majorVersion : Nat := 0
  /-- `compiler -dumpmachine`. -/
  triple : String
  /-- `compiler -print-sysroot` (empty when there is none), or `none` when
  the compiler does not support `-print-sysroot` (Clang). -/
  sysroot : Option String := some ""
  /-- `compiler -print-file-name=include`: the compiler's builtin headers. -/
  builtinIncludeDir : String
  /-- The compiler's `#include <...>` search list, in order. -/
  systemIncludeDirs : Array String
  /-- The host's own predefined macros for its default target and dialect
  (`compiler -dM -E` without `-undef`), as `(name, body)` pairs. -/
  nativeMacros : Array (String × String) := #[]
  /-- The dialect the environment was probed for: `stdFlag` and `undefKept`
  depend on it, so preprocessing with it requires the same dialect in the
  options (`run`). -/
  dialect : Dialect := Dialect.default
  /-- The `-std=` flag passed for `dialect`. -/
  stdFlag : String
  /-- The macros among `standardMacros` and `predefinedMacros` that the host
  preprocessor still defines under `-undef`, with their expansions as the
  host stringises them (`#` applied to the expansion). -/
  undefKept : Array (String × String) := #[]
  /-- The macros that the host preprocessor defines under `-undef
  -nostdinc` for the probed dialect and that are neither standard macros nor
  predefined macros of this frontend (GCC 15's `__STDC_EMBED_FOUND__`, for
  example): the command line undefines them. -/
  hostOnlyMacros : Array String := #[]
  /-- The directories of `CPATH` from the frontend's environment, as
  written. Each run drops those that are then the directory of the
  frontend's own headers (`CppEnv.forRun`). -/
  cpathDirs : Array String := #[]
  /-- The directories of `C_INCLUDE_PATH` from the frontend's environment,
  as written. Each run drops those that are then the directory of the
  frontend's own headers (`CppEnv.forRun`). -/
  cIncludePathDirs : Array String := #[]
  /-- The directory of the frontend's own headers (`Headers.materialise`);
  empty for none. A run with the setting `minimalMath` uses its sibling of
  the minimal headers instead (`CppEnv.forRunWith`). -/
  frontendIncludeDir : String := ""
  deriving Repr, Inhabited, BEq

/-- Changes to the environment of every host-compiler process: a fixed
locale, so that its messages can be parsed, and no include-path variables
(their directories are passed explicitly instead). -/
def childEnv : Array (String × Option String) :=
  #[("LC_ALL", some "C"), ("LANG", none), ("LANGUAGE", none), ("CPATH", none),
    ("C_INCLUDE_PATH", none), ("CPLUS_INCLUDE_PATH", none), ("OBJC_INCLUDE_PATH", none)]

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

/-- Parse `#define NAME BODY` lines (the output of `-dM`). Function-like
macros are recorded under their name, with the parameter list kept at the
start of the body. -/
def parseDefines (out : String) : Array (String × String) := Id.run do
  let mut ms := #[]
  for line in out.splitOn "\n" do
    if line.startsWith "#define " then
      let rest := Str.drop line "#define ".length
      let nameChars := rest.toList.takeWhile fun c => c.isAlphanum || c == '_'
      let name := String.ofList nameChars
      let body := Str.drop rest name.length
      let body := if body.startsWith " " then Str.drop body 1 else body
      ms := ms.push (name, body)
  return ms

/-- Split the value of a search-path variable (`CPATH`, `C_INCLUDE_PATH`)
as GCC does: elements are separated by `:`, and an empty element means the
current directory. An empty value contributes nothing. -/
def splitSearchPath (v : String) : Array String :=
  if v.isEmpty then #[] else
  (v.splitOn ":").toArray.map fun d => if d.isEmpty then "." else d

/-- An operand that the host driver must read as a path: one that starts
with `@` would be an `@file` response file, and one that starts with `-` an
option (`-I -` is GCC's obsolete `-I-`), so both are passed as `./...`. -/
def protectAt (s : String) : String :=
  if s.startsWith "@" || s.startsWith "-" then "./" ++ s else s

/-- A directory of `CPATH` or `C_INCLUDE_PATH`, or the directory of the
frontend's own headers, as an operand of `-I` or `-isystem` that the host
driver reads as the very path (`protectAt`), and not under the sysroot: as
`-I` and `-isystem` operands, GCC reads a leading `=` or `$SYSROOT` as the
sysroot (GCC manual, *Directory Options*), and Clang a leading `=` of `-I`.
GCC reads the directories of `CPATH` and `C_INCLUDE_PATH` literally, and
Clang those of `C_INCLUDE_PATH` (established with both as black boxes,
with and without `--sysroot`; Clang reads a `CPATH` directory as `-I`).
The frontend gives the variables GCC's meaning on both, so such a path is
passed as `./...` too. The alias filter (`dropOwnDir`) resolves the same
operand. -/
def literalDir (s : String) : String :=
  if s.startsWith "=" || s.startsWith "$SYSROOT" then "./" ++ s else protectAt s

/-- The directories of `dirs` (from `CPATH` or `C_INCLUDE_PATH`) but those
that are now the directory `own` of the frontend's own headers (#288), by
real path (`realpath`) of the path the command line passes (`literalDir`):
a symbolic link to it, a spelling with `..` or `.`, the directory under its
own name, and its real path when its own name has a symbolic link in it.
The command line passes the directory once, under its own name and at its
own place (`cppArgs`), so that the bundled headers are found there, before
the directories after it, and named by it, as without such an entry. A
directory that `realpath` does not show to be the same (under a bind
mount) is kept. The paths are resolved when called, against the working
directory and the links of that moment, so a probed environment keeps the
variables' directories as they are written and each run filters them
(`CppEnv.forRun`). -/
def dropOwnDir (own : String) (dirs : Array String) : IO (Array String) := do
  let real (p : String) : IO (Option String) := do
    try
      if ← System.FilePath.isDir p then return some (← IO.FS.realPath p).toString
      return none
    catch _ => return none
  if own.isEmpty then return dirs
  let some r ← real (literalDir own) | return dirs
  dirs.filterM fun d => return (← real (literalDir d)) != some r

/-- The environment for one preprocessing run or command line: `env` with
the `CPATH` and `C_INCLUDE_PATH` directories that are the directory of the
frontend's own headers at this moment dropped (`dropOwnDir`, #288). The
probed environment keeps them as written, since it can be reused after the
working directory or a symbolic link changes. -/
def CppEnv.forRun (env : CppEnv) : IO CppEnv := do
  return { env with cpathDirs := ← dropOwnDir env.frontendIncludeDir env.cpathDirs,
                    cIncludePathDirs := ← dropOwnDir env.frontendIncludeDir env.cIncludePathDirs }

/-- `forRun`, and with the setting `minimalMath` (`minimal`) the directory
of the minimal headers (`Headers.headersFor true`) in place of the probed
one: its sibling `Headers.minimalSibling`, which is written first (see
`Headers.materialiseIn`) for `write`, and also dropped from the `CPATH`
and `C_INCLUDE_PATH` directories. The probed environment names the
directory of the full headers alone, so one probe serves both settings,
and the full headers' directory, and so its name, are those of a run
without the setting. -/
def CppEnv.forRunWith (env : CppEnv) (minimal : Bool) (write : Bool := false) :
    IO (Except String CppEnv) := do
  let env ← env.forRun
  if !minimal || env.frontendIncludeDir.isEmpty then return .ok env
  let d := Headers.minimalSibling env.frontendIncludeDir
  if write then
    if let .error e ← Headers.materialiseIn d (minimal := true) then return .error e
  return .ok { env with frontendIncludeDir := d, cpathDirs := ← dropOwnDir d env.cpathDirs,
                        cIncludePathDirs := ← dropOwnDir d env.cIncludePathDirs }

/-- The marker that starts each output line of the `-undef` probe. -/
def probeMarker : String := "__lean_cfront_probe__"

/-- The probe text: for each name, a line with the name and its expansion,
both stringised, if and only if the name is defined. -/
def undefProbeText (names : List String) : String :=
  "#define __lean_cfront_s(x) #x\n#define __lean_cfront_x(x) __lean_cfront_s(x)\n" ++
  String.join (names.map fun n =>
    s!"#ifdef {n}\n{probeMarker} __lean_cfront_s({n}) __lean_cfront_x({n})\n#endif\n")

/-- Parse the output of the `-undef` probe into `(name, stringised
expansion)` pairs. -/
def parseUndefProbe (out : String) : Array (String × String) := Id.run do
  let mut r := #[]
  for line in out.splitOn "\n" do
    let line := Str.trim line
    if line.startsWith (probeMarker ++ " \"") then
      let rest := Str.drop line (probeMarker.length + 2)
      match rest.splitOn "\" " with
      | name :: vals => r := r.push (name, Str.trim ("\" ".intercalate vals))
      | [] => pure ()
  return r

/-- The string literal that `#` produces for a macro body made of
`body`'s tokens: white space between tokens becomes one space, and `"` and
`\` are escaped (our bodies contain them only inside literals). -/
def stringise (body : String) : String := Id.run do
  let mut o := ""
  let mut pendingSpace := false
  for c in (Str.trim body).toList do
    if c == ' ' || c == '\t' then pendingSpace := true
    else
      if pendingSpace then o := o.push ' '
      pendingSpace := false
      if c == '"' || c == '\\' then o := o.push '\\'
      o := o.push c
  return "\"" ++ o ++ "\""

/-- Run a host-compiler process with `childEnv`, capturing its output. The
standard input is `input?` when given, the frontend's own standard input
when `inheritStdin`, and otherwise empty. -/
def runCapture (cmd : String) (args : Array String) (input? : Option String := none)
    (inheritStdin := false) : IO (Except String IO.Process.Output) := do
  try
    if inheritStdin then
      let child ← IO.Process.spawn
        { cmd, args, env := childEnv, stdin := .inherit, stdout := .piped, stderr := .piped }
      let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
      let err ← child.stderr.readToEnd
      let exitCode ← child.wait
      let out ← IO.ofExcept outTask.get
      return .ok { exitCode, stdout := out, stderr := err }
    else
      return .ok (← IO.Process.output { cmd, args, env := childEnv } input?)
  catch e =>
    return .error s!"cannot run '{cmd}': {e}"

/-- The output of `runLimited`. -/
structure LimitedOutput where
  exitCode : UInt32
  stdout : String
  stderr : String
  /-- Whether the standard output exceeded its limit; the process was then
  killed, and `stdout` is empty. -/
  exceeded : Bool := false
  /-- Whether the standard error exceeded its limit; the process was then
  killed, and `stdout` and `stderr` are empty. -/
  errExceeded : Bool := false
  /-- The bytes of the standard output when they are not UTF-8: `stdout` is
  then their decoding with each byte that is not UTF-8 replaced by U+FFFD
  (`String.fromUTF8Lossy`), which `nonUtf8Diagnostics` locates. -/
  stdoutBytes : Option ByteArray := none

/-- Read `h` to its end, but at most `limit` bytes: `none` beyond that. -/
def readAtMost (h : IO.FS.Handle) (limit : Nat) : IO (Option ByteArray) :=
  let rec loop (fuel : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let chunk ← h.read 65536
      if chunk.isEmpty then return some acc
      let acc := acc ++ chunk
      if acc.size > limit then return none
      loop fuel acc
  -- Each chunk but the last has at least one byte, so `limit + 2` rounds
  -- suffice to read `limit + 1` bytes.
  loop (limit + 2) ByteArray.empty

/-- Run a host-compiler process with `childEnv`, as `runCapture` does, but
read at most `limit` bytes of its standard output and at most `errLimit`
bytes of its standard error: beyond either, the process and its
subprocesses are killed, so that a runaway expansion or a flood of
diagnostics cannot exhaust memory. -/
def runLimited (cmd : String) (args : Array String) (limit errLimit : Nat)
    (inheritStdin := false) : IO (Except String LimitedOutput) := do
  try
    -- A process group of its own, so that killing it also kills the
    -- driver's subprocesses (GCC's `cc1`), which hold the pipes open.
    let child ← IO.Process.spawn
      { cmd, args, env := childEnv, stdin := if inheritStdin then .inherit else .null,
        stdout := .piped, stderr := .piped, setsid := true }
    -- The process is reaped (`wait`) only after both readers have finished,
    -- so neither kills it after that.
    let errTask ← IO.asTask (prio := .dedicated) do
      let err? ← readAtMost child.stderr errLimit
      if err?.isNone then child.kill
      return err?
    let out? ← readAtMost child.stdout limit
    if out?.isNone then child.kill
    let err? ← IO.ofExcept errTask.get
    let exitCode ← child.wait
    match err?, out? with
    | none, _ => return .ok { exitCode, stdout := "", stderr := "", errExceeded := true }
    | some err, none =>
      return .ok { exitCode, stdout := "", stderr := String.fromUTF8Lossy err, exceeded := true }
    | some err, some out =>
      -- Diagnostics that are not UTF-8 (a `#warning` with such a byte) are
      -- kept, with U+FFFD, so that the output is still checked.
      let stderr := String.fromUTF8Lossy err
      match String.fromUTF8? out with
      | some stdout => return .ok { exitCode, stdout, stderr }
      | none => return .ok { exitCode, stdout := String.fromUTF8Lossy out, stderr, stdoutBytes := some out }
  catch e =>
    return .error s!"cannot run '{cmd}': {e}"

/-- The macros that an elaboration profile, or the minimal `<math.h>`, adds to
`predefinedMacros`. -/
def profileMacroNames : List String :=
  ((predefinedMacros Target.x86_64_linux Dialect.default (p := Profile.rejectAll) (minimalMath := true)).map
    (·.name)).filter
    fun n => !((predefinedMacros Target.x86_64_linux Dialect.default).map (·.name)).contains n

/-- How the probe runs the host compiler: given the command, its arguments
(the target's `Target.ccFlags` first) and the standard input (`none`:
empty), the process's exit code with its captured standard output and
standard error, or an error message when it cannot be run or its output
cannot be captured or decoded. An error (or an exception the runner
throws) for a request the probe awaits fails the probe (`cpp.probe` from
`probeChecked`); a nonzero exit code is the host compiler's answer, which
the probe may accept (`-print-sysroot`, a dialect flag it then retries).
The default, `ProbeRunner.default`, is `runCapture`, which runs it with
`childEnv`. Another runner (one that replays recorded outputs, say) must
give what `runCapture` would give now: for the same command as it is found
from the working directory and `PATH`, the same arguments and standard
input, the same environment after `childEnv`'s changes, and the same files
and directories the host compiler reads (its installation, and the include
directories its search list names). The probe parses its answers as the
host compiler's, and only the facts `validateTarget` compares are checked
against the target (`probeChecked`).

The probe makes nine requests at once, from tasks of their own, so a
runner's calls can overlap. More can follow: for Clang in `gnu99`, a check
of `-std=gnu11` and, when it passes, the two macro probes for it; and, when
the host compiler refuses the dialect's first `-std=` flag and the dialect
has others, a check of each other flag tried, then the two macro probes
for the one accepted. The probe can return, with an error or after such a
retry, while requests it no longer needs are still running. -/
abbrev ProbeRunner :=
  String → Array String → Option String → IO (Except String IO.Process.Output)

/-- The probe's default runner: `runCapture`. -/
def ProbeRunner.default : ProbeRunner := fun cmd args input? => runCapture cmd args input?

/-- Probe the host compiler for the options `opts` (compiler, dialect and
target), running every host-compiler process through `runner`
(`ProbeRunner`). Also reads `CPATH` and `C_INCLUDE_PATH`, and writes the
frontend's own headers (`Headers.materialise`). -/
def probe (opts : Options) (runner : ProbeRunner := ProbeRunner.default) :
    IO (Except String CppEnv) := do
  let cc := opts.hostCC
  let firstLine (s : String) := Str.trim ((s.splitOn "\n").headD "")
  -- The host-compiler runs are independent (but for the dialect flag, see
  -- below), so they are all started at once: run one after the other, they
  -- take a large part of the time of a small translation unit.
  -- The target's own options (`Target.ccFlags`, `-mlong-double-64`) come
  -- first in every run, so that the host's predefined macros describe it.
  let start (args : Array String) (input? : Option String := none) :
      IO (Task (Except IO.Error (Except String IO.Process.Output))) :=
    IO.asTask (prio := .dedicated) (runner cc (opts.target.ccFlags.toArray ++ args) input?)
  let await (t : Task (Except IO.Error (Except String IO.Process.Output))) :
      ExceptT String IO IO.Process.Output :=
    match t.get with
    | .ok r => ExceptT.mk (pure r)
    | .error e => throw s!"cannot run '{cc}': {e}"
  let await1 (args : Array String) (t : Task (Except IO.Error (Except String IO.Process.Output))) :
      ExceptT String IO String := do
    let out ← await t
    if out.exitCode != 0 then
      throw s!"'{cc} {" ".intercalate args.toList}' failed: {Str.trim out.stderr}"
    return out.stdout
  let run (args : Array String) (input? : Option String := none) :
      ExceptT String IO IO.Process.Output := do await (← start args input?)
  let run1 (args : Array String) (input? : Option String := none) :
      ExceptT String IO String := do await1 args (← start args input?)
  -- Which of our macros the host still defines under `-undef`, and which
  -- others it defines, under the dialect flag `f`. The names do not depend
  -- on the profile: those of the default profile, and the ones a profile
  -- adds.
  let names := (standardMacros opts.dialect ++ predefinedMacros opts.target opts.dialect).map
    (·.name) ++ profileMacroNames
  let undefArgs (f : String) := #["-E", "-P", "-x", "c", f, "-undef", "-nostdinc", "-"]
  let hostOnlyArgs (f : String) := #["-dM", "-E", "-x", "c", f, "-undef", "-nostdinc", "/dev/null"]
  let flagArgs (f : String) := #[f, "-E", "-x", "c", "/dev/null", "-o", "/dev/null"]
  let go : ExceptT String IO CppEnv := do
    let tVersion ← start #["--version"]
    let tNative ← start #["-dM", "-E", "-x", "c", "/dev/null"]
    let tTriple ← start #["-dumpmachine"]
    let tSysroot ← start #["-print-sysroot"]
    let tBuiltin ← start #["-print-file-name=include"]
    let tSearch ← start #["-E", "-v", "-x", "c", "/dev/null", "-o", "/dev/null"]
    -- The dialect flag is the first of `hostStdFlags` that the host
    -- accepts; the runs that use it are started with the first one, which
    -- the host usually accepts.
    let f0 := opts.dialect.hostStdFlags.headD ""
    let tFlag0 ← start (flagArgs f0)
    let tUndef0 ← start (undefArgs f0) (some (undefProbeText names))
    let tHostOnly0 ← start (hostOnlyArgs f0)
    let version := firstLine (← await1 #["--version"] tVersion)
    let native := parseDefines (← await1 #["-dM", "-E", "-x", "c", "/dev/null"] tNative)
    let lookup (n : String) := (native.find? (·.1 == n)).map (·.2)
    let family : Family := if (lookup "__clang__").isSome then .clang else .gcc
    let majorVersion := ((lookup (if family == .clang then "__clang_major__" else "__GNUC__")).bind
      String.toNat?).getD 0
    let triple := firstLine (← await1 #["-dumpmachine"] tTriple)
    -- Clang has no `-print-sysroot`; its failure means "not reported".
    let sysrootOut ← await tSysroot
    let sysroot := if sysrootOut.exitCode == 0 then some (firstLine sysrootOut.stdout) else none
    let builtin := firstLine (← await1 #["-print-file-name=include"] tBuiltin)
    let out ← await tSearch
    if out.exitCode != 0 then
      throw s!"'{cc} -E -v' failed: {Str.trim out.stderr}"
    let dirs := parseSearchList out.stderr
    if dirs.isEmpty then
      throw s!"could not read the #include search list of '{cc}'"
    let mut stdFlag := ""
    -- Clang reads `u"x"`, `U"x"` and `u8"x"` as an identifier and a string
    -- in `gnu99` (GCC, and the built-in preprocessor, as one literal); in
    -- `gnu11` it agrees. Every macro comes from the frontend (`-undef`),
    -- `__STDC_VERSION__` included, so the flag changes nothing else.
    if family == .clang && opts.dialect == ⟨.c99, true⟩ then
      if (← run (flagArgs "-std=gnu11")).exitCode == 0 then stdFlag := "-std=gnu11"
    if stdFlag.isEmpty then
      if (← await tFlag0).exitCode == 0 then stdFlag := f0
      else
        for f in opts.dialect.hostStdFlags.drop 1 do
          if stdFlag.isEmpty then
            let o ← run (flagArgs f)
            if o.exitCode == 0 then stdFlag := f
    if stdFlag.isEmpty then
      throw s!"'{cc}' accepts none of {", ".intercalate opts.dialect.hostStdFlags} \
        (needed for -std={opts.dialect})"
    let (undefOut, hostOnlyOut) ← if stdFlag == f0 then
        pure (← await1 (undefArgs f0) tUndef0, ← await1 (hostOnlyArgs f0) tHostOnly0)
      else
        pure (← run1 (undefArgs stdFlag) (some (undefProbeText names)),
          ← run1 (hostOnlyArgs stdFlag))
    let kept := parseUndefProbe undefOut
    let hostOnly := (parseDefines hostOnlyOut).filterMap fun (n, _) =>
      if names.contains n then none else some n
    let cpath := splitSearchPath ((← IO.getEnv "CPATH").getD "")
    let cip := splitSearchPath ((← IO.getEnv "C_INCLUDE_PATH").getD "")
    let own ← ExceptT.mk Headers.materialise
    return { compiler := cc, version, family, majorVersion, triple, sysroot,
             builtinIncludeDir := builtin, systemIncludeDirs := dirs, nativeMacros := native,
             dialect := opts.dialect, stdFlag, undefKept := kept, hostOnlyMacros := hostOnly,
             cpathDirs := cpath, cIncludePathDirs := cip,
             frontendIncludeDir := own }
  go.run

/-- The host macros that must agree with the target for the host's headers
to describe it: the ABI facts (data model, type sizes, byte order) and the
architecture and OS. -/
def abiMacroNames (t : Target) : List String :=
  [s!"__{t.arch}__", "__linux__", "__LP64__", "_LP64", "__ILP32__", "_ILP32", "__CHAR_BIT__",
   "__CHAR_UNSIGNED__", "__SIZEOF_SHORT__", "__SIZEOF_INT__", "__SIZEOF_LONG__",
   "__SIZEOF_LONG_LONG__", "__SIZEOF_INT128__", "__SIZEOF_POINTER__", "__SIZEOF_FLOAT__", "__SIZEOF_DOUBLE__",
   "__SIZEOF_LONG_DOUBLE__", "__SIZEOF_SIZE_T__", "__SIZEOF_PTRDIFF_T__", "__SIZEOF_WCHAR_T__",
   "__SIZEOF_WINT_T__", "__SIZE_TYPE__", "__PTRDIFF_TYPE__", "__WCHAR_TYPE__", "__BYTE_ORDER__",
   -- The format of `long double`, not just its size: x87 extended precision
   -- (64-bit significand) on x86-64, so `-mlong-double-128` is rejected, and
   -- binary128 (113-bit significand) on AArch64.
   "__LDBL_MANT_DIG__",
   -- The size of the smallest enumerated type: 4 on AArch64 (AAPCS64), 1
   -- under `-fshort-enums`, which would lay enumerations out differently.
   -- GCC does not define it on x86-64.
   "__ARM_SIZEOF_MINIMAL_ENUM"]

/-- Check that the probed host compiler preprocesses for the target `t`: its
triple names the architecture and Linux, and its own predefined macros give
the target's ABI (so that, for example, a wrapper adding `-mx32` or
`-m32` is rejected). The target must be one of the built-in targets
(`Target.all`, compared with `Target.sameFacts`): the host's headers make
choices of their own (glibc's `<stdint.h>` picks the type of
`int_fast32_t`, for example) that agree with a built-in target, which the
tests check, but not with an arbitrary record. This checks the facts of
`env` only; a `CheckedEnv` comes from `probeChecked`, which probes and
checks in one step. -/
def validateTarget (env : CppEnv) (t : Target) : Except String Unit := do
  unless Target.all.any (·.sameFacts t) do
    throw s!"the target record '{t.name}' is not one of the built-in targets \
      ({", ".intercalate (Target.all.map (·.name))}) with its facts unchanged; \
      the external preprocessor supports only those"
  let tripleParts := env.triple.splitOn "-"
  if tripleParts.headD "" != t.arch then
    throw s!"host compiler '{env.compiler}' targets '{env.triple}', not {t.name}; \
      use --cc to select a compiler for {t.arch} (such as {t.arch}-linux-gnu-gcc)"
  if !tripleParts.contains "linux" then
    throw s!"host compiler '{env.compiler}' targets '{env.triple}', which is not Linux"
  let ours := predefinedMacros t Dialect.default
  let showV (v : Option String) := match v with
    | some b => s!"'{b}'"
    | none => "undefined"
  for n in abiMacroNames t do
    let o := (ours.find? (·.name == n)).map (·.body)
    let h := (env.nativeMacros.find? (·.1 == n)).map (·.2)
    if o != h then
      throw s!"host compiler '{env.compiler}' does not use the {t.name} ABI: {n} is \
        {showV h} there but {showV o} on {t.name}; use --cc to select a compiler for {t.name}"

/-- An environment probed by `probeChecked` and accepted by `validateTarget`
for `target`. Only `probeChecked` makes one (the constructor is private), and
it checks the very environment it probed, so a `CppEnv` edited by a caller
(another `compiler`, say) never becomes one. Preprocessing (`run`, and
`preprocessFile` and `parseFile` in `LeanCFrontend.Frontend`) needs one, so no
caller can preprocess with the headers of another ABI. `run` also requires
the options to give this same target record (`Target.sameFacts`), and the
host compiler (`CppEnv.compiler`) and the dialect (`CppEnv.dialect`) the
environment was probed for, so the command line never mixes the facts of
two targets, two compilers or two dialects. -/
structure CheckedEnv where
  private mk ::
  /-- The probed environment. -/
  env : CppEnv
  /-- The target it was checked against. -/
  target : Target

/-- Probe the host compiler for `opts` (`probe`) and check it for the target
of `opts` (`validateTarget`). A failure is a diagnostic: `cpp.probe` when
the probe fails, `cpp.target` when the check does. The host compiler runs
through `runner` (`ProbeRunner`); when the probe succeeds on what it
returns, the target is checked on the environment parsed from it, as for
the default runner. -/
def probeChecked (opts : Options) (runner : ProbeRunner := ProbeRunner.default) :
    IO (Except Diagnostic CheckedEnv) := do
  match ← probe opts runner with
  | .error e => return .error (Diagnostic.error "cpp.probe" e)
  | .ok env =>
    match validateTarget env opts.target with
    | .error e => return .error (Diagnostic.error "cpp.target" e)
    | .ok () => return .ok ⟨env, opts.target⟩

/-- How the command line sets one of our macros, given what the host
preprocessor already defines under `-undef`. -/
inductive MacroAction where
  /-- The host does not define it: `-D`. -/
  | define
  /-- The host defines it with the same expansion: nothing to pass. -/
  | keep
  /-- The host defines it differently: redefine it. -/
  | redefine
  deriving DecidableEq, Repr

def macroAction (env : CppEnv) (m : MacroDef) : MacroAction :=
  match env.undefKept.find? (·.1 == m.name) with
  | none => .define
  | some (_, v) => if m.params.isNone && v == stringise m.body then .keep else .redefine

/-- The macros (standard and predefined) that the command line redefines
over a host definition. GCC warns about each of these; the warning is
filtered out (`filterRedefinitions`). -/
def redefinedMacros (env : CppEnv) (opts : Options) : List String :=
  ((standardMacros opts.dialect ++ predefinedMacros opts.target opts.dialect (p := opts.profile) (minimalMath := opts.minimalMath)).filter
    (macroAction env · == .redefine)).map (·.name)

/-- The arguments (after the compiler name) of the preprocessing command for
`file`. The output goes to standard output. The `CPATH` and
`C_INCLUDE_PATH` directories are passed as `env` has them: a run filters
them first (`CppEnv.forRun`). -/
def cppArgs (env : CppEnv) (opts : Options) (file : String) : Array String := Id.run do
  let caret := match env.family with
    | .gcc => "-fno-diagnostics-show-caret"
    | .clang => "-fno-caret-diagnostics"
  let mut args : Array String :=
    opts.target.ccFlags.toArray ++ #["-E", "-x", "c", env.stdFlag, "-undef", "-nostdinc", caret]
  for d in env.cIncludePathDirs do
    args := args ++ #["-isystem", literalDir d]
  if !env.frontendIncludeDir.isEmpty then
    args := args ++ #["-isystem", literalDir env.frontendIncludeDir]
  for d in env.systemIncludeDirs do
    args := args ++ #["-isystem", d]
  for m in standardMacros opts.dialect ++ predefinedMacros opts.target opts.dialect (p := opts.profile) (minimalMath := opts.minimalMath) do
    match macroAction env m with
    | .define => args := args.push ("-D" ++ m.toDefineArg)
    | .keep => pure ()
    | .redefine =>
      -- Clang's `-U` of a non-builtin macro is silent, and its redefinition
      -- warning spans several lines, so Clang gets `-U` then `-D`. GCC
      -- warns about `-U` as well, so it gets `-D` alone, and its two-line
      -- warning is filtered out.
      if env.family == .clang then args := args.push ("-U" ++ m.name)
      args := args.push ("-D" ++ m.toDefineArg)
  -- A macro the host keeps under `-undef` that is not ours for these options
  -- (one that the profile omits, such as `__SIZEOF_INT128__`).
  let ours := (standardMacros opts.dialect ++
    predefinedMacros opts.target opts.dialect (p := opts.profile) (minimalMath := opts.minimalMath)).map (·.name)
  for (n, _) in env.undefKept do
    if !ours.contains n then args := args.push ("-U" ++ n)
  -- The host's own macros describe the host, not this frontend.
  for n in env.hostOnlyMacros do
    args := args.push ("-U" ++ n)
  -- Make sure no fortification wrapper is enabled by a distribution default.
  args := args.push "-U_FORTIFY_SOURCE"
  for d in opts.includeDirs do
    args := args ++ #["-I", protectAt d]
  for d in env.cpathDirs do
    args := args ++ #["-I", literalDir d]
  -- A joined `-D`/`-U` keeps the option and its operand in one argument;
  -- an empty operand is passed separately so it is not lost.
  let joined (opt a : String) : Array String := if a.isEmpty then #[opt, a] else #[opt ++ a]
  for m in opts.macros do
    match m with
    | .define a => args := args ++ joined "-D" a
    | .undef n => args := args ++ joined "-U" n
  -- The frontend's feature queries, before the user's `-include` files.
  -- Whether they include the libc builtins follows the profile alone,
  -- through a macro after the user's `-D` and `-U`, which the features
  -- header removes (`Headers.features`), as the built-in preprocessor
  -- answers from the profile (`InternalCpp.Config.noLibcBuiltins`).
  -- The macro is removed, then defined when the profile says so, so that
  -- a user's `-D` or `-U` of it cannot change the answers, and its `-D`
  -- never redefines the user's (which the host would warn about). The
  -- header removes it, so the source never sees it, as with the built-in
  -- preprocessor, which removes the user's (`Headers.privateFlags`).
  let flag (on : Bool) (m : String) (args : Array String) : Array String :=
    let args := args.push ("-U" ++ m)
    if on then args.push ("-D" ++ m) else args
  if !env.frontendIncludeDir.isEmpty then
    args := flag (opts.profile.rejects .libcBuiltin) Headers.noLibcBuiltinsMacro args
  -- So do the alloca builtins, from the alloca class alone
  -- (`InternalCpp.Config.noAllocaBuiltins`).
  if !env.frontendIncludeDir.isEmpty then
    args := flag (opts.profile.rejects .alloca) Headers.noAllocaMacro args
  -- So does `__has_extension(c_atomic)`, from the atomics class alone, in
  -- the same way (`InternalCpp.Config.noAtomics`).
  if !env.frontendIncludeDir.isEmpty then
    args := flag (opts.profile.rejects .atomics) Headers.noAtomicsMacro args
  -- So do the elementwise builtins, from the option alone, in the same way
  -- (`InternalCpp.Config.elementwiseBuiltins`).
  if !env.frontendIncludeDir.isEmpty then
    args := flag opts.elementwiseBuiltins Headers.elementwiseBuiltinsMacro args
  if !env.frontendIncludeDir.isEmpty then
    args := args ++ #["-include", protectAt (env.frontendIncludeDir ++ "/" ++ Headers.featuresName)]
  for f in opts.preIncludes do
    args := args ++ #["-include", protectAt f]
  -- `-` alone is the standard input.
  args := args.push (if file == "-" then file else protectAt file)
  return args

/-- Quote a word for a POSIX shell, only when necessary. -/
def shellQuote (s : String) : String :=
  let safe (c : Char) : Bool :=
    c.isAlphanum || "_@%+=:,./-".contains c
  if !s.isEmpty && s.all safe then s
  else "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The `env` prefix that reproduces `childEnv` in a shell. -/
def envPrefix : List String :=
  "env" :: (childEnv.toList.filterMap fun (k, v) => if v.isNone then some s!"-u {k}" else none) ++
    (childEnv.toList.filterMap fun (k, v) => v.map fun v => s!"{k}={v}")

/-- The full command, for `--print-cpp-command`. `env` would read a
compiler path that contains `=` as an assignment, so such a compiler is run
through `sh -c 'exec "$@"' sh`. -/
def cppCommandLine (env : CppEnv) (opts : Options) (file : String) : String :=
  let run := if env.compiler.contains '=' then
      ["sh", "-c", shellQuote "exec \"$@\"", "sh"]
    else []
  " ".intercalate (envPrefix ++ run ++
    (#[env.compiler] ++ cppArgs env opts file).toList.map shellQuote)

/-- A description of the probed environment, for `--print-cpp-env`. -/
def CppEnv.describe (env : CppEnv) : String :=
  let sysroot := env.sysroot.getD "(not reported by the compiler)"
  let lines (k : String) (ds : Array String) := String.join (ds.toList.map fun d => s!"{k}: {d}\n")
  s!"compiler: {env.compiler}\nversion: {env.version}\nfamily: {env.family}\n\
    major-version: {env.majorVersion}\ntriple: {env.triple}\n\
    sysroot: {sysroot}\nbuiltin-include-dir: {env.builtinIncludeDir}\n" ++
  lines "system-include-dir" env.systemIncludeDirs ++
  s!"frontend-include-dir: {env.frontendIncludeDir}\n" ++
  s!"dialect: {env.dialect}\nstd-flag: {env.stdFlag}\n" ++
  lines "host-only-macro" env.hostOnlyMacros ++
  lines "cpath-dir" env.cpathDirs ++ lines "c-include-path-dir" env.cIncludePathDirs

/-- The severity named by a word of a host diagnostic. -/
def severityOf? : String → Option Severity
  | "error" | "fatal error" => some .error
  | "warning" => some .warning
  | "note" => some .note
  | _ => none

private def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Whether `s` is a line of a source excerpt: a gutter of spaces, an
optional line number and `|`, as GCC prints them (`   62 | # error`). -/
def isExcerpt (s : String) : Bool :=
  s.startsWith " " &&
    (Str.trimLeft s |>.toList.dropWhile Char.isDigit |>.dropWhile (· == ' ') |>.head?) == some '|'

/-- Parse the location prefix of a host diagnostic: `file:line:col` or
`file:line`. The column is 0 when the host gives none. The file name is
kept verbatim, including leading spaces (GCC and Clang print a relative
name such as `' leading.c'` as it was given), but a source-excerpt line is
not a location unless `excerptOk` (for a file name known from the line
markers, such as `'  27 | warn.c'`), and neither is an empty name, unless
`excerptOk` (`#line 5 "\0.c"` names the empty file, as GCC reads it). -/
def parseLocation? (s : String) (excerptOk := false) : Option SrcPos :=
  let ok (f : String) := excerptOk || (!f.isEmpty && !isExcerpt f)
  match (s.splitOn ":").reverse with
  | c :: l :: fileRev =>
    let f := ":".intercalate fileRev.reverse
    if isDigits l && isDigits c && ok f then
      some { file := f, line := l.toNat!, col := c.toNat! }
    else
      let f := ":".intercalate (l :: fileRev).reverse
      if isDigits c && ok f then some { file := f, line := c.toNat!, col := 0 } else none
  | _ => none

/-- Whether `s` can be the program prefix of a driver diagnostic, such as
`cc1`, `gcc`, `clang-15`, `<command-line>` or `<built-in>`. -/
def isProgramPrefix (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c != ' ' && c != ':') ||
    (s.startsWith "<" && s.endsWith ">" && !s.contains ':')

/-- The program names that GCC and Clang put in front of their driver
diagnostics (`cc1: warning: ...`, `gcc: error: ...`, `clang-15: error:
...`, `<command-line>: warning: ...`). `compiler` is the base name of the
host compiler command, which the driver uses for its own messages. -/
def isDriverName (compiler s : String) : Bool :=
  isProgramPrefix s &&
    (s == compiler || ["cc1", "cc", "gcc", "clang", "collect2", "<command-line>",
      "<built-in>"].contains s || (s.splitOn "gcc").length > 1 || (s.splitOn "clang").length > 1)

/-- The base name of a command. -/
def baseName (cmd : String) : String := ((cmd.splitOn "/").getLast?).getD cmd

/-- The bytes of the file name of a line marker of the preprocessed text
(`# 20 "name"`, optionally followed by flags), with its escapes undone:
GCC escapes `"`, `\` and a newline, and Clang also writes other characters
as C escapes (`\t`, octal: `"f\351.c"` for the byte 0xE9). `none` for any
other line. -/
def lineMarkerBytes? (line : String) : Option ByteArray := do
  -- Every other line is rejected before it is decoded: a line can be as long
  -- as the whole preprocessed text (a string literal of many megabytes).
  if !line.startsWith "# " then none
  let cs := line.toList
  let '#' :: ' ' :: cs := cs | none
  let (num, cs) := cs.span Char.isDigit
  if num.isEmpty then none
  let ' ' :: '"' :: cs := cs | none
  let isOct (c : Char) := '0' ≤ c && c ≤ '7'
  let rec go (fuel : Nat) (cs : List Char) (acc : ByteArray) : Option ByteArray :=
    match fuel, cs with
    | 0, _ => none
    | _, [] => none
    | _ + 1, '"' :: _ => some acc
    | fuel + 1, '\\' :: c :: rest =>
      if isOct c then
        let ds := (c :: rest).take 3 |>.takeWhile isOct
        let v := ds.foldl (fun n d => 8 * n + (d.toNat - '0'.toNat)) 0
        go fuel ((c :: rest).drop ds.length) (acc.push v.toUInt8)
      else
        let e := match c with
          | 'a' => '\x07' | 'b' => '\x08' | 'f' => '\x0c' | 'n' => '\n' | 'r' => '\r'
          | 't' => '\t' | 'v' => '\x0b' | c => c
        go fuel rest (acc ++ e.toString.toUTF8)
    | fuel + 1, c :: rest => go fuel rest (acc ++ c.toString.toUTF8)
  go (cs.length + 1) cs ByteArray.empty

/-- The file name of a line marker (`lineMarkerBytes?`), if it is UTF-8. -/
def lineMarkerFile? (line : String) : Option String :=
  (lineMarkerBytes? line).bind String.fromUTF8?

/-- The file names of the line markers of preprocessed text: the presumed
names of every file that the host preprocessor was in. -/
def lineMarkerFiles (text : String) : Array String := Id.run do
  -- The lines are views into `text`: only line markers are copied.
  let mut files := #[]
  let mut seen : Std.HashSet String := {}
  for line in text.split '\n' do
    if line.startsWith "# " then
      if let some f := lineMarkerFile? line.toString then
        if !seen.contains f then
          seen := seen.insert f
          files := files.push f
  return files

/-- The presumed line of a line marker (`# 20 "name"`): the line of the
line that follows it. -/
def lineMarkerLine? (line : String) : Option Nat := do
  if !line.startsWith "# " then none
  let num := ((line.drop 2).takeWhile Char.isDigit).toString
  if num.isEmpty then none
  num.toNat?

/-- Whether `b` can be part of an identifier in the preprocessed text. -/
@[inline] private def isIdByte (b : UInt8) : Bool :=
  (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || (b ≥ 48 && b ≤ 57) || b == 95 || b == 36 ||
  b ≥ 0x80

/-- Scan the bytes from `i` to `stop` of one line of preprocessed text for
the start of a GNU raw string literal (`R"x(`, also with the prefixes `L`,
`u`, `U` and `u8`) that the line does not close, outside other literals:
its closing `)x"`, if there is one. `open?` is the closing of a raw string
that an earlier line opened. GCC keeps the line breaks of a raw string, so
its lines are not line markers. -/
def rawStringOpen (bs : ByteArray) (i stop : Nat) (open? : Option ByteArray) :
    Option ByteArray := Id.run do
  let at_ (j : Nat) : UInt8 := if j < stop then bs[j]! else 0
  -- `close` at `j`?
  let isAt (j : Nat) (close : ByteArray) : Bool := Id.run do
    if j + close.size > stop then return false
    for k in [0:close.size] do
      if bs[j + k]! != close[k]! then return false
    return true
  let mut j := i
  let mut cur := open?
  for _ in [i:stop + 1] do
    if j ≥ stop then break
    if let some close := cur then
      if isAt j close then
        j := j + close.size
        cur := none
      else j := j + 1
      continue
    let b := at_ j
    if b == 34 || b == 39 then
      -- An ordinary literal, to its closing quote.
      let mut k := j + 1
      while k < stop && at_ k != b do
        k := if at_ k == 92 then k + 2 else k + 1
      j := k + 1
    else if isIdByte b then
      let mut k := j
      while k < stop && isIdByte (at_ k) do k := k + 1
      let word := bs.extract j k
      let raw := word.size ≤ 3 && word.size ≥ 1 && word[word.size - 1]! == 82 &&
        (word.size == 1 || word == "LR".toUTF8 || word == "uR".toUTF8 || word == "UR".toUTF8 ||
         word == "u8R".toUTF8)
      if raw && at_ k == 34 then
        -- The delimiter, up to `(`.
        let mut e := k + 1
        while e < stop && e < k + 18 && at_ e != 40 && at_ e != 34 && at_ e != 32 do e := e + 1
        if at_ e == 40 then
          cur := some (ByteArray.mk #[41] ++ bs.extract (k + 1) e ++ ByteArray.mk #[34])
          j := e + 1
        else j := k
      else j := k
    else j := j + 1
  return cur

/-- The diagnostics `Str.nonUtf8Id` for preprocessed text `bs` that is not
UTF-8: one for each line with such a byte, at the first one, located by the
line markers (its column is its byte column in the preprocessed line, as
for the other diagnostics of the external preprocessor), and at most
`Str.nonUtf8Limit`, as with the built-in preprocessor. A line marker whose
file name has such a byte is one of those lines, at the line where it is.
Comments are gone from the preprocessed text, so each such byte is in a
token or a file name (docs/PREPROCESSING.md, *Source bytes*). -/
def nonUtf8Diagnostics (bs : ByteArray) : Array Diagnostic := Id.run do
  let mut diags : Array Diagnostic := #[]
  let mut file := ""
  let mut line := 1
  let mut start := 0
  let mut raw : Option ByteArray := none
  for _ in [0:bs.size + 1] do
    if start ≥ bs.size || diags.size ≥ Str.nonUtf8Limit then break
    let mut stop := start
    while h : stop < bs.size do
      if bs[stop] == 10 then break
      stop := stop + 1
    let bad := Str.firstNonUtf8 bs start stop
    if let some p := bad then
      let pos : SrcPos := { file, line, col := p - start + 1 }
      diags := diags.push (Diagnostic.error Str.nonUtf8Id (Str.nonUtf8Message bs[p]!)
        (some ⟨pos, pos⟩))
    -- A line marker (not inside a raw string literal), whose name is
    -- decoded: an escape can make it not UTF-8 (Clang's `"f\351.c"`).
    let marker := if raw.isSome || stop - start < 3 || bs[start]! != 35 || bs[start + 1]! != 32
      then none else
      let text := String.fromUTF8Lossy (bs.extract start stop)
      match lineMarkerLine? text, lineMarkerBytes? text with
      | some n, some f => some (n, f)
      | _, _ => none
    match marker with
    | some (n, f) =>
      if bad.isNone then
        if let some q := Str.firstNonUtf8 f 0 f.size then
          -- At the name's first character.
          let col := ((List.range (stop - start)).find? (bs[start + ·]! == 34)).getD 0 + 2
          let pos : SrcPos := { file, line, col }
          diags := diags.push (Diagnostic.error Str.nonUtf8Id (Str.nonUtf8Message f[q]!)
            (some ⟨pos, pos⟩))
      file := String.fromUTF8Lossy f; line := n
    | none =>
      raw := rawStringOpen bs start stop raw
      line := line + 1
    start := stop + 1
  if diags.size ≥ Str.nonUtf8Limit then
    diags := diags.modify (diags.size - 1) fun d =>
      { d with notes := d.notes ++ [{ message := Str.nonUtf8LimitNote }] }
  return diags

/-- The known file names of a preprocessing run (`lineMarkerFiles`), indexed
once for all its diagnostics: the names, and their lengths. -/
structure KnownFiles where
  files : Std.HashSet String := {}
  lengths : Std.HashSet Nat := {}

def KnownFiles.ofArray (fs : Array String) : KnownFiles :=
  { files := Std.HashSet.ofArray fs, lengths := Std.HashSet.ofArray (fs.map String.length) }

instance : Coe (Array String) KnownFiles := ⟨KnownFiles.ofArray⟩

/-- Turn one line of host-compiler stderr into a diagnostic. Only header
lines are diagnostics, recognised in this order:
* `file:line:col: severity: message` and `file:line: severity: message`
  where `file` is one of `knownFiles`, the presumed file names that the
  preprocessed text names in its line markers (`lineMarkerFiles`). These
  keep their location. A diagnostic in a source file is always in such a
  file, and the presumed name can be anything (`#line 20 "cc: error:
  generated.c"`), so this comes first: such a name would otherwise be read
  as the driver prefix below;
* `program: severity: message`, where `program` is a driver name
  (`isDriverName`: `cc1`, `gcc`, the host compiler's own name,
  `<command-line>` and the like). These have no location, and are
  recognised before a location in an unknown file, so that a message that
  itself contains `file:line: severity:` (for example the name of a
  directory) cannot change their severity;
* `file:line:col: severity: message` and `file:line: severity: message`
  for any other file, which keep their location (the file name may itself
  contain `: `, may
  start with a space, and may start with a severity word, as after
  `#line 20 "warning: generated.c"`);
* a bare `severity: message`, with no location;
* `program: severity: message` for any other single-word `program`, with no
  location.

The message may be empty (Clang prints `f.c:1:2: error:` for a bare
`#error`). Context lines (`In file included from`, source excerpts, counts)
are not diagnostics. `compiler` is the base name of the host compiler.

The same rules find the host's notices that it crashed (`parseHostLine`):
`internal compiler error` or `confused by earlier errors, bailing out`
takes the place of the severity word. -/
inductive HostLine where
  | diag (d : Diagnostic)
  | crash
  deriving Inhabited

/-- The kind of the `: `-separated part `s` of a host line: a severity
word, or a crash marker (`none`; `HostLine.crash`). -/
def lineKindOf? (s : String) : Option (Option Severity) :=
  match severityOf? s with
  | some sev => some (some sev)
  | none =>
    if s == "internal compiler error" || s == "confused by earlier errors, bailing out" then some none
    else none

/-- One line of host-compiler stderr as a diagnostic or a crash notice, by
the rules of `parseHostDiagnostic`, with a crash marker (`lineKindOf?`)
counting as a severity word, except after an arbitrary program prefix
(the last rule), where only a severity word counts. -/
def parseHostLine (line : String) (compiler := "cc") (knownFiles : KnownFiles := {}) :
    Option HostLine :=
  let line := Str.trimRight line
  if line.isEmpty then none else
  -- A trailing `severity:` has an empty message.
  let parts := ((if line.endsWith ":" then line ++ " " else line).splitOn ": ").toArray
  let n := parts.size
  -- Each candidate is a position `k` where `parts[k]` names a severity or
  -- a crash marker (which may end the line). The
  -- work per line is linear in its length (it can be megabytes long): every
  -- rule below looks at `O(1)` candidates in full, or at candidates that
  -- pass a test on `parts[k-1]` alone.
  let candidates := (Array.range n).filterMap fun k =>
    match lineKindOf? parts[k]! with
    | some (some s) => if k + 1 < n then some (k, some s) else none
    | some none => some (k, none)
    | none => none
  -- `prefixLen[k]` is the length of `prefixOf k`.
  let prefixLen := (Array.range n).foldl (init := #[0]) fun acc i =>
    acc.push (acc.back! + parts[i]!.length + (if i == 0 then 0 else 2))
  let prefixOf (k : Nat) := ": ".intercalate (parts.extract 0 k).toList
  let messageOf (k : Nat) := ": ".intercalate (parts.extract (k + 1) n).toList
  let make (s : Option Severity) (range : Option SrcRange) (msg : String) : HostLine :=
    match s with
    | none => .crash
    | some s =>
      let id := match s with
        | .error => "cpp.error"
        | .warning => "cpp.warning"
        | .note => "cpp.note"
      .diag { id, severity := s, range, message := msg }
  let unlocated (k : Nat) (s : Option Severity) : HostLine :=
    if k == 0 then make s none (messageOf k) else make s none (prefixOf k ++ ": " ++ messageOf k)
  let at1 := candidates.find? (·.1 == 1)
  -- `prefixOf k` contains `: ` for `k ≥ 2`, so it is neither a driver name
  -- nor a program prefix: only `k = 1` can be.
  let driver := at1.bind fun (k, s) =>
    if isDriverName compiler parts[0]! then some (unlocated k s) else none
  let located (k : Nat) (s : Option Severity) (known : Bool) : Option HostLine :=
    -- A known file is a location even if its name looks like an excerpt.
    (parseLocation? (prefixOf k) (excerptOk := known)).bind fun p =>
      if !known || knownFiles.files.contains p.file then some (make s (some ⟨p, p⟩) (messageOf k))
      else none
  -- A necessary condition for `parseLocation? (prefixOf k)` to succeed, from
  -- `parts[k-1]` alone (the line and column are its last `:`-separated
  -- fields, since `prefixOf k` has `: ` before it): the lengths of the file
  -- names it can then give, without `:col` and without `:line:col`.
  let fileLengths (k : Nat) : Option (List Nat) :=
    match (parts[k - 1]!.splitOn ":").reverse with
    | c :: l :: _ =>
      if isDigits c then some [prefixLen[k]! - c.length - 1, prefixLen[k]! - c.length - l.length - 2]
      else none
    | _ => none
  -- In a known file: the file name has the length of a known one. File-name
  -- lengths grow with `k`, so each known length is tried at most twice.
  let locatedKnown := candidates.findSome? fun (k, s) =>
    if k == 0 then none else
    (fileLengths k).bind fun ls =>
      if ls.any knownFiles.lengths.contains then located k s true else none
  -- In any file: the first candidate that gives a location. For `k ≥ 2`,
  -- once `fileLengths` holds, the file name is not empty and starts with
  -- `parts[0]` and `:`, so whether it looks like an excerpt is the same for
  -- every such `k`: after one failure there, none can succeed.
  let locatedOther : Option HostLine := Id.run do
    for (k, s) in candidates do
      if k == 0 || (fileLengths k).isNone then continue
      match located k s false with
      | some d => return some d
      | none => if k ≥ 2 then return none
    return none
  let bare := (candidates.find? (·.1 == 0)).map fun (k, s) => unlocated k s
  -- After an arbitrary program prefix, only a severity word counts.
  let other := at1.bind fun (k, s) =>
    if s.isSome && isProgramPrefix parts[0]! then some (unlocated k s) else none
  locatedKnown <|> driver <|> locatedOther <|> bare <|> other

/-- One line of host-compiler stderr as a diagnostic (`parseHostLine`). -/
def parseHostDiagnostic (line : String) (compiler := "cc") (knownFiles : KnownFiles := {}) :
    Option Diagnostic :=
  match parseHostLine line compiler knownFiles with
  | some (.diag d) => some d
  | _ => none

/-- The lines of the host's standard error, with each diagnostic in a file
whose presumed name has line breaks (`#line 1 "a\n.c"`, which the host
prints as they are) joined again into one line, so that it keeps its
location: a run of lines that are the parts of one of `names` before its
last line break is joined with the line after it when the result is a
diagnostic located in such a file, as `parseHostLine` reads it with
`compiler` and `known` (so a line that merely starts with the last part and
`:` is not joined). The names are indexed by their parts, so a line that
starts none of them costs one lookup; a run is followed only as long as its
lines are parts of some name, with one reading of the joined line where a
name can end. The lines are unchanged when no name has a line break. -/
def joinSplitNames (names : Array String) (lines : List String) (compiler := "cc")
    (known : KnownFiles := {}) : List String := Id.run do
  let split := names.filter (·.contains '\n')
  if split.isEmpty then return lines
  -- A trie of the parts before the last line break: node 0 is the root; a
  -- node is `terminal` when a name's last part follows it.
  let mut children : Std.HashMap (Nat × String) Nat := {}
  let mut terminal : Std.HashSet Nat := {}
  let mut count := 1
  for f in split do
    let parts := (f.splitOn "\n").toArray
    let mut node := 0
    for part in parts.extract 0 (parts.size - 1) do
      match children.get? (node, part) with
      | some c => node := c
      | none =>
        children := children.insert (node, part) count
        node := count
        count := count + 1
    terminal := terminal.insert node
  let located (l : String) : Bool :=
    match parseHostLine l compiler known with
    | some (.diag d) => (d.range.map fun r => r.start.file.contains '\n').getD false
    | _ => false
  let ls := lines.toArray
  let mut out : Array String := Array.mkEmpty ls.size
  let mut i := 0
  -- Each step consumes at least one line.
  for _ in [0:ls.size] do
    if i ≥ ls.size then break
    let mut found : Option Nat := none
    if let some first := children.get? (0, ls[i]!) then
      let mut node := first
      let mut t := 1
      for _ in [0:ls.size] do
        if i + t ≥ ls.size then break
        if terminal.contains node &&
            located ("\n".intercalate (ls.extract i (i + t + 1)).toList) then
          found := some t
          break
        match children.get? (node, ls[i + t]!) with
        | some c => node := c; t := t + 1
        | none => break
    match found with
    | some t =>
      out := out.push ("\n".intercalate (ls.extract i (i + t + 1)).toList)
      i := i + t + 1
    | none =>
      out := out.push ls[i]!
      i := i + 1
  return out.toList

/-- Whether an unlocated host diagnostic (`parseHostLine`) is the driver's
report that a compiler pass died: its message mentions `signal terminated
program`, `got fatal signal` or `frontend command failed` (Clang). -/
def isDriverCrashMessage (d : Diagnostic) : Bool :=
  d.range.isNone && ["signal terminated program", "got fatal signal", "frontend command failed"].any
    fun m => (d.message.splitOn m).length > 1

/-- Whether `line` of the host compiler's standard error says that the host
tool crashed, rather than reporting on the source: a crash notice
(`HostLine.crash`: `internal compiler error` or `confused by earlier errors,
bailing out` where a diagnostic has its severity word, so after a location,
a driver name or nothing), a driver diagnostic about a pass that died
(`isDriverCrashMessage`), or Clang's `PLEASE submit a bug report`. A
diagnostic whose message merely contains the words is none of these, and
neither is a source excerpt; the location of a crash notice follows the
rules of a diagnostic's (`knownFiles`). The work is linear in the line's
length, as for `parseHostDiagnostic`. -/
def isHostCrashLine (line : String) (compiler := "cc") (knownFiles : KnownFiles := {}) : Bool :=
  line.startsWith "PLEASE submit a bug report" ||
    match parseHostLine line compiler knownFiles with
    | some .crash => true
    | some (.diag d) => isDriverCrashMessage d
    | none => false

/-- The first line of the host compiler's standard error that says the host
tool crashed (`isHostCrashLine`), if any. -/
def hostCrashLine? (lines : List String) (compiler := "cc") (knownFiles : KnownFiles := {}) :
    Option String :=
  (lines.find? (isHostCrashLine · compiler knownFiles)).map Str.trim

/-- Remove GCC's warning about each deliberately redefined macro: the pair
`<command-line>: warning: "M" redefined` (GCC 15 quotes `'M'`) and
`<built-in>: note: this is the location of the previous definition`. -/
def filterRedefinitions (names : List String) (lines : List String) : List String :=
  let isWarning (l : String) := names.any fun m =>
    l == s!"<command-line>: warning: \"{m}\" redefined" ||
    l == s!"<command-line>: warning: '{m}' redefined"
  let note := "<built-in>: note: this is the location of the previous definition"
  let rec go : List String → List String
    | a :: b :: rest =>
      if isWarning (Str.trimRight a) && Str.trimRight b == note then go rest
      else a :: go (b :: rest)
    | l => l
  go lines

/-- Remove GCC's warning about each host-only macro that the command line
undefines on purpose (`CppEnv.hostOnlyMacros`): `<command-line>: warning:
undefining "M"` (GCC 15 quotes `'M'`). -/
def filterUndefinitions (names : Array String) (lines : List String) : List String :=
  lines.filter fun l => !(names.any fun m =>
    Str.trimRight l == s!"<command-line>: warning: undefining \"{m}\"" ||
    Str.trimRight l == s!"<command-line>: warning: undefining '{m}'")

/-- The result of running the external preprocessor. -/
structure Result where
  /-- The preprocessed text (empty if preprocessing failed). -/
  text : String
  /-- Diagnostics reported by the host preprocessor. -/
  diagnostics : Array Diagnostic
  /-- Whether the host preprocessor succeeded. -/
  ok : Bool

/-- Why `checked` cannot preprocess for `opts`, if it cannot: `opts` must give
the very target record that the environment was checked against (not just
one with the same name), and the host compiler and the dialect it was
probed for. -/
def CheckedEnv.mismatch? (checked : CheckedEnv) (opts : Options) : Option Diagnostic :=
  if !checked.target.sameFacts opts.target then
    some <| Diagnostic.error "cpp.target" <|
      if checked.target.name != opts.target.name then
        s!"the preprocessing environment was checked for {checked.target.name}, not for \
          {opts.target.name}"
      else
        s!"the preprocessing environment was checked for another {opts.target.name} \
          target record than the one in the options (they differ in some field)"
  else if checked.env.compiler != opts.hostCC then
    some <| Diagnostic.error "cpp.compiler"
      s!"the preprocessing environment was probed for the host compiler \
        '{checked.env.compiler}', not for '{opts.hostCC}'; probe it again for the selected \
        compiler"
  else if checked.env.dialect != opts.dialect then
    some <| Diagnostic.error "cpp.dialect"
      s!"the preprocessing environment was probed for -std={checked.env.dialect}, not for \
        -std={opts.dialect}; probe it again for the selected dialect"
  else none

/-- The error `cpp.frontend-headers` when the directory `dir` of the
frontend's headers holds anything but them, or a header with other bytes
(`Headers.validate`); none for no directory (`""`). -/
def frontendHeadersCheck (dir : String) (minimal : Bool := false) : IO (Option Diagnostic) := do
  if dir.isEmpty then return none
  return (← Headers.validate dir minimal).map (Diagnostic.error "cpp.frontend-headers")

/-- The file name that the quoted operand `raw` of a line marker spells,
without its quotes: GCC writes `\\` and `\"` for a backslash and a quote,
and an octal escape `\ooo` for other bytes (decoded here as GCC's own
`# line` does, C11 6.4.4.4). -/
def decodeMarkerName (raw : String) : String := Id.run do
  let bs := raw.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [0:bs.size] do
    if i ≥ bs.size then break
    let b := bs[i]!
    if b == 92 && i + 1 < bs.size then
      let c := bs[i + 1]!
      if c ≥ 48 && c ≤ 55 then
        let mut v : Nat := 0
        let mut j := i + 1
        for _ in [0:3] do
          if j < bs.size && bs[j]! ≥ 48 && bs[j]! ≤ 55 then
            v := v * 8 + (bs[j]! - 48).toNat; j := j + 1
        out := out.push v.toUInt8; i := j
      else
        out := out.push c; i := i + 2
    else
      out := out.push b; i := i + 1
  return (String.fromUTF8? out).getD raw

/-- The quoted operand of the line marker `l` (`# N "name" flags`), as
written, and the rest of the line after its closing quote. -/
def markerOperand? (l : String) : Option (String × String × String) := do
  _ ← lineMarkerLine? l
  let digits := ((l.drop 2).takeWhile Char.isDigit).toString
  let head := "# " ++ digits ++ " \""
  if !l.startsWith head then none
  let body := (l.drop head.length).toString
  let cs := body.toList
  -- The closing quote: the first `"` that no backslash escapes.
  let rec close : List Char → Nat → Option Nat
    | [], _ => none
    | '\\' :: _ :: r, n => close r (n + 2)
    | '"' :: _, n => some n
    | _ :: r, n => close r (n + 1)
  let n ← close cs 0
  return (head, String.ofList (cs.take n), String.ofList (cs.drop n))

/-- The preprocessed text `text` with the frontend's own headers, found in
`dir`, named as in `Headers.presumedDir` in its line markers (#290), as the
built-in preprocessor names them (`InternalCpp.Config.frontendName`): a
marker `# N "dir/stdarg.h" ...` becomes `# N "<cfrontend-include>/stdarg.h"
...`. A marker names a header there when the directory of the file it
names, decoded (`decodeMarkerName`), has the real path of `dir`
(`IO.FS.realPath`): the compiler may spell the directory otherwise than the
command line did, with escapes, and with `.`, `..` and repeated slashes
taken out or kept. Other lines are kept as they are. -/
def presumeFrontendNames (dir text : String) : IO String := do
  let name := Headers.presumedDir
  if dir.isEmpty || dir == name then return text
  let real ← try IO.FS.realPath dir catch _ => pure dir
  let mut own : Std.HashMap String Bool := {}
  let mut out := ""
  let mut changed := false
  let mut first := true
  for line in text.split '\n' do
    if !first then out := out.push '\n'
    first := false
    let l := line.toString
    if l.startsWith "# " then
      if let some (head, raw, rest) := markerOperand? l then
        -- `/` is never escaped: the operand's directory is all before its last one.
        let parts := raw.splitOn "/"
        if parts.length ≥ 2 then
          let rawDir := "/".intercalate parts.dropLast
          let base := parts.getLast!
          let d := decodeMarkerName (if rawDir.isEmpty then "/" else rawDir)
          let isOwn ← match own.get? d with
            | some b => pure b
            | none => do
              let b ← try pure ((← IO.FS.realPath d) == real) catch _ => pure false
              own := own.insert d b
              pure b
          if isOwn then
            out := out ++ head ++ name ++ "/" ++ base ++ rest
            changed := true
            continue
    out := out ++ l
  return if changed then out else text

/-- Run the external preprocessor on `file`; `-` is the frontend's standard
input. The environment must have been checked for the target of `opts`,
and probed for its host compiler and dialect (`CheckedEnv.mismatch?`). -/
def run (checked : CheckedEnv) (opts : Options) (file : String) : IO Result := do
  if let some d := checked.mismatch? opts then
    return { text := "", ok := false, diagnostics := #[d] }
  let env ← match ← checked.env.forRunWith opts.minimalMath (write := true) with
    | .ok env => pure env
    | .error e => return { text := "", ok := false, diagnostics := #[Diagnostic.error "cpp.frontend-headers" e] }
  -- The directory of the frontend's headers holds them alone, before the
  -- run and after it (#243): a file another process adds there after the
  -- probe is refused, and so is one present at any time during the run
  -- unless it is gone again by its end.
  let headersOk := frontendHeadersCheck env.frontendIncludeDir opts.minimalMath
  if let some d ← headersOk then return { text := "", ok := false, diagnostics := #[d] }
  match ← runLimited env.compiler (cppArgs env opts file) opts.maxPreprocessedBytes
      opts.maxDiagnosticBytes (inheritStdin := file == "-") with
  | .error e =>
    return { text := "", diagnostics := #[Diagnostic.error "cpp.failed" e], ok := false }
  | .ok out =>
    if let some d ← headersOk then return { text := "", ok := false, diagnostics := #[d] }
    let name := if file == "-" then "<stdin>" else file
    if out.errExceeded then
      return { text := "", ok := false, diagnostics := #[Diagnostic.error "cpp.diagnostic-limit"
        s!"the diagnostics of the external preprocessor on {name} exceed \
          {opts.maxDiagnosticBytes} bytes; it was stopped, and its diagnostics are not shown"] }
    if out.exceeded then
      return { text := "", ok := false, diagnostics := #[Diagnostic.error "cpp.output-limit"
        s!"the preprocessed text of {name} exceeds \
          {opts.maxPreprocessedBytes} bytes (--max-preprocessed-size); nested calls of \
          <tgmath.h> macros, for example, double the text at each level"] }
    let lines := filterUndefinitions env.hostOnlyMacros
      (filterRedefinitions (redefinedMacros env opts) (out.stderr.splitOn "\n"))
    let rest := Str.trim ("\n".intercalate lines)
    -- The line markers locate diagnostics; without any, they are not read.
    let files := if rest.isEmpty then #[] else lineMarkerFiles out.stdout
    let known := KnownFiles.ofArray files
    let lines := joinSplitNames files lines (baseName env.compiler) known
    let mut diags : Array Diagnostic :=
      lines.toArray.filterMap (parseHostDiagnostic · (baseName env.compiler) known)
    -- Unrecognised output is kept whole, so nothing is lost.
    if diags.isEmpty && !rest.isEmpty then
      diags := #[Diagnostic.warning "cpp.output" rest]
    -- Output that is not UTF-8 is refused, at each line with such a byte,
    -- and so is a line marker whose name an escape makes not UTF-8 (as a
    -- Clang host writes it), even in output that is UTF-8.
    let escapedBad := out.stdoutBytes.isNone &&
      (out.stdout.split '\n').any fun l =>
        l.startsWith "# " && l.contains '\\' &&
          ((lineMarkerBytes? l.toString).map fun f => (Str.firstNonUtf8 f 0 f.size).isSome).getD false
    let nonUtf8 := match out.stdoutBytes with
      | some bs => nonUtf8Diagnostics bs
      | none => if escapedBad then nonUtf8Diagnostics out.stdout.toUTF8 else #[]
    let ok := out.exitCode == 0
    -- A crash of the host tool is reported even after a located error
    -- (lean-c-frontend#237): GCC's `cc1` can fail internally after a source
    -- diagnostic, and the result must not read as an ordinary rejection.
    -- GCC exits with status 4 after an internal compiler error.
    -- A status above 128 is how the death of a process by a signal is
    -- reported (`128 + signal`): the driver itself may have died, so that no
    -- process was left to print a crash notice.
    let crash := if ok then none else
      match hostCrashLine? lines (baseName env.compiler) known with
      | some l => some s!": {l}"
      | none =>
        if out.exitCode > 128 && out.exitCode ≤ 128 + 64 then
          some s!" (signal {out.exitCode - 128}: the host was killed)"
        else if env.family == .gcc && out.exitCode == 4 then
          some " (GCC's status after an internal compiler error)" else none
    if let some what := crash then
      diags := diags.push (Diagnostic.error "cpp.failed"
        s!"the external preprocessor failed, exiting with status {out.exitCode}{what}")
    else if !ok && !(diags.any (·.severity == .error)) then
      diags := diags.push (Diagnostic.error "cpp.failed"
        s!"the external preprocessor exited with status {out.exitCode}")
    -- After the host's own diagnostics, in the order of the text (as the
    -- built-in preprocessor reports them while reading it).
    diags := diags ++ nonUtf8
    if out.stdoutBytes.isSome && nonUtf8.isEmpty then
      diags := diags.push (Diagnostic.error Str.nonUtf8Id
        "the output of the external preprocessor is not UTF-8")
    let ok := ok && out.stdoutBytes.isNone && !escapedBad
    let text ← if ok then presumeFrontendNames env.frontendIncludeDir out.stdout else pure ""
    return { text,
             diagnostics := diags, ok }

end LeanCFrontend.ExternalCpp
