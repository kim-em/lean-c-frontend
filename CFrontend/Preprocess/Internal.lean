/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Preprocess.Internal.Engine
import CFrontend.Preprocess.External
import CFrontend.Options
import Std.Time

/-!
# The built-in preprocessor

`--cpp=internal`: translation phases 1 to 4 (C11 5.1.1.2) in Lean. It
starts from exactly what the external preprocessor is given (see
`docs/PREPROCESSING.md`):

* the `#include` search list is read from the external command line
  (`ExternalCpp.cppArgs`): its `-I` directories, then its `-isystem`
  directories, with GCC's rules: directories that do not exist are dropped,
  a directory given twice is searched once, at its first position, and a
  directory given with both `-I` and `-isystem` is a system directory;
* the standard macros (`standardMacros`) and the predefined macros
  (`predefinedMacros`), then the user's `-D` and `-U` in command-line order,
  then the `-include` files in order;
* the dynamic macros `__FILE__`, `__LINE__`, `__COUNTER__`, `__DATE__`,
  `__TIME__` (from `SOURCE_DATE_EPOCH` when it is set, as GCC does),
  `__TIMESTAMP__`, `__INCLUDE_LEVEL__`, `__BASE_FILE__`, `__FILE_NAME__`,
  and the operators `_Pragma`, `__has_include`, `__has_include_next`,
  `__has_embed`, `__has_attribute`, `__has_c_attribute`,
  `__has_cpp_attribute`, `__has_builtin`, `__has_feature` and
  `__has_extension`.

The result is preprocessed text with line markers, in the form the lexer
reads, and optionally the output tokens with their exact locations and
macro-expansion chains (`preprocessTokens`).
-/

namespace CFrontend.InternalCpp

open Std

/-- An output token, for the token-level interface. -/
structure OutToken where
  kind : TK
  text : String
  /-- Where it is spelled: presumed file, line and byte column. -/
  spelling : SrcPos
  /-- Where it is written: presumed file and line (of the outermost macro
  invocation for a token produced by macro replacement). -/
  file : String
  line : Nat
  sysHeader : Bool
  /-- The macros that produced it, innermost first, each with the location
  of the name that invoked it; `true` when the token came through an
  argument rather than from the replacement list. -/
  chain : Array (String × SrcPos × Bool)
  deriving Inhabited, Repr

/-- What the frontend needs to know about the output tokens to give
exact columns and expansion notes after the text is lexed again
(`Frontend.lexPreprocessed`): for the `k`-th token of the text (pragma lines
apart), its column and its expansion record. -/
structure Provenance where
  /-- The exact column: that of the token's spelling for a token from the
  source, that of the outermost macro name for a token produced by macro
  replacement. -/
  cols : Array Nat
  /-- The expansion record (0: none). -/
  exps : Array Nat
  records : Array ExpRec
  names : Array String
  deriving Inhabited

/-- The notes "in expansion of macro M" for the `k`-th output token. -/
def Provenance.notes (p : Provenance) (k : Nat) : List DiagNote :=
  match p.exps[k]? with
  | some e => if e == 0 then [] else notesOf p.records p.names e
  | none => []

/-- The macro expansions (`Diagnostic.expansion`) of the `k`-th output token. -/
def Provenance.expansions (p : Provenance) (k : Nat) : List MacroExpansion :=
  match p.exps[k]? with
  | some e => if e == 0 then [] else expansionsOf p.records p.names e
  | none => []

structure Result where
  /-- The preprocessed text (empty when preprocessing failed). -/
  text : String
  diagnostics : Array Diagnostic
  ok : Bool
  /-- The output tokens, when requested. -/
  tokens : Array OutToken := #[]
  /-- The provenance of the output tokens, when requested. -/
  provenance : Option Provenance := none

/-- The `#include` search list from the external command line: its `-I`
directories, then its `-isystem` directories. -/
def searchListOfArgs (args : Array String) : Array SearchDir × Array SearchDir := Id.run do
  let mut user : Array SearchDir := #[]
  let mut sys : Array SearchDir := #[]
  let mut i := 0
  while i + 1 < args.size do
    let a := args[i]!
    if a == "-I" then
      user := user.push { path := args[i+1]!, sys := false }
      i := i + 2
    else if a == "-isystem" then
      sys := sys.push { path := args[i+1]!, sys := true }
      i := i + 2
    else i := i + 1
  return (user, sys)

/-- The name GCC gives a search directory, which is the start of the
presumed file names of the headers found in it (established with GCC as a
black box): trailing slashes are dropped; in an absolute system directory
(`-isystem`), so are empty and `.` components, and `d/..` where `d` is a
directory and not a symbolic link (so that the name still denotes the same
directory). Other directories are named as written. -/
def gccDirName (d : SearchDir) : IO String := do
  let p := trimSlashes d.path
  if !(d.sys && p.startsWith "/") then return p
  let mut out : Array String := #[]
  for c in p.splitOn "/" do
    if c == "" || c == "." then continue
    if c == ".." && out.size > 0 && out.back! != ".." then
      let prefixPath := "/" ++ "/".intercalate out.toList
      let plain ← try
          let m ← System.FilePath.symlinkMetadata prefixPath
          pure (m.type == .dir)
        catch _ => pure false
      if plain then
        out := out.pop
        continue
    out := out.push c
  return "/" ++ "/".intercalate out.toList
where
  trimSlashes (p : String) : String :=
    let q := String.ofList (p.toList.reverse.dropWhile (· == '/')).reverse
    if q.isEmpty && !p.isEmpty then "/" else q

/-- Apply GCC's rules to the search list (GCC manual, *Directory Options*):
directories that do not exist are dropped, a directory is searched once
(at its first position), and a directory that is also a system directory is
a system directory. Identity is the canonical path. Directories are named
as GCC names them (`gccDirName`). -/
def dedupeSearchList (user sys : Array SearchDir) : IO (Array SearchDir) := do
  let canon (d : SearchDir) : IO (Option String) := do
    try
      if ← System.FilePath.isDir d.path then return some (← IO.FS.realPath d.path).toString
      return none
    catch _ => return none
  let mut sysKeys : HashSet String := {}
  let mut sysOut : Array SearchDir := #[]
  let user ← user.mapM fun d => return { d with path := ← gccDirName d }
  let sys ← sys.mapM fun d => return { d with path := ← gccDirName d }
  for d in sys do
    if let some k ← canon d then
      if !sysKeys.contains k then
        sysKeys := sysKeys.insert k
        sysOut := sysOut.push d
  let mut userKeys : HashSet String := {}
  let mut userOut : Array SearchDir := #[]
  for d in user do
    if let some k ← canon d then
      if !userKeys.contains k && !sysKeys.contains k then
        userKeys := userKeys.insert k
        userOut := userOut.push d
  return userOut ++ sysOut

/-- `__DATE__` and `__TIME__` (C11 6.10.8.1): from `SOURCE_DATE_EPOCH`
(UTC) when it is set, as GCC does, otherwise the local time. -/
def dateAndTime : IO (String × String) := do
  let fmt (y : Int) (mo d h mi s : Nat) : String × String :=
    let dd := if d < 10 then s!" {d}" else toString d
    (s!"\"{monthNames[mo - 1]!} {dd} {y}\"", s!"\"{pad2 h}:{pad2 mi}:{pad2 s}\"")
  if let some e := (← IO.getEnv "SOURCE_DATE_EPOCH").bind String.toNat? then
    let (y, mo, d) := civilOfDays (e / 86400 : Nat)
    let r := e % 86400
    return fmt y mo d (r / 3600) (r % 3600 / 60) (r % 60)
  let p ← Std.Time.PlainDateTime.now
  return fmt p.year.toInt p.month.val.toNat p.day.val.toNat p.hour.val.toNat p.minute.val.toNat
    p.second.val.toNat

/-- The operators and dynamic macros. -/
def builtinMacros (cfg : Config) : List (String × Builtin) :=
  [("__FILE__", .file), ("__LINE__", .line), ("__COUNTER__", .counter), ("__DATE__", .date),
   ("__TIME__", .time), ("__TIMESTAMP__", .timestamp), ("__INCLUDE_LEVEL__", .includeLevel),
   ("__BASE_FILE__", .baseFile), ("__FILE_NAME__", .fileName), ("_Pragma", .pragma),
   ("__has_include", .hasInclude), ("__has_include_next", .hasIncludeNext),
   ("__has_attribute", .hasAttribute), ("__has_c_attribute", .hasCAttribute),
   ("__has_cpp_attribute", .hasCppAttribute), ("__has_builtin", .hasBuiltin),
   ("__has_feature", .hasFeature), ("__has_extension", .hasExtension)] ++
  (if cfg.hasC23Directives then [("__has_embed", Builtin.hasEmbed)] else [])

/-- Define a macro from the text `NAME BODY` or `NAME(PARAMS) BODY`, at a
pseudo-file such as `<built-in>` or `<command-line>`. -/
def defineText (text : String) (fid : Nat) : PPM Unit := do
  let (ts, _, _) := lexText text { trigraphs := false, c23 := (← get).cfg.c23, sfile := fid }
  let ts := ts.map fun t => { t with sline := 1, pline := 1 }
  let d : Tok := { kind := .ident, text := "define", sfile := fid, sline := 1, pfile := fid, pline := 1 }
  defineDirective ts d

/-- The text of a `-D` option: `NAME` is `NAME 1`, and `NAME=BODY` is
`NAME BODY` (as for GCC). -/
def defineOptionText (arg : String) : String :=
  match arg.splitOn "=" with
  | [n] => n ++ " 1"
  | n :: rest => n ++ " " ++ "=".intercalate rest
  | [] => arg

/-- Read the main file (`-` is the standard input). -/
def readMain (file : String) : IO (Option ByteArray) := do
  try
    if file == "-" then
      let stdin ← IO.getStdin
      let mut buf : ByteArray := .empty
      repeat
        let chunk ← stdin.read 65536
        if chunk.isEmpty then break
        buf := buf ++ chunk
      return some buf
    if ← System.FilePath.isDir file then return none
    return some (← IO.FS.readBinFile file)
  catch _ => return none

/-- Find a `-include` file: in the working directory first, then along the
`#include "..."` search list (GCC manual, *Preprocessor Options*). -/
def findPreinclude (name : String) : PPM (Option (String × Option Nat × Bool)) := do
  if ← fileExists name then return some (name, none, false)
  let dirs := (← get).cfg.dirs
  for i in [0:dirs.size] do
    let p := joinPath dirs[i]!.path name
    if ← fileExists p then return some (p, some i, dirs[i]!.sys)
  return none

/-- The main loop: every token of the translation unit, macro-replaced, is
written out. -/
def mainLoop : PPM Unit := do
  repeat
    let some t ← nextExpanded | break
    emit t
  flushDeferred
  -- The end of the main file.
  while !(← get).files.isEmpty do popFile

/-- Run the preprocessor on `file` with the given predefined macros, user
macros and `-include` files. -/
def runWith (cfg : Config) (predefined : List MacroDef) (userMacros : Array MacroOption)
    (preIncludes : Array String) (file : String) : IO (Result × St) := do
  let st0 : St := { cfg, baseFile := if file == "-" then "<stdin>" else file }
  let go : PPM Unit := do
    let builtinFid ← internName "<built-in>"
    let cmdFid ← internName "<command-line>"
    -- `__has_builtin`, `__has_feature` and `__has_extension` are defined
    -- after the user's `-D` and `-U` (below), as the external preprocessor's
    -- features header does (`Headers.features`, the first `-include`).
    let late (b : Builtin) := b == .hasBuiltin || b == .hasFeature || b == .hasExtension
    let install (n : String) (b : Builtin) : PPM Unit :=
      modify fun st => { st with macros := st.macros.insert n { name := n, builtin := b, file := builtinFid } }
    for (n, b) in builtinMacros cfg do
      if !late b then install n b
    for m in predefined do
      let head := match m.params with
        | none => m.name
        | some ps => m.name ++ "(" ++ ", ".intercalate ps ++ ")"
      defineText (head ++ " " ++ m.body) builtinFid
    if cfg.hasC23Directives then
      for (n, v) in [("__STDC_EMBED_NOT_FOUND__", "0"), ("__STDC_EMBED_FOUND__", "1"),
                     ("__STDC_EMBED_EMPTY__", "2")] do
        defineText (n ++ " " ++ v) builtinFid
    for m in userMacros do
      match m with
      | .define a => defineText (defineOptionText a) cmdFid
      | .undef n =>
        let t : Tok := { kind := .ident, text := n, sfile := cmdFid, sline := 1 }
        undefDirective #[t] { t with text := "undef" }
    for (n, b) in builtinMacros cfg do
      if late b then install n b
    let name := if file == "-" then "<stdin>" else file
    let some bytes ← readMain file |
      fatal "cpp.file-not-found" s!"{name}: No such file or directory" none
    let key ← realKey file
    let fid ← internName name
    let path := if file == "-" then "" else file
    let mainState : FileState :=
      { src := Src.ofBytes bytes cfg.trigraphs, lp := { pos := 0, line := 1 }, fid, path, key,
        kind := .main }
    modify fun st => { st with files := #[mainState], w := st.w.marker st.names fid 1 false }
    -- Each `-include` file is read to its end, as if included by the main
    -- file before its first line, one after the other (so each is at
    -- include level 1, and `#pragma once` or a guard in one is seen by the
    -- next).
    for f in preIncludes do
      let tok : Tok := { kind := .ident, text := "include", sfile := cmdFid, sline := 1 }
      let some (path, idx, sys) ← findPreinclude f |
        fatal "cpp.include-not-found" s!"{f}: No such file or directory" (some tok)
      let key ← realKey path
      let st ← get
      if st.once.contains key then continue
      if let some g := st.guards.get? key then
        if st.macros.contains g then continue
      let some bytes ← readFileCached path |
        fatal "cpp.include-not-found" s!"{f}: cannot read the file" (some tok)
      pushFile path key bytes sys idx .preinclude
      modify fun st => { st with floor := 2 }
      repeat
        let some t ← nextExpanded | break
        emit t
      flushDeferred
      modify fun st => { st with floor := 1 }
      if (← get).files.size == 2 then popFile
    mainLoop
  let (_, st) ← (try go catch e =>
      if e.toString == abortMessage then pure () else throw e).run st0
  let text := st.w.finish
  -- The final line break counts too.
  let st := if !st.stopped && text.utf8ByteSize > cfg.limits.maxOutputBytes then
      { st with stopped := true, errors := st.errors + 1,
                diags := st.diags.push (Diagnostic.error "cpp.output-limit"
                  s!"the preprocessed text exceeds {cfg.limits.maxOutputBytes} bytes") }
    else st
  let ok := st.errors == 0 && !st.stopped
  let tokens := if cfg.collect then st.outToks.map (outToken st) else #[]
  let provenance := if cfg.track && ok then
      some { cols := st.trackCols, exps := st.trackExps, records := st.exps, names := st.names }
    else none
  return ({ text := if ok then text else "", diagnostics := st.diags, ok, tokens, provenance }, st)
where
  outToken (st : St) (t : Tok) : OutToken := Id.run do
    let name (i : Nat) := st.names[i]?.getD ""
    let chain := (expansionChain st.exps t.exp).map fun r =>
      (r.name, ({ file := name r.file, line := r.line, col := r.col } : SrcPos), r.arg)
    let sp : SrcPos := { file := name t.sfile, line := t.sline, col := t.col }
    return { kind := t.kind, text := t.text, spelling := sp, file := name t.pfile,
             line := t.pline, sysHeader := t.sys, chain }

/-- The configuration for the options and the probed host environment. -/
def configFor (env : ExternalCpp.CppEnv) (opts : Options) (file : String)
    (queries : QueryMode := .frontend) (collect := false) (limits : Limits := {}) : IO Config := do
  let (user, sys) := searchListOfArgs (ExternalCpp.cppArgs env opts file)
  let dirs ← dedupeSearchList user sys
  let (date, time) ← dateAndTime
  -- The output limit is the one of the options (`--max-preprocessed-size`),
  -- as for the external preprocessor.
  let limits := { limits with maxOutputBytes := opts.maxPreprocessedBytes }
  return { dialect := opts.dialect, target := opts.target, dirs, queries, date, time, collect,
           limits }

/-- The predefined macros, as for the external preprocessor. -/
def predefinedFor (opts : Options) : List MacroDef :=
  standardMacros opts.dialect ++ predefinedMacros opts.target opts.dialect (p := opts.profile)

/-- Preprocess `file` with the built-in preprocessor. With `track`, the
result has the provenance of the output tokens. -/
def run (env : ExternalCpp.CppEnv) (opts : Options) (file : String) (limits : Limits := {})
    (track := false) : IO Result := do
  let cfg ← configFor env opts file (limits := limits)
  return (← runWith { cfg with track } (predefinedFor opts) opts.macros opts.preIncludes file).1

/-- Preprocess `file` and also return the output tokens, with their exact
locations and expansion chains. -/
def preprocessTokens (env : ExternalCpp.CppEnv) (opts : Options) (file : String)
    (queries : QueryMode := .frontend) (limits : Limits := {}) : IO Result := do
  let cfg ← configFor env opts file queries (collect := true) (limits := limits)
  return (← runWith cfg (predefinedFor opts) opts.macros opts.preIncludes file).1

end CFrontend.InternalCpp
