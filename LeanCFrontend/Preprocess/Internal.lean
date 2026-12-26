/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.Engine
import LeanCFrontend.Env
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Options
import Std.Time
import LeanCFrontend.Util.Sha256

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

namespace LeanCFrontend.InternalCpp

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

/-- What the reconstruction test needs to preprocess a node's source text
as at the node (`Config.history`): the configuration, each change of the
macro table with the number of output entries before it, and the contents
of the files read, by name (the main file's included). -/
structure History where
  cfg : Config
  macroLog : Array (Nat × String × Option Macro) := #[]
  sources : HashMap String ByteArray := {}
  deriving Inhabited

/-- The runs of `Provenance.ends` from their three numbers each
(`Ends.runs`), for `size` output entries: each lasts until the next,
or the last entry; one of line 0 is none. -/
def endRuns (flat : Array Nat) (size : Nat) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let m := flat.size / 3
  let mut out := Array.mkEmpty m
  for i in [0:m] do
    let first := flat[3 * i]!
    let stop := if i + 1 < m then flat[3 * (i + 1)]! else size
    if flat[3 * i + 1]! != 0 && first < stop then
      out := out.push (first, stop - 1, flat[3 * i + 1]!, flat[3 * i + 2]!)
  return out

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
  /-- The spelling range: the file and origin (`packSpell`), and the bytes
  (`Tok.ofile`, `Tok.origin`, `Tok.obeg`, `Tok.oend`). -/
  spellFiles : Array Nat := #[]
  spellBegs : Array Nat := #[]
  spellEnds : Array Nat := #[]
  /-- The place in the preprocessed text (`packOut`). -/
  outs : Array Nat := #[]
  /-- The expansion site (`Tok.site`): the file the token was read from
  (for a token produced by macro replacement, the file of the outermost
  invocation's name), as its index in `sources`, and whether it was a
  system header by its include context when the token's line was read
  (found through a system directory, a quoted include of a sibling of one,
  or after `#pragma GCC system_header` or a line marker with flag 3):
  `2 * (1 + index) + sys` (`Provenance.site?`). -/
  sites : Array Nat := #[]
  /-- The pp-numbers and other characters produced by macro replacement
  from tokens spelled in the arguments of the invocations of their chain
  (`ID(08)`, `ID(@)`; or pasted to such a token), in the presumed file of
  the outermost invocation, at another place than its name, in order: the
  index of the output token and the presumed line and column of its
  spelling. GCC 14 reports a diagnostic about such a constant or
  character there, where it is written, rather than at the macro name
  (`Frontend.lexPreprocessed`, #642). -/
  written : Array (Nat × Nat × Nat) := #[]
  /-- The output tokens produced by a macro invocation whose outermost
  invocation ends at a closing `)` spelled in the file where it is, in
  runs of consecutive output tokens with the same place, in order: the
  indices of the first and last output token of the run, and the presumed
  line and column of that `)` (in the presumed file of the outermost
  macro name): the
  latest one, of an invocation in its chain, read when the token was
  written (`Ends.stop`). GCC 14 reports a diagnostic about an escape in
  a literal from such an invocation there, and about one in a string
  literal followed by such a token, rather than at the macro name
  (`Frontend.lexPreprocessed`, `Syntax.Token.litAt`, #634). A token from
  an object-like macro whose replacement invokes no function-like macro
  from the file has none (it is reported at the macro name, as GCC 14
  does). -/
  ends : Array (Nat × Nat × Nat × Nat) := #[]
  /-- The sources of bytes read: the main file's buffer first (index 0),
  then each file read through the host, once per path; each with its name
  and its bytes (none for the standard input). -/
  sources : Array (String × Option ByteArray) := #[]
  /-- Entries with a record that is not in their expansion chain
(`Tok.brec`), in order: a computed token (`__LINE__`, also one in a
replacement list or an argument), with the record of its computation; a
pragma made by `_Pragma` outside every macro invocation, with the record
of that invocation; and a `#pragma` line read between the arguments of an
invocation, with the record of the outermost invocation. -/
  direct : Array (Nat × Nat) := #[]
  /-- Where each directive starts (`packDir`), in the order read. -/
  dirs : Array Nat := #[]
  /-- Each change of the file being read, in order: the number of entries
  before it, the physical file (`Tok.ofile`) and its reading (a number of
  its own for each time a file is read; 0 for the main file). -/
  incls : Array (Nat × Nat × Nat) := #[]
  /-- The entries `k0` to `k1` (exclusive) that each `#embed` directive
  made, with the directive's physical range (file, start, stop). -/
  embeds : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  records : Array ExpRec
  /-- The names of the presumed and physical files, by id. -/
  names : Array String
  /-- With `Config.history`. -/
  history : Option History := none
  deriving Inhabited

/-- A spelling range: bytes `start` to `stop` (exclusive) of the file read
from `file`, as read (before trigraphs and line splices are removed), and how
the token was made (`SpellKind`). -/
structure SpellRange where
  file : String
  start : Nat
  stop : Nat
  origin : SpellKind
  deriving Inhabited, Repr, BEq

/-- The spelling range of the `k`-th output token, if it has one (a token
lexed from a predefined or command-line macro's text that no invocation
gives a range has none). -/
def Provenance.spelling? (p : Provenance) (k : Nat) : Option SpellRange := do
  let (file, origin) := unpackSpell (← p.spellFiles[k]?)
  if file == 0 then none
  return { file := p.names[file - 1]?.getD "", start := ← p.spellBegs[k]?, stop := ← p.spellEnds[k]?,
           origin }

/-- The expansion site of the `k`-th output token (`Provenance.sites`):
the index of the source of bytes it was read from (`Provenance.sources`),
and whether that file was a system header by its include context. -/
def Provenance.site? (p : Provenance) (k : Nat) : Option (Nat × Bool) := do
  let s ← p.sites[k]?
  if s < 2 then none
  return (s / 2 - 1, s % 2 == 1)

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
a system directory. Identity is the canonical path (`realpath`).
Directories are named as GCC names them (`gccDirName`).

`frontendAt` is the position, in `sys`, of the entry of the directory of
the frontend's own headers (#288). That entry keeps its place and
spelling, and every other entry that is the same directory (a symbolic link
to it, a spelling with `..` or `.`, its own name again, the real path of a
name that has a symbolic link in it) is dropped, before it or after it, so
that the bundled headers are found exactly where they are without such an
entry, before the directories after it: the built-in preprocessor serves
them under that spelling alone (`Env.lookup`), and refuses to read the
directory from the disk under any other (`Env.onDiskIO`). Only what
`realpath` resolves is seen: the same directory under a bind mount is
another directory, kept (docs/PREPROCESSING.md, *The frontend's headers*). -/
def dedupeSearchList (user sys : Array SearchDir) (frontendAt : Option Nat := none) :
    IO (Array SearchDir) := do
  let canon (d : SearchDir) : IO (Option String) := do
    try
      if ← System.FilePath.isDir d.path then return some (← IO.FS.realPath d.path).toString
      return none
    catch _ => return none
  let mut sysKeys : HashSet String := {}
  let mut sysOut : Array SearchDir := #[]
  let user ← user.mapM fun d => return { d with path := ← gccDirName d }
  let sys ← sys.mapM fun d => return { d with path := ← gccDirName d }
  let ownKey ← match frontendAt.bind (sys[·]?) with
    | some d => canon d
    | none => pure none
  for h : i in [0:sys.size] do
    let d := sys[i]
    if let some k ← canon d then
      if ownKey == some k && frontendAt != some i then continue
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
def defineText (text : String) (fid : Nat) : PPM ω Unit := do
  let (ts, ds, _) := lexText text { trigraphs := false, c23 := (← get).cfg.c23, unicodePrefixes := (← get).cfg.dialect.hasUnicodeLiterals, gnu := (← get).cfg.dialect.gnu, sfile := fid }
  let ts := ts.map fun t => { t with sline := 1, pline := 1 }
  let d : Tok := { kind := .ident, text := "define", sfile := fid, sline := 1, pfile := fid, pline := 1 }
  -- An identifier the preprocessor cannot name (`refusedIdent`) is an
  -- error, before it names a macro.
  for e in ds do
    if refusedIdent e.id then err e.id e.msg (some d)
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
def findPreinclude (name : String) : PPM ω (Option (String × Option Nat × Bool)) := do
  if ← fileExists name then return some (name, none, false)
  let dirs := (← get).cfg.dirs
  for i in [0:dirs.size] do
    let p := joinPath dirs[i]!.path name
    if ← fileExists p then return some (p, some i, dirs[i]!.sys)
  return none

/-- The main loop: every token of the translation unit, macro-replaced, is
written out. -/
def mainLoop : PPM ω Unit := do
  repeat
    let some t ← nextExpanded | break
    emit t
  flushDeferred
  -- The end of the main file.
  while !(← get).files.isEmpty do popFile

/-- Run the preprocessor on the main file `file`, whose contents are `main`
(`none` when it could not be read), with the given predefined macros, user
macros and `-include` files, reading other files through `host`. -/
def runCore {ω : Type} (host : Host ω) (cfg : Config) (predefined : List MacroDef)
    (userMacros : Array MacroOption) (preIncludes : Array String) (file : String)
    (main : Option ByteArray) : EST IO.Error ω (Result × St ω) := do
  let st0 : St ω := { cold := { cfg, host, baseFile := if file == "-" then "<stdin>" else file } }
  let go : PPM ω Unit := do
    let builtinFid ← internName "<built-in>"
    let cmdFid ← internName "<command-line>"
    -- `__has_builtin`, `__has_feature` and `__has_extension` are defined
    -- after the user's `-D` and `-U` (below), as the external preprocessor's
    -- features header does (`Headers.features`, the first `-include`).
    let late (b : Builtin) := b == .hasBuiltin || b == .hasFeature || b == .hasExtension
    let install (n : String) (b : Builtin) : PPM ω Unit := do
      modify fun st => { st with cold.macros := st.macros.insert n { name := n, builtin := b, file := builtinFid } }
      logMacro n (some { name := n, builtin := b, file := builtinFid })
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
    -- The frontend's private flags (`Headers.privateFlags`), which the
    -- external preprocessor's features header removes: a user's `-D` of
    -- one is removed too, so no source sees them.
    for n in Headers.privateFlags do
      if (← get).macros.contains n then
        let t : Tok := { kind := .ident, text := n, sfile := cmdFid, sline := 1 }
        undefDirective #[t] { t with text := "undef" }
    for (n, b) in builtinMacros cfg do
      if late b then install n b
    -- Clang's `__building_module(X)`, which Clang's own headers test in
    -- `#if` (#213): 0, the frontend building no modules. The same
    -- function-like macro as the external preprocessor's features header
    -- defines, also after `-D` and `-U`, so that both preprocessors treat
    -- every use alike (a bare name, a wrong number of arguments).
    let bm : Tok := { kind := .ident, text := "__building_module", sfile := builtinFid, sline := 1 }
    undefDirective #[bm] { bm with text := "undef" }
    defineText "__building_module(X) 0" builtinFid
    let name := if file == "-" then "<stdin>" else file
    let some bytes := main |
      fatal "cpp.file-not-found" s!"{name}: No such file or directory" none
    let key ← realKey file
    let fid ← internName name
    let path := if file == "-" then "" else file
    let mainState : FileState :=
      { src := Src.ofBytes bytes cfg.trigraphs, lp := { pos := 0, line := 1 }, fid, ofid := fid, path, key,
        kind := .main }
    -- The main file's buffer is the first source of bytes (none for the
    -- standard input), apart from any file of the same name.
    modify fun st => { st with files := #[mainState], w := st.w.marker st.names fid 1 false,
                               tr.trackSources := if cfg.track then #[(name, if file == "-" then none else some bytes)]
                                 else #[] }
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
      pushFile path key bytes sys idx .preinclude (some { fid := cmdFid, sys := false, line := 0, cmdLine := true })
      modify fun st => { st with cold.floor := 2 }
      repeat
        let some t ← nextExpanded | break
        emit t
      flushDeferred
      modify fun st => { st with cold.floor := 1 }
      if (← get).files.size == 2 then popFile
    mainLoop
  let (_, st) ← (try go catch e =>
      if e.toString == abortMessage then pure () else throw e).run st0
  let text := st.w.finish
  -- The final line break counts too.
  let st := if !st.stopped && text.utf8ByteSize > cfg.limits.maxOutputBytes then
      { st with stopped := true, cold.errors := st.errors + 1,
                cold.diags := st.diags.push (Diagnostic.error "cpp.output-limit"
                  s!"the preprocessed text exceeds {cfg.limits.maxOutputBytes} bytes") }
    else st
  let ok := st.errors == 0 && !st.stopped
  let tokens := if cfg.collect then st.outToks.map (outToken st) else #[]
  let history := if cfg.history then
      let sources := st.contents.fold (init := {}) fun m p b? =>
        match b? with
        | some b => m.insert p b
        | none => m
      let sources := match main with
        | some b => sources.insert (if file == "-" then "<stdin>" else file) b
        | none => sources
      some { cfg, macroLog := st.macroLog, sources }
    else none
  let provenance := if cfg.track && ok then
      some { cols := st.trackCols, exps := st.trackExps, spellFiles := st.trackSpellFiles,
             spellBegs := st.trackSpellBegs, spellEnds := st.trackSpellEnds,
             outs := st.trackOuts, sites := st.trackSites, written := st.trackWritten, ends := endRuns st.trackEnds st.trackOuts.size, sources := st.trackSources,
             direct := st.trackDirect, dirs := st.trackDirs, incls := st.trackIncls, embeds := st.trackEmbeds,
             records := st.exps, names := st.names, history }
    else none
  return ({ text := if ok then text else "", diagnostics := st.diags, ok, tokens, provenance }, st)
where
  outToken (st : St ω) (t : Tok) : OutToken := Id.run do
    let name (i : Nat) := st.names[i]?.getD ""
    let chain := (expansionChain st.exps t.exp).map fun r =>
      (r.name, ({ file := name r.file, line := r.line, col := r.col } : SrcPos), r.arg)
    let sp : SrcPos := { file := name t.sfile, line := t.sline, col := t.col }
    return { kind := t.kind, text := t.text, spelling := sp, file := name t.pfile,
             line := t.pline, sysHeader := t.sys, chain }

/-- Preprocess the source text of a syntax tree node, `bytes`, as at the
node: with the configuration `cfg` and the macro table `macros` (replayed
from `History.macroLog`), reading no file. The text is named `name`, and
with `sys` it is a system header's (its line marker has flag 3, as the
node's file had when its tokens were read, #654). `none` when
preprocessing fails. For the reconstruction test (PLAN.md, *Source
fidelity*). -/
def preprocessFragment (cfg : Config) (macros : HashMap String Macro) (name : String)
    (bytes : ByteArray) (sys : Bool := false) : Option String :=
  let cfg := { cfg with track := false, history := false, collect := false }
  let go {ω : Type} : EST IO.Error ω (Option String) := do
    let st0 : St ω := { cold := { cfg, host := default, macros, baseFile := name } }
    let body : PPM ω Unit := do
      let fid ← internName name
      let f : FileState := { src := Src.ofBytes bytes cfg.trigraphs, lp := { pos := 0, line := 1 },
                             fid, ofid := fid, path := "", key := name, kind := .main, sys }
      modify fun st => { st with files := #[f], w := st.w.marker st.names fid 1 sys }
      mainLoop
    let (_, st) ← (try body catch e =>
        if e.toString == abortMessage then pure () else throw e).run st0
    return if st.errors == 0 && !st.stopped then some st.w.finish else none
  match runEST fun _ => go with
  | .ok r => r
  | .error _ => none

/-- `__TIMESTAMP__`: the time the file was last modified, in local time,
as GCC writes it (`"Sun Sep 16 01:03:52 1973"`). -/
def timestampOf (path : String) : IO String := do
  try
    let md ← System.FilePath.metadata path
    let secs := md.modified.sec
    let rules ← Std.Time.Database.defaultGetLocalZoneRules
    let ltt := rules.findLocalTimeTypeForTimestamp
      (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨secs⟩)
    let local_ := secs + ltt.getTimeZone.offset.second.val
    let days := if local_ ≥ 0 then local_ / 86400 else -((-local_ + 86399) / 86400)
    let r := (local_ - days * 86400).toNat
    let (y, mo, d) := civilOfDays days
    let wd := #["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"][(days % 7).toNat]!
    let dd := if d < 10 then s!" {d}" else toString d
    return s!"\"{wd} {monthNames[mo - 1]!} {dd} {pad2 (r / 3600)}:{pad2 (r % 3600 / 60)}:{pad2 (r % 60)} {y}\""
  catch _ => return "\"??? ??? ?? ??:??:?? ????\""

/-- What `ioHost` read from the disk, for `elaborateIO`. -/
structure Recorded where
  files : FileMap := {}
  realPaths : HashMap String String := {}
  timestamps : HashMap String String := {}

/-- The recorded files, with their canonical names and timestamps. -/
def Recorded.toFiles (r : Recorded) : FileMap :=
  r.files.fold (init := {}) fun m p e =>
    let real := (r.realPaths.get? p).filter (· != p)
    m.insert p { e with realPath := real, timestamp := r.timestamps.get? p }

/-- The host that serves the files of `lookup` from memory and reads every
other file from the disk (relative names from the working directory), as
GCC does. With `record`, each file on the disk that the preprocessor reads,
finds (`__has_include`), or asks the canonical name or the timestamp of
(the main file, whose text is given, included) is added to it: its
contents, or `readable := false` when it exists but cannot be read, with
its canonical name and its `__TIMESTAMP__` when they are asked for.
`queries` answers the `__has_*` queries. A path for which `onDisk` is
false is answered by `lookup` alone, never from the disk: the directory of
the frontend's own headers, which holds only them (`Env.onDiskIO`, #243). -/
def ioHost (lookup : String → Option FileEntry) (record : Option (IO.Ref Recorded))
    (queries : QueryMode := .frontend) (onDisk : String → IO Bool := fun _ => pure true) : Host IO.RealWorld :=
  let isFile (p : String) : IO Bool := do
    try
      if ← System.FilePath.isDir p then pure false else System.FilePath.pathExists p
    catch _ => pure false
  let readDisk (p : String) : IO (Option ByteArray) := do
    let r ← try
        if ← System.FilePath.isDir p then pure none
        else some <$> IO.FS.readBinFile p
      catch _ => pure none
    if let some ref := record then
      match r with
      | some b => ref.modify fun rc => { rc with files := rc.files.insert p { contents := b } }
      | none =>
        -- A file that exists but cannot be read is found by `fileExists`.
        if ← isFile p then
          ref.modify fun rc => { rc with files := rc.files.insert p { readable := false } }
    return r
  -- With `record`, a file whose metadata is asked for is recorded too.
  let noteFile (p : String) : IO Unit := do
    if let some ref := record then
      if !(← ref.get).files.contains p then
        let _ ← readDisk p
  let readFile (p : String) : IO (Option ByteArray) := do
    match lookup p with
    | some e => return if e.readable then some e.contents else none
    | none => if ← onDisk p then readDisk p else return none
  let fileExists (p : String) : IO Bool := do
    if (lookup p).isSome then return true
    if !(← onDisk p) then return false
    let ex ← isFile p
    -- A file that `__has_include` finds must be in the recorded files too.
    if ex then noteFile p
    return ex
  let realPath (p : String) : IO String := do
    if let some e := lookup p then return e.realPath.getD p
    if !(← onDisk p) then return p
    let k ← try pure (← IO.FS.realPath p).toString catch _ => pure p
    if let some ref := record then
      ref.modify fun rc => { rc with realPaths := rc.realPaths.insert p k }
      noteFile p
    return k
  let timestamp (p : String) : IO String := do
    if let some e := lookup p then return e.timestamp.getD unknownTimestamp
    if !(← onDisk p) then return unknownTimestamp
    let t ← timestampOf p
    if let some ref := record then
      ref.modify fun rc => { rc with timestamps := rc.timestamps.insert p t }
      noteFile p
    return t
  let query? : Option (String → IO (Option Int)) := match queries with
    | .frontend => none
    | .custom f => some f
  { readFile, fileExists, realPath, timestamp, query? }

/-- Run the preprocessor on `file` (`-` is the standard input), reading the
disk, with the given predefined macros, user macros and `-include` files. -/
def runWith (cfg : Config) (predefined : List MacroDef) (userMacros : Array MacroOption)
    (preIncludes : Array String) (file : String) : IO (Result × St IO.RealWorld) := do
  let main ← readMain file
  runCore (ioHost (fun _ => none) none) cfg predefined userMacros preIncludes file main

/-- The environment (`Env`) of the built-in preprocessor for the options
`opts` and the probed host environment `env`: the search list is read from
the external command line (`ExternalCpp.cppArgs`, with GCC's rules applied:
`dedupeSearchList`), and `__DATE__` and `__TIME__` are those of now (or of
`SOURCE_DATE_EPOCH`). The frontend's own headers are served from memory
under the directory they were written to; with `opts.minimalMath`, the
minimal ones under theirs (`CppEnv.forRunWith`), which is written here, an
error if it cannot be. -/
def envOf (env : ExternalCpp.CppEnv) (opts : Options) : IO Env := do
  -- With `minimalMath`, the directory of the minimal headers, written so
  -- that the search list has it as it has the probed one (the headers are
  -- served from memory, `Env.lookup`).
  let env ← match ← env.forRunWith opts.minimalMath (write := true) with
    | .ok env => pure env
    | .error e => throw (IO.userError e)
  let (user, sys) := searchListOfArgs (ExternalCpp.cppArgs env opts "-")
  -- The command line has the `C_INCLUDE_PATH` directories, then the
  -- directory of the frontend's headers, as its first `-isystem` operands.
  let frontendAt := if env.frontendIncludeDir.isEmpty then none else some env.cIncludePathDirs.size
  let dirs ← dedupeSearchList user sys frontendAt
  let (date, time) ← dateAndTime
  let frontendIncludeDir ← if env.frontendIncludeDir.isEmpty then pure ""
    else gccDirName { path := ExternalCpp.literalDir env.frontendIncludeDir, sys := true }
  return { target := opts.target, dialect := opts.dialect, profile := opts.profile,
           macros := opts.macros, preIncludes := opts.preIncludes, searchDirs := dirs,
           frontendIncludeDir, date, time, permissive := opts.permissive,
           noWarnings := opts.noWarnings, maxPreprocessedBytes := opts.maxPreprocessedBytes,
           elementwiseBuiltins := opts.elementwiseBuiltins, minimalMath := opts.minimalMath,
           fcommon := opts.fcommon, emptyParamsAsVoid := opts.emptyParamsAsVoid,
           warnings := opts.warnings }

/-- The predefined macros, as for the external preprocessor. -/
def predefinedFor (opts : Options) : List MacroDef :=
  standardMacros opts.dialect ++
    predefinedMacros opts.target opts.dialect (p := opts.profile) (minimalMath := opts.minimalMath)

/-- Preprocess the source text `source`, the main file `file`, in the
environment `env`, reading nothing but `env.lookup`. This is pure. With
`track`, the result has the provenance of the output tokens; with
`collect`, the output tokens. -/
def runPure (env : Env) (file : String) (source : ByteArray) (track := false) (collect := false)
    (limits : Limits := {}) (history := false) : Result :=
  let cfg := env.config track collect limits history
  match runEST fun _ => (·.1) <$> runCore env.host cfg env.predefined env.macros env.preIncludes
      file (some source) with
  | .ok r => r
  | .error e => { text := "", ok := false,
                  diagnostics := #[Diagnostic.error "internal.cpp" s!"internal error: {e}"] }

/-- Preprocess `file` in the environment `env`, reading the files of
`env.lookup` from memory and every other file from the disk. The main file
is `main` (as read by `readMain`). With `record`, the files read from the
disk are added to it. -/
def runEnvIO (env : Env) (file : String) (main : Option ByteArray) (track := false)
    (collect := false) (limits : Limits := {}) (queries : QueryMode := .frontend)
    (record : Option (IO.Ref Recorded) := none) (history := false) : IO Result := do
  let cfg := env.config track collect limits history
  return (← runCore (ioHost env.lookup record queries env.onDiskIO) cfg env.predefined env.macros env.preIncludes
    file main).1

/-- Preprocess `file` with the built-in preprocessor. With `track`, the
result has the provenance of the output tokens, and with `history` too,
its `History`. -/
def run (env : ExternalCpp.CppEnv) (opts : Options) (file : String) (limits : Limits := {})
    (track := false) (history := false) : IO Result := do
  runEnvIO (← envOf env opts) file (← readMain file) (track := track) (limits := limits)
    (history := history)

/-- Preprocess `file` and also return the output tokens, with their exact
locations and expansion chains. -/
def preprocessTokens (env : ExternalCpp.CppEnv) (opts : Options) (file : String)
    (queries : QueryMode := .frontend) (limits : Limits := {}) : IO Result := do
  runEnvIO (← envOf env opts) file (← readMain file) (collect := true) (limits := limits)
    (queries := queries)

end LeanCFrontend.InternalCpp

/-! ## The predefined-macro set (#279) -/

namespace LeanCFrontend.InternalCpp

/-- The macro names that the C standard reserves for the implementation to
predefine (C11 6.10.8, C23 6.10.10): those a C compiler may keep defined
under `-undef`. `Env.predefines` writes an `#undef` line for each that the
set lacks. -/
def standardMacroNames : List String :=
  ["__STDC__", "__STDC_HOSTED__", "__STDC_VERSION__", "__STDC_ISO_10646__",
   "__STDC_MB_MIGHT_NEQ_WC__", "__STDC_UTF_16__", "__STDC_UTF_32__", "__STDC_ANALYZABLE__",
   "__STDC_IEC_559__", "__STDC_IEC_559_COMPLEX__", "__STDC_LIB_EXT1__", "__STDC_NO_ATOMICS__",
   "__STDC_NO_COMPLEX__", "__STDC_NO_THREADS__", "__STDC_NO_VLA__",
   "__STDC_EMBED_NOT_FOUND__", "__STDC_EMBED_FOUND__", "__STDC_EMBED_EMPTY__",
   "__STDC_IEC_60559_BFP__", "__STDC_IEC_60559_DFP__", "__STDC_IEC_60559_COMPLEX__",
   "__STDC_IEC_60559_TYPES__"]

/-- A spelling of the identifier whose lookup key is `key` (`Tok.name`):
ASCII letters, digits, `_` and `$` as themselves, every other character as
a universal character name (`\uXXXX`, or `\UXXXXXXXX` above U+FFFF), which
the preprocessor decodes to the same key. None for a name that is not
UTF-8 (`Enc.nonUtf8`), which has no spelling in a directive. -/
def identSpelling? (key : String) : Option String :=
  if key.startsWith "\x00" then none
  else some (String.join (key.toList.map fun c =>
    if (c.isAlphanum && c.toNat < 128) || c == '_' || c == '$' then c.toString
    else
      let hex (w n : Nat) : String :=
        let ds := Nat.toDigits 16 n
        String.ofList (List.replicate (w - ds.length) '0' ++ ds)
      if c.toNat < 0x10000 then "\\u" ++ hex 4 c.toNat else "\\U" ++ hex 8 c.toNat))

/-- The `#define` line of the macro `m` of the preprocessor's table: its
name, its parameter list for a function-like macro (`, ` between the
parameters, `...` for `__VA_ARGS__`, `name...` for a GNU named variable
argument), and its replacement list as spelled, one space where white
space separated two tokens; names as `identSpelling?` writes them. For a
predefined macro this is `MacroDef.toDirective`. None when a name has no
spelling. Whether the line reads back as the same definition is checked by
`Env.predefines`. -/
def Macro.directive? (m : Macro) : Option String := do
  let mut head ← identSpelling? m.name
  if m.fnLike then
    let n := m.params.size
    let mut ps : Array String := #[]
    for h : i in [0:n] do
      let p := m.params[i]
      let last := m.variadic && i + 1 == n
      if last && p == "__VA_ARGS__" then ps := ps.push "..."
      else
        let sp ← identSpelling? p
        ps := ps.push (if last then sp ++ "..." else sp)
    head := head ++ "(" ++ ", ".intercalate ps.toList ++ ")"
  let mut body := ""
  for h : i in [0:m.body.size] do
    let t := m.body[i]
    body := body ++ (if i > 0 && t.ws then " " else "") ++ t.text
  return "#define " ++ head ++ (if body.isEmpty then "" else " " ++ body)

/-- The errors among `ds`, rendered, one per line. -/
private def errorText (ds : Array Diagnostic) : String :=
  "\n".intercalate ((ds.filter (·.severity == .error)).toList.map (·.render))

/-- The ordinary macros of the built-in preprocessor's table after it has
read `text` as the main file, in the configuration of `env`, from the
predefined macros `predefined` and the user's `userMacros` (no `-include`
files), sorted by their keys; or the errors it reported. The dynamic macros
and operators (`builtinMacros`) are not among them. -/
def macroTable (env : Env) (predefined : List MacroDef) (userMacros : Array MacroOption)
    (text : String) : Except String (Array Macro) :=
  let cfg := env.config false false
  match runEST fun _ => (fun (r, st) => (r, st.macros)) <$>
      runCore env.host cfg predefined userMacros #[] "<predefines>" (some text.toUTF8) with
  | .ok (r, ms) =>
    if !r.ok then .error (errorText r.diagnostics)
    else
      let ms := ms.fold (init := #[]) fun acc _ m => if m.builtin == .none then acc.push m else acc
      .ok (ms.qsort (·.name < ·.name))
  | .error e => .error s!"internal error: {e}"

/-- The ordinary macros defined when the built-in preprocessor reaches the
first line of a main file in the environment `env`, before any `-include`
file (`env.preIncludes` is not read): the standard and predefined macros
(`Env.predefined`), the C23 `#embed` result macros where the dialect has
`#embed`, the user's `-D` and `-U` in order, and `__building_module(X)`.
Found by running the preprocessor (`runCore`, the code every elaboration
runs) on an empty main file and reading its macro table, so the set is the
one it uses, by construction. An error the preprocessor reports there (a
malformed `-D`) is an error here too, as it is of every elaboration in
`env`. Sorted by key. -/
def initialMacros (env : Env) : Except String (Array Macro) :=
  macroTable env env.predefined env.macros ""

end LeanCFrontend.InternalCpp

namespace LeanCFrontend.Env

open InternalCpp in
/-- The predefined-macro set of the environment (#279), as directives,
each ended by a line break: first one `#define` line per macro of
`InternalCpp.initialMacros` (what the built-in preprocessor has defined at
the first line of the main file, before any `-include` file), sorted by
name; then one `#undef` line, sorted, for each name of
`standardMacroNames` or of a `-U` option that the set lacks, which a C
compiler may define even under `-undef`. The text is checked to read back
as the same set: the preprocessor, given no predefined macros and no
options, reads it as a main file, and must end with the same macros, by
`sameDefinition` (the same parameters and replacement list, spellings and
white space included). A definition that does not (in a dialect with
trigraphs, a spelling with one, which the `-D` text kept; a replacement
list ending in `\`, which would splice the next line; a name that is not
UTF-8) is an error naming it, so no set is given that a compiler would read
otherwise. -/
def predefines (env : Env) : Except String String := do
  let ms ← initialMacros env
  let mut defs : Array String := #[]
  for m in ms do
    match m.directive? with
    | some l => defs := defs.push l
    | none => throw s!"the macro '{String.ofList (m.name.toList.filter (· != '\x00'))}' has a name that no directive can spell"
  let names := ms.map (·.name)
  let undefNames := standardMacroNames ++ env.macros.toList.filterMap fun
    | .undef n => some n
    | .define _ => none
  let undefs := ((undefNames.filter (!names.contains ·)).eraseDups.toArray.qsort (· < ·)).filterMap fun n =>
    (identSpelling? n).map ("#undef " ++ ·)
  let text := String.join ((defs ++ undefs).toList.map (· ++ "\n"))
  -- The text reads back as the same set.
  let back ← match macroTable env [] #[] text with
    | .ok b => pure b
    | .error e => throw s!"the predefined macros cannot be written as directives that read back the same: reading them back fails:\n{e}"
  let bad := (ms.filter fun m => !(back.any fun b => b.name == m.name && sameDefinition (ω := Unit) b m)).map (·.name) ++
    (back.filter fun b => !names.contains b.name).map (·.name)
  unless bad.isEmpty do
    throw s!"the predefined macros cannot be written as directives that read back the same: {", ".intercalate bad.toList} (a trigraph, a final backslash or another spelling that the translation phases change)"
  return text

/-- The SHA-256 of `predefines`, in lower-case hexadecimal. -/
def predefinesDigest (env : Env) : Except String String :=
  (fun s => Sha256.hexDigest s.toUTF8) <$> env.predefines

/-- The feature-query table of the environment (#330), with
`__has_extension(c_atomic)` 0 when `noAtomics`: what the built-in
preprocessor answers from itself, for this frontend, one line per name
that is not 0, each ended by a line break: `__has_builtin(B) 1` for each
builtin it accepts (`Headers.acceptedBuiltinsFor` the target, the
profile's `libc-builtin` and `alloca` and the option
`elementwiseBuiltins`), sorted;
`__has_attribute(A) 1` for each GNU attribute it honours and
`__has_c_attribute(A) 202311` for each standard attribute; then
`__has_extension(c_atomic)` with its answer, also when 0. `__has_feature`
is 0 for every name. Like the predefined-macro set, it follows from the
manifest and the frontend's version; it is not a macro, so a record keeps
its digest apart (`Pinned.Record.queries`). -/
def featureQueriesWith (env : Env) (noAtomics : Bool) : String :=
  let bs := (InternalCpp.supportedBuiltins env.target (env.profile.rejects .libcBuiltin)
    env.elementwiseBuiltins (env.profile.rejects .alloca)).toArray.qsort (· < ·)
  let lines := bs.toList.map (s!"__has_builtin({·}) 1") ++
    InternalCpp.supportedGnuAttributes.map (s!"__has_attribute({·}) 1") ++
    InternalCpp.standardAttributes.map (s!"__has_c_attribute({·}) 202311") ++
    [s!"__has_extension(c_atomic) {InternalCpp.hasExtension "c_atomic" noAtomics}"]
  String.join (lines.map (· ++ "\n"))

/-- The feature-query table of the environment (`featureQueriesWith`,
answering from its profile). -/
def featureQueries (env : Env) : String :=
  env.featureQueriesWith (env.profile.rejects .atomics)

/-- The SHA-256 of `featureQueries`, in lower-case hexadecimal. -/
def featureQueriesDigest (env : Env) : String :=
  Sha256.hexDigest env.featureQueries.toUTF8

/-- The digest of the table that a frontend before #330 answered in this
environment, which records written before then were made with: the same,
but `__has_extension(c_atomic)` 1 whatever the profile. -/
def legacyFeatureQueriesDigest (env : Env) : String :=
  Sha256.hexDigest (env.featureQueriesWith false).toUTF8

end LeanCFrontend.Env
