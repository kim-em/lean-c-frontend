/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Options
import LeanCFrontend.Preprocess.Predefined
import LeanCFrontend.Preprocess.Headers
import LeanCFrontend.Preprocess.Internal.Engine
import LeanCFrontend.Util.Json
import LeanCFrontend.Ast.Json

/-!
# The elaboration environment

An `Env` is everything outside the source text that determines the result
of elaboration (`LeanCFrontend.elaborate`): the target, the dialect, the
elaboration profile, the user's `-D`/`-U` and `-include` options, the
`#include` search list, the header files themselves, `__DATE__` and
`__TIME__`, and the few options that change diagnostics. The predefined
macros follow from the target, the dialect and the profile
(`Env.predefined`).

An `Env` can be built without a host compiler (`Env.x86_64LinuxGlibc`,
`Env.aarch64LinuxGlibc`), or from the probe of one (`Env.probe` in
`LeanCFrontend/Frontend.lean`), and written to and read from JSON
(`Env.toJson`, `Env.ofJson`), so that a result can be reproduced.

The header files are a map from path to contents (`Env.files`). The pure
entry point reads only that map, together with the frontend's own headers
(`Headers.headers`), which are always served from memory under
`frontendIncludeDir`. The IO entry point (`elaborateIO`) reads every other
file from the disk on demand and returns the files it read, so that the
pure entry point reproduces its result.
-/

namespace LeanCFrontend

open InternalCpp (SearchDir Host)

/-- A file the preprocessor can find. -/
structure FileEntry where
  /-- The contents (empty, and unused, when the file is not `readable`). -/
  contents : ByteArray := .empty
  /-- Whether the file can be read. A file that exists but cannot be read
  (no read permission) is found by `__has_include`, and `#include` cannot
  read it; `elaborateIO` records such files with `readable := false`. -/
  readable : Bool := true
  /-- The canonical name of the file (`realpath`), when it differs from
  the path it is found under: files with one canonical name are one file
  for `#pragma once` and include guards. -/
  realPath : Option String := none
  /-- The value of `__TIMESTAMP__` in this file (a string literal, quotes
  included); `"??? ??? ?? ??:??:?? ????"` when absent, as GCC writes an
  unknown time. -/
  timestamp : Option String := none
  deriving Inhabited, BEq

/-- Files by path. A path is looked up exactly as the preprocessor forms it
(the search directory, `/`, and the name in the `#include`; or the name
itself for an absolute name, a `-include` file and a file found relative to
the including file's directory). -/
abbrev FileMap := Std.HashMap String FileEntry

/-- The directory under which the frontend's own headers are found in an
environment built without probing a host compiler. No file on the disk has
this name. -/
def defaultFrontendIncludeDir : String := Headers.presumedDir

/-- Everything that determines the result of elaborating a source text,
apart from the text itself. -/
structure Env where
  target : Target := Target.x86_64_linux
  dialect : Dialect := Dialect.default
  profile : Profile := {}
  /-- The user's `-D` and `-U`, applied in order after the predefined
  macros. -/
  macros : Array MacroOption := #[]
  /-- `-include` files, in order. -/
  preIncludes : Array String := #[]
  /-- The `#include` search list, in order: `#include "..."` searches the
  including file's directory first, and `#include <...>` the list alone.
  Files found in a directory marked `sys` are system headers (no warnings,
  and GCC's leniency). The list is used as given. -/
  searchDirs : Array SearchDir := #[]
  /-- The directory of the frontend's own headers (`Headers.headers`, which
  replace or wrap some host headers). It should be on `searchDirs`, as a
  system directory before the host's. The headers are served from memory,
  whatever the disk holds. -/
  frontendIncludeDir : String := defaultFrontendIncludeDir
  /-- The other files the preprocessor can read. -/
  files : FileMap := {}
  /-- `__DATE__` and `__TIME__`, quotes included. -/
  date : String := "\"Jan  1 1970\""
  time : String := "\"00:00:00\""
  /-- `-fpermissive`. -/
  permissive : Bool := false
  /-- `-w`. -/
  noWarnings : Bool := false
  /-- The largest preprocessed text accepted (`cpp.output-limit`). -/
  maxPreprocessedBytes : Nat := defaultMaxPreprocessedBytes
  /-- Builtins of the embedder, with their signatures (`Ast.BuiltinDecl`):
  a call that names one, `name(args)`, is an `Ast.ExprNode.builtin
  .embedder` node whatever else the name denotes, and the program records
  them (`Program.builtins`). A frontend builtin of the same name is
  replaced. -/
  builtins : Array Ast.BuiltinDecl := #[]
  /-- Clang's elementwise minimum and maximum builtins are accepted
  (`Options.elementwiseBuiltins`): the elaborator elaborates them, and
  `__has_builtin` is 1 for them in both preprocessors (0 when this is
  false). -/
  elementwiseBuiltins : Bool := false
  /-- The minimal `<math.h>` (`Options.minimalMath`, `Headers.mathMinimal`):
  the frontend's headers are `Headers.headersFor true`, whose `<math.h>`
  defines only `isnan` and `signbit`, on functions that test the bits, with
  no pragma and no builtin, and leaves glibc's definitions of the other
  macros; `__LEAN_C_FRONTEND_MINIMAL_MATH__` is predefined (1). -/
  minimalMath : Bool := false
  /-- `-fcommon` (`Options.fcommon`): external tentative definitions are
  common symbols unless their last tentative definition has `nocommon`. -/
  fcommon : Bool := false
  /-- `--empty-params-as-void` (`Options.emptyParamsAsVoid`): a call with
  arguments of a function whose definition has an empty identifier list is
  refused; the definition's type is unchanged. -/
  emptyParamsAsVoid : Bool := false
  /-- The warning options (`Options.warnings`), in order. -/
  warnings : Array WarningOption := #[]
  deriving Inhabited

namespace Env

/-- An environment for the target `t` with the system header directories
`systemIncludeDirs` (searched in order, after the frontend's own headers),
and the user directories `includeDirs` (`-I`, searched first). For glibc on
x86-64 the system directories are typically the compiler's own
(`/usr/lib/gcc/x86_64-linux-gnu/13/include`), then `/usr/local/include`,
`/usr/include/x86_64-linux-gnu` and `/usr/include`; `cc -E -v -x c
/dev/null` lists them. The files still have to be supplied (`files`,
`addFile`), or read from the disk by `elaborateIO`. -/
def forTarget (t : Target) (systemIncludeDirs : Array String) (includeDirs : Array String := #[])
    : Env :=
  { target := t,
    searchDirs := includeDirs.map ({ path := ·, sys := false }) ++
      #[{ path := defaultFrontendIncludeDir, sys := true }] ++
      systemIncludeDirs.map ({ path := ·, sys := true }) }

/-- `forTarget` for `x86_64-linux` (System V AMD64, glibc). -/
def x86_64LinuxGlibc (systemIncludeDirs : Array String) (includeDirs : Array String := #[]) : Env :=
  forTarget Target.x86_64_linux systemIncludeDirs includeDirs

/-- `forTarget` for `aarch64-linux` (AAPCS64, glibc). -/
def aarch64LinuxGlibc (systemIncludeDirs : Array String) (includeDirs : Array String := #[]) : Env :=
  forTarget Target.aarch64_linux systemIncludeDirs includeDirs

/-- The environment of the options `opts` without a host compiler
(`forTarget` with no system directories): the options' target, dialect,
profile, macros, `-include` files, `-I` directories, `-fpermissive`, `-w`,
output limit, embedder builtins, elementwise builtins, minimal `<math.h>`, `-fcommon`,
`--empty-params-as-void` and the warning options. `cpp`, `hostCC`,
`maxDiagnosticBytes`, `recordFolds` and `checkLocals` are not part of an environment. -/
def ofOptions (opts : Options) : Env :=
  { forTarget opts.target #[] opts.includeDirs with
    dialect := opts.dialect, profile := opts.profile, macros := opts.macros,
    preIncludes := opts.preIncludes, permissive := opts.permissive, noWarnings := opts.noWarnings,
    maxPreprocessedBytes := opts.maxPreprocessedBytes, builtins := opts.builtins,
    elementwiseBuiltins := opts.elementwiseBuiltins, minimalMath := opts.minimalMath,
    fcommon := opts.fcommon, emptyParamsAsVoid := opts.emptyParamsAsVoid, warnings := opts.warnings }

/-- Add (or replace) the file `path`. -/
def addFile (env : Env) (path : String) (contents : ByteArray) : Env :=
  { env with files := env.files.insert path { contents } }

/-- Add (or replace) the file `path`, with text contents. -/
def addTextFile (env : Env) (path text : String) : Env := env.addFile path text.toUTF8

/-- The options that elaboration with this environment uses. Only the
fields that the preprocessors and the elaborator read are set; `cpp`,
`hostCC` and `includeDirs` are not used with an environment. -/
def toOptions (env : Env) : Options :=
  { target := env.target, dialect := env.dialect, profile := env.profile, macros := env.macros,
    preIncludes := env.preIncludes, permissive := env.permissive, noWarnings := env.noWarnings,
    maxPreprocessedBytes := env.maxPreprocessedBytes, builtins := env.builtins,
    elementwiseBuiltins := env.elementwiseBuiltins, minimalMath := env.minimalMath,
    fcommon := env.fcommon, emptyParamsAsVoid := env.emptyParamsAsVoid, warnings := env.warnings }

/-- The predefined macros, standard ones first (as both preprocessors
define them). -/
def predefined (env : Env) : List MacroDef :=
  standardMacros env.dialect ++
    predefinedMacros env.target env.dialect (p := env.profile) (minimalMath := env.minimalMath)

/-- What the path `path` names in the directory of the frontend's own
headers (#243): none when it is not in that directory, and otherwise the
name of the bundled header it names, after `.` and empty components are
dropped and `..` taken back (`dir/./stddef.h` is `stddef.h`), or none for
a path that names no bundled header (`dir/site-length.h`, `dir/host/x.h`)
or leaves the directory. The directory is exclusive: only the bundled
headers are found in it, by their names, whatever else the disk holds
there, so a file placed in the cache that `Headers.materialise` writes is
never found through the search list. -/
def frontendPath? (env : Env) (path : String) : Option (Option String) :=
  let d := env.frontendIncludeDir
  if d.isEmpty then none
  else
    let pre := if d.endsWith "/" then d else d ++ "/"
    if !path.startsWith pre then none
    else
      let rest := ((path.drop pre.length).toString.splitOn "/")
      let rec norm (acc : List String) : List String → Option (List String)
        | [] => some acc.reverse
        | "" :: r | "." :: r => norm acc r
        | ".." :: r => match acc with
          | _ :: acc => norm acc r
          | [] => none
        | c :: r => norm (c :: acc) r
      some ((norm [] rest).bind fun parts =>
        let n := "/".intercalate parts
        if Headers.headers.any (·.1 == n) then some n else none)

/-- Whether a file at `path` may be read from the disk by an IO host
(`InternalCpp.ioHost`): every path but those in the frontend's directory
(`frontendPath?`), which only the bundled headers answer. -/
def onDisk (env : Env) (path : String) : Bool := (env.frontendPath? path).isNone

/-- `onDisk`, and also by the resolved location (#243): false for a path
that reaches the directory of the frontend's headers through another
spelling, a relative search directory or a symbolic link, by the real path
of the path, or of its nearest ancestor that exists, which is in the real
directory. Virtual lookups stay lexical (`frontendPath?`); this guards only
the fallback to the disk (`InternalCpp.ioHost`). -/
def onDiskIO (env : Env) (path : String) : IO Bool := do
  if !env.onDisk path then return false
  let d := env.frontendIncludeDir
  if d.isEmpty then return true
  let real (p : System.FilePath) : IO (Option String) :=
    try some <$> (·.toString) <$> IO.FS.realPath p catch _ => pure none
  -- A directory that does not exist holds nothing to keep out.
  let some rd ← real d | return true
  let inside (r : String) : Bool := r == rd || r.startsWith (if rd.endsWith "/" then rd else rd ++ "/")
  let mut q : System.FilePath := path
  for _ in [0:4096] do
    if let some r ← real (if q.toString.isEmpty then "." else q) then return !inside r
    match q.parent with
    | some p => if p == q then return true else q := p
    | none => q := "."
  return true

/-- The file at `path`: one of `files`, or one of the frontend's own
headers, by its name in `frontendIncludeDir` (`frontendPath?`; under
another spelling than its own, with its own as its canonical name). -/
def lookup (env : Env) (path : String) : Option FileEntry :=
  match env.files.get? path with
  | some e => some e
  | none =>
    match env.frontendPath? path with
    | some (some n) =>
      (Headers.headersFor env.minimalMath).findSome? fun (h, text) =>
        if h == n then
          let canon := InternalCpp.joinPath env.frontendIncludeDir n
          some { contents := text.toUTF8, realPath := if canon == path then none else some canon }
        else none
    | _ => none

/-- The built-in preprocessor's configuration. -/
def config (env : Env) (track collect : Bool) (limits : InternalCpp.Limits := {})
    (history := false) : InternalCpp.Config :=
  { dialect := env.dialect, target := env.target, dirs := env.searchDirs, date := env.date,
    time := env.time, collect, track, history := track && history, noLibcBuiltins := env.profile.rejects .libcBuiltin,
    noAllocaBuiltins := env.profile.rejects .alloca,
    noAtomics := env.profile.rejects .atomics,
    featuresKey := if env.frontendIncludeDir.isEmpty then ""
      else InternalCpp.joinPath env.frontendIncludeDir Headers.featuresName,
    frontendDir := env.frontendIncludeDir, frontendName := Headers.presumedDir,
    elementwiseBuiltins := env.elementwiseBuiltins,
    limits := { limits with maxOutputBytes := env.maxPreprocessedBytes } }

/-- The host that reads `lookup` and nothing else. Its actions use no
state, so a preprocessor run with it is pure. -/
def host {ω : Type} (env : Env) : Host ω where
  readFile p := pure ((env.lookup p).bind fun e => if e.readable then some e.contents else none)
  fileExists p := pure (env.lookup p).isSome
  realPath p := pure (((env.lookup p).bind (·.realPath)).getD p)
  timestamp p := pure (((env.lookup p).bind (·.timestamp)).getD InternalCpp.unknownTimestamp)

/-! ## JSON -/

/-- The format tag of the JSON form. -/
def jsonFormat : String := "cfrontend/env"

/-- The version of the JSON form; readers refuse others. -/
def jsonVersion : Nat := 1

private def hexDigits (b : ByteArray) : String := Id.run do
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  let mut s := ""
  for x in b do
    s := (s.push (d (x.toNat / 16))).push (d (x.toNat % 16))
  return s

private def ofHex? (s : String) : Option ByteArray := do
  let v (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
    else none
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then none
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (((← v cs[2*i]!) * 16 + (← v cs[2*i+1]!)).toUInt8)
  return out

/-- The JSON form. Every member is present; files are in the order of
their paths, so equal environments give equal text. A file's contents are
a string (`text`) when they are UTF-8, and lower-case hexadecimal (`hex`)
otherwise; a file that is not `readable` has `"readable": false` and no
contents. The target is written by name, so only the built-in targets
(`Target.all`) can be written: an environment whose target is not one of
them in every fact (`Target.sameFacts`), even under a built-in name, is
refused, as is a builtin whose signature has an integer type of a width no
bit-field type has (`Ast.JsonCodec.builtinBadWidth?`), which
`Ast.BuiltinType.parse?` would not read back. -/
def toJson (env : Env) : Except String Json := do
  match Target.byName? env.target.name with
  | some t => unless t.sameFacts env.target do
      throw s!"the target '{env.target.name}' differs from the built-in target of that name; only built-in targets can be written"
  | none => throw s!"the target '{env.target.name}' is not a built-in target; only built-in targets can be written"
  for d in env.builtins do
    if let some n := Ast.JsonCodec.builtinBadWidth? d then
      throw s!"the builtin '{d.name}' has an integer type of {n} bits, a width no bit-field type has"
  let str (s : String) := Json.str s
  let arr (xs : Array String) := Json.arr (xs.map str)
  let macros := env.macros.map fun
    | .define a => Json.obj #[("define", str a)]
    | .undef n => Json.obj #[("undef", str n)]
  let dirs := env.searchDirs.map fun d => Json.obj #[("path", str d.path), ("system", .bool d.sys)]
  let paths := (env.files.toArray.map (·.1)).qsort (· < ·)
  let files := paths.filterMap fun p => (env.files.get? p).map fun e =>
    let contents := if !e.readable then #[("readable", Json.bool false)] else
      match String.fromUTF8? e.contents with
      | some t => #[("text", str t)]
      | none => #[("hex", str (hexDigits e.contents))]
    Json.obj (#[("path", str p)] ++ contents ++
      (match e.realPath with | some r => #[("realPath", str r)] | none => #[]) ++
      (match e.timestamp with | some t => #[("timestamp", str t)] | none => #[]))
  return .obj (#[("format", str jsonFormat), ("version", .num jsonVersion),
    ("target", str env.target.name), ("dialect", str env.dialect.name),
    ("reject", arr (env.profile.rejected.map (·.name))),
    ("macros", .arr macros), ("preIncludes", arr env.preIncludes),
    ("searchDirs", .arr dirs), ("frontendIncludeDir", str env.frontendIncludeDir),
    ("date", str env.date), ("time", str env.time),
    ("permissive", .bool env.permissive), ("noWarnings", .bool env.noWarnings),
    ("maxPreprocessedBytes", .num env.maxPreprocessedBytes),
    ("files", .arr files), ("builtins", .arr (env.builtins.map Ast.JsonCodec.builtinToJson)),
    ("elementwiseBuiltins", .bool env.elementwiseBuiltins), ("minimalMath", .bool env.minimalMath)] ++
    -- Written only when true, so that the documents without it read the same.
    (if env.fcommon then #[("fcommon", Json.bool true)] else #[]) ++
    (if env.emptyParamsAsVoid then #[("emptyParamsAsVoid", Json.bool true)] else #[]) ++
    -- Written only when there are some, as on the command line.
    (if env.warnings.isEmpty then #[] else #[("warnings", arr (env.warnings.map (·.spelling)))]))

/-- The members of the object `j` are among `known`. -/
private def onlyMembers (what : String) (known : List String) (j : Json) : Except String Unit := do
  let .obj fs := j | throw s!"{what} must be a JSON object"
  for (k, _) in fs do
    unless known.contains k do throw s!"unknown member '{k}' in {what}"

/-- Read the JSON form (`toJson`). Unknown members are refused, so that a
newer form is not misread. -/
def ofJson (j : Json) : Except String Env := do
  onlyMembers "an environment" ["format", "version", "target", "dialect", "reject", "macros",
    "preIncludes", "searchDirs", "frontendIncludeDir", "date", "time", "permissive", "noWarnings",
    "maxPreprocessedBytes", "files", "builtins", "elementwiseBuiltins", "minimalMath", "fcommon",
    "emptyParamsAsVoid", "warnings"] j
  let get (k : String) : Except String Json := match j.get? k with
    | some v => pure v
    | none => throw s!"missing member '{k}' in an environment"
  let getStr (o : Json) (k : String) : Except String String := do
    match o.get? k with
    | some (.str s) => pure s
    | _ => throw s!"member '{k}' must be a string"
  let getBool (k : String) : Except String Bool := do
    match ← get k with
    | .bool b => pure b
    | _ => throw s!"member '{k}' must be true or false"
  let getArr (o : Json) (k : String) : Except String (Array Json) := do
    match o.get? k with
    | some (.arr xs) => pure xs
    | _ => throw s!"member '{k}' must be an array"
  let strs (k : String) : Except String (Array String) := do
    (← getArr j k).mapM fun
      | .str s => pure s
      | _ => throw s!"the elements of '{k}' must be strings"
  if (← getStr j "format") != jsonFormat then throw s!"not a '{jsonFormat}' document"
  match (← get "version").int? with
  | some v => if v != jsonVersion then throw s!"unsupported environment version {v} (expected {jsonVersion})"
  | none => throw "member 'version' must be an integer"
  let tn ← getStr j "target"
  let some target := Target.byName? tn | throw s!"unknown target '{tn}'"
  let dn ← getStr j "dialect"
  let some dialect := Dialect.parse? dn | throw s!"unknown dialect '{dn}'"
  let rejected ← (← strs "reject").mapM fun n => match ProfileFeature.ofName? n with
    | some f => pure f
    | none => throw s!"unknown feature class '{n}'"
  let macros ← (← getArr j "macros").mapM fun m => do
    match m with
    | .obj #[("define", .str a)] => pure (MacroOption.define a)
    | .obj #[("undef", .str n)] => pure (MacroOption.undef n)
    | _ => throw "a macro option must be {\"define\":S} or {\"undef\":S}"
  let searchDirs ← (← getArr j "searchDirs").mapM fun d => do
    onlyMembers "a search directory" ["path", "system"] d
    let path ← getStr d "path"
    let sys ← match d.get? "system" with
      | some (.bool b) => pure b
      | _ => throw "member 'system' of a search directory must be true or false"
    pure ({ path, sys } : SearchDir)
  let maxPreprocessedBytes ← match (← get "maxPreprocessedBytes").int? with
    | some (.ofNat n) => pure n
    | _ => throw "member 'maxPreprocessedBytes' must be a natural number"
  let mut files : FileMap := {}
  for f in ← getArr j "files" do
    onlyMembers "a file" ["path", "text", "hex", "readable", "realPath", "timestamp"] f
    let path ← getStr f "path"
    let readable ← match f.get? "readable" with
      | none => pure true
      | some (.bool false) => pure false
      | some _ => throw s!"member 'readable' of the file '{path}' must be false when present"
    let contents ← match f.get? "text", f.get? "hex", readable with
      | some (.str t), none, true => pure t.toUTF8
      | none, some (.str h), true => match ofHex? h with
        | some b => pure b
        | none => throw s!"the hexadecimal contents of '{path}' are malformed"
      | none, none, false => pure .empty
      | _, _, true => throw s!"the file '{path}' must have exactly one of 'text' and 'hex'"
      | _, _, false => throw s!"the unreadable file '{path}' must have no contents"
    let opt (k : String) : Except String (Option String) := match f.get? k with
      | none => pure none
      | some (.str s) => pure (some s)
      | some _ => throw s!"member '{k}' of a file must be a string"
    if files.contains path then throw s!"the file '{path}' is given twice"
    files := files.insert path { contents, readable, realPath := ← opt "realPath", timestamp := ← opt "timestamp" }
  -- Absent in the documents written before embedder builtins.
  let builtins ← match j.get? "builtins" with
    | none => pure #[]
    | some (.arr bs) => bs.mapM Ast.JsonCodec.builtinOfJson
    | some _ => throw "member 'builtins' must be an array"
  -- Absent in the documents written before the elementwise builtins.
  let elementwiseBuiltins ← match j.get? "elementwiseBuiltins" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw "member 'elementwiseBuiltins' must be true or false"
  -- Absent in the documents written before the minimal `<math.h>`.
  let minimalMath ← match j.get? "minimalMath" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw "member 'minimalMath' must be true or false"
  -- Written only when true (`-fcommon`).
  let fcommon ← match j.get? "fcommon" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw "member 'fcommon' must be true or false"
  -- Written only when true (`--empty-params-as-void`).
  let emptyParamsAsVoid ← match j.get? "emptyParamsAsVoid" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw "member 'emptyParamsAsVoid' must be true or false"
  -- Written only when there are some (the warning options).
  let warnings ← match j.get? "warnings" with
    | none => pure #[]
    | some (.arr ws) => ws.mapM fun
      | .str w => match WarningOption.parse? w with
        | some o => pure o
        | none => throw s!"'{w}' is not a warning option"
      | _ => throw "the elements of 'warnings' must be strings"
    | some _ => throw "member 'warnings' must be an array"

  return { target, dialect, profile := Profile.ofList rejected.toList, macros, builtins, elementwiseBuiltins,
           minimalMath, fcommon, emptyParamsAsVoid, warnings,
           preIncludes := ← strs "preIncludes", searchDirs,
           frontendIncludeDir := ← getStr j "frontendIncludeDir", files,
           date := ← getStr j "date", time := ← getStr j "time",
           permissive := ← getBool "permissive", noWarnings := ← getBool "noWarnings",
           maxPreprocessedBytes }

/-- The JSON text of the environment (`toJson`), or why it cannot be
written. -/
def render (env : Env) : Except String String := (·.render) <$> env.toJson

/-- Read an environment from JSON text. -/
def parse (s : String) : Except String Env := do ofJson (← Json.parse s)

end Env

end LeanCFrontend
