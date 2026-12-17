/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elaborate
import LeanCFrontend.Util.Sha256

/-!
# Pinned environments

A pinned environment (`docs/INTERFACE.md`, *Pinned environments*; PLAN.md,
*Outputs*, *Embedding C in Lean*) is an `Env` built from a `Manifest`,
which names its include roots and their roles but not their disk paths.
Elaboration in it sees logical paths only, a root's name and a path
relative to it (`inc/a.h`), in source locations, `__FILE__`,
`__BASE_FILE__` and the canonical names `#pragma once` compares; disk
paths are used only for lookup, through a `Binding` of the root names to
directories that each build makes locally. So the result does not depend
on where a checkout is.

Elaborating in a pinned environment (`Pinned.run`) uses the built-in
preprocessor only, and records what it observed of the disk (`Record`):
every lookup with its answer, misses included, every file read with the
SHA-256 of its bytes, and every file's canonical identity. Each query the
preprocessor makes, by any route (`#include`, `#include_next`, `#import`,
`#embed`, `__has_include`, `__has_include_next`, `__has_embed`), reaches
the disk only through these three observations (the preprocessor's
`Host`), so equal observations give equal answers to every query: replaying
the record (`replay`) recomputes them. The record is compared with an
expected one, checked in next to the manifest and written only by an
explicit update command (`lean-cfront-embed update`); `checked` refuses to
elaborate without one, and reports the first observation that differs.
-/

namespace LeanCFrontend.Pinned

open InternalCpp (SearchDir Host)

/-! ## Manifests -/

/-- How a build binds a root to a directory. -/
inductive RootKind where
  /-- The frontend's own headers, served from memory (`Headers.headers`);
  the root named `frontend`. -/
  | frontend
  /-- The directory `rel` of the Lean toolchain in use (its sysroot):
  `include` holds `lean/lean.h`, `include/clang` Clang's resource
  headers. -/
  | toolchain (rel : String)
  /-- The directory `rel`, relative to the manifest's own directory: part of
  the checkout. -/
  | package (rel : String)
  /-- A directory of the machine, from its local binding (`Binding`), which
  is never checked in or compared. -/
  | machine
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An include root. -/
structure Root where
  /-- Its name: a nonempty path component (no `/`, not `.` or `..`). -/
  name : String
  /-- Files found through it are system headers. -/
  system : Bool := false
  /-- It is on the `#include` search list (in manifest order); the source
  root need not be. -/
  search : Bool := true
  kind : RootKind := .machine
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The name of the frontend's root. -/
def frontendRoot : String := "frontend"

/-- What determines a pinned environment, apart from the local binding of
its roots. -/
structure Manifest where
  target : Target := Target.x86_64_linux
  dialect : Dialect := Dialect.default
  profile : Profile := {}
  /-- `-D` and `-U`, in order. -/
  macros : Array MacroOption := #[]
  /-- The roots, in manifest order: the search list is those with `search`,
  in this order, and a file's canonical identity uses the first root that
  contains its real path. The root `frontend` is among them. -/
  roots : Array Root
  /-- The root of the primary source files. -/
  source : String
  /-- `__DATE__`, `__TIME__` and every `__TIMESTAMP__`, quotes included. -/
  date : String := "\"Jan  1 1970\""
  time : String := "\"00:00:00\""
  timestamp : String := InternalCpp.unknownTimestamp
  deriving Inhabited

namespace Manifest

def root? (m : Manifest) (n : String) : Option Root := m.roots.find? (·.name == n)

/-- A root name is a nonempty path component. -/
def validName (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\\'

/-- The manifest's own consistency: unique valid root names, one
`frontend` root, on the search list and a system root, and a source root
that is a root other than `frontend`. -/
def validate (m : Manifest) : Except String Unit := do
  for h : i in [0:m.roots.size] do
    let r := m.roots[i]
    unless validName r.name do throw s!"the root name '{r.name}' is not a path component"
    if m.roots[0:i].toArray.any (·.name == r.name) then throw s!"the root '{r.name}' is named twice"
    if (r.name == frontendRoot) != (r.kind == .frontend) then
      throw s!"the root '{frontendRoot}', and only it, is the frontend's headers"
    match r.kind with
    | .toolchain rel | .package rel =>
      if rel.startsWith "/" || (rel.splitOn "/").contains ".." then
        throw s!"the directory '{rel}' of the root '{r.name}' must be relative and stay inside"
    | _ => pure ()
  match m.root? frontendRoot with
  | some r => unless r.search && r.system do
      throw s!"the root '{frontendRoot}' is a system root on the search list"
  | none => throw s!"the roots must include '{frontendRoot}', the frontend's headers, where the search list has them"
  if m.source == frontendRoot then throw s!"the source root cannot be '{frontendRoot}'"
  if (m.root? m.source).isNone then throw s!"the source root '{m.source}' is not a root"

/-- The environment: the search list of the roots' names (a file's path is
its root's name, `/` and its path in the root), the frontend's headers
under `frontend`, no files (the pinned host reads them), and the fixed
dates. -/
def env (m : Manifest) : Env :=
  { target := m.target, dialect := m.dialect, profile := m.profile, macros := m.macros,
    searchDirs := (m.roots.filter (·.search)).map fun r => ({ path := r.name, sys := r.system } : SearchDir),
    frontendIncludeDir := frontendRoot, date := m.date, time := m.time }

/-! ### JSON -/

def jsonFormat : String := "cfrontend/manifest"
def jsonVersion : Nat := 1

def rootToJson (r : Root) : Json :=
  .obj (#[("name", .str r.name)] ++
    (if r.system && r.kind != .frontend then #[("system", .bool true)] else #[]) ++
    (if r.search then #[] else #[("search", .bool false)]) ++
    match r.kind with
    | .toolchain d => #[("toolchain", .str d)]
    | .package d => #[("package", .str d)]
    | _ => #[])

/-- The canonical JSON form: every member that has its default is
omitted, except the target, dialect, roots and source. -/
def toJson (m : Manifest) : Json :=
  .obj (#[("format", .str jsonFormat), ("version", .num jsonVersion),
    ("target", .str m.target.name), ("dialect", .str m.dialect.name)] ++
    (if m.profile.rejected.isEmpty then #[] else
      #[("reject", .arr (m.profile.rejected.map (.str ·.name)))]) ++
    (if m.macros.isEmpty then #[] else #[("macros", .arr (m.macros.map fun
      | .define a => Json.obj #[("define", .str a)]
      | .undef n => Json.obj #[("undef", .str n)]))]) ++
    #[("roots", .arr (m.roots.map rootToJson)), ("source", .str m.source)] ++
    (if m.date == (default : Manifest).date then #[] else #[("date", .str m.date)]) ++
    (if m.time == (default : Manifest).time then #[] else #[("time", .str m.time)]) ++
    (if m.timestamp == (default : Manifest).timestamp then #[] else #[("timestamp", .str m.timestamp)]))

/-- The SHA-256 of the canonical form, which the record keeps. -/
def digest (m : Manifest) : String := Sha256.hexDigest m.toJson.render.toUTF8

private def onlyMembers (what : String) (known : List String) (j : Json) : Except String Unit := do
  let .obj fs := j | throw s!"{what} must be a JSON object"
  for (k, _) in fs do
    unless known.contains k do throw s!"unknown member '{k}' in {what}"

private def str? (j : Json) (k : String) : Except String (Option String) :=
  match j.get? k with
  | none => pure none
  | some (.str s) => pure (some s)
  | some _ => throw s!"member '{k}' must be a string"

private def bool? (j : Json) (k : String) : Except String (Option Bool) :=
  match j.get? k with
  | none => pure none
  | some (.bool b) => pure (some b)
  | some _ => throw s!"member '{k}' must be true or false"

private def arr? (j : Json) (k : String) : Except String (Array Json) :=
  match j.get? k with
  | none => pure #[]
  | some (.arr xs) => pure xs
  | some _ => throw s!"member '{k}' must be an array"

def rootOfJson (j : Json) : Except String Root := do
  onlyMembers "a root" ["name", "system", "search", "toolchain", "package"] j
  let some name ← str? j "name" | throw "a root has a 'name'"
  let kind ← match ← str? j "toolchain", ← str? j "package" with
    | some d, none => pure (RootKind.toolchain d)
    | none, some d => pure (.package d)
    | none, none => pure (if name == frontendRoot then .frontend else .machine)
    | some _, some _ => throw s!"the root '{name}' has both 'toolchain' and 'package'"
  if kind == .frontend && (j.get? "system").isSome then
    throw s!"the root '{frontendRoot}' is always a system root: it has no 'system'"
  return { name, kind, system := kind == .frontend || (← bool? j "system").getD false,
           search := (← bool? j "search").getD true }

/-- Read a manifest (`toJson`; the members with defaults may be omitted).
Unknown members and other versions are refused. -/
def ofJson (j : Json) : Except String Manifest := do
  onlyMembers "a manifest" ["format", "version", "target", "dialect", "reject", "macros", "roots",
    "source", "date", "time", "timestamp"] j
  if (← str? j "format") != some jsonFormat then throw s!"not a '{jsonFormat}' document"
  match (j.get? "version").bind Json.int? with
  | some v => if v != jsonVersion then throw s!"unsupported manifest version {v} (expected {jsonVersion})"
  | none => throw "member 'version' must be an integer"
  let some tn ← str? j "target" | throw "missing member 'target'"
  let some target := Target.byName? tn | throw s!"unknown target '{tn}'"
  let some dn ← str? j "dialect" | throw "missing member 'dialect'"
  let some dialect := Dialect.parse? dn | throw s!"unknown dialect '{dn}'"
  let rejected ← (← arr? j "reject").mapM fun
    | .str n => match ProfileFeature.ofName? n with
      | some f => pure f
      | none => throw s!"unknown feature class '{n}'"
    | _ => throw "the elements of 'reject' must be strings"
  let macros ← (← arr? j "macros").mapM fun
    | .obj #[("define", .str a)] => pure (MacroOption.define a)
    | .obj #[("undef", .str n)] => pure (MacroOption.undef n)
    | _ => throw "a macro option must be {\"define\":S} or {\"undef\":S}"
  let some (.arr rs) := j.get? "roots" | throw "member 'roots' must be an array"
  let roots ← rs.mapM rootOfJson
  let some source ← str? j "source" | throw "missing member 'source'"
  let d : Manifest := default
  let m : Manifest :=
    { target, dialect, profile := Profile.ofList rejected.toList, macros, roots, source,
      date := (← str? j "date").getD d.date, time := (← str? j "time").getD d.time,
      timestamp := (← str? j "timestamp").getD d.timestamp }
  m.validate
  return m

def parse (s : String) : Except String Manifest := do ofJson (← Json.parse s)

end Manifest

/-! ## Bindings and logical paths -/

/-- The disk directory of each root of a manifest but `frontend`, for one
build. -/
abbrev Binding := Std.HashMap String String

/-- The local binding file of a manifest: `M.local.json` for `M.json`
(`M.json.local.json` for a name without `.json`). It is
`{"format":"cfrontend/roots","version":1,"roots":{NAME:DIR,...}}` and is
never checked in. -/
def localBindingPath (manifestPath : String) : String :=
  (if manifestPath.endsWith ".json" then (manifestPath.dropEnd 5).toString else manifestPath) ++ ".local.json"

/-- The roots of a local binding file. -/
def parseLocalBinding (s : String) : Except String (Array (String × String)) := do
  let j ← Json.parse s
  unless j.get? "format" == some (.str "cfrontend/roots") do throw "not a 'cfrontend/roots' document"
  unless (j.get? "version").bind Json.int? == some 1 do throw "unsupported local binding version"
  let some (.obj rs) := j.get? "roots" | throw "member 'roots' must be an object"
  rs.mapM fun
    | (n, .str d) => pure (n, d)
    | (n, _) => throw s!"the directory of the root '{n}' must be a string"

/-- `a/b` with `.` and empty components dropped and `..` taken back, if it
does not leave the root. -/
def normalizeRel (parts : List String) : Option (List String) :=
  go [] parts
where
  go (acc : List String) : List String → Option (List String)
    | [] => some acc.reverse
    | "" :: r | "." :: r => go acc r
    | ".." :: r => match acc with
      | _ :: acc => go acc r
      | [] => none
    | c :: r => go (c :: acc) r

/-- A logical path: its root and its normalized path in the root. -/
structure Logical where
  root : Root
  rel : String
  deriving Inhabited

/-- The root and normalized relative path of the logical path `p`, or why
`p` is not one: an absolute name, a path in no root, or a path that leaves
its root through `..`. -/
def resolve (m : Manifest) (p : String) : Except String Logical := do
  if p.startsWith "/" then throw s!"the absolute name '{p}' is not allowed in a pinned environment"
  match p.splitOn "/" with
  | r :: rest =>
    let some root := m.root? r | throw s!"'{p}' is in no root of the pinned environment"
    let some parts := normalizeRel rest | throw s!"'{p}' leaves the root '{r}'"
    return { root, rel := "/".intercalate parts }
  | [] => throw s!"'{p}' is in no root of the pinned environment"

/-- `dir/rel`. -/
def joinDisk (dir rel : String) : String :=
  if rel.isEmpty then dir else if dir.endsWith "/" then dir ++ rel else dir ++ "/" ++ rel

/-- Bind each root of `m` but `frontend` to a disk directory: a toolchain
root under `sysroot`, a package root under `manifestDir`, a machine root
from `machine` (the local binding). -/
def bind (m : Manifest) (manifestDir : String) (sysroot : Option String)
    (machine : Array (String × String)) : Except String Binding := do
  let mut b : Binding := {}
  for r in m.roots do
    match r.kind with
    | .frontend => pure ()
    | .toolchain d =>
      let some s := sysroot | throw s!"the toolchain root '{r.name}' needs the Lean toolchain's directory"
      b := b.insert r.name (joinDisk s d)
    | .package d => b := b.insert r.name (joinDisk manifestDir d)
    | .machine =>
      let some (_, d) := machine.find? (·.1 == r.name) |
        throw s!"the root '{r.name}' has no directory in the local binding of this machine"
      b := b.insert r.name d
  return b

/-! ## Records -/

/-- One observation of the disk. -/
inductive Event where
  /-- Whether a regular file is at `path`, which a query looked for. -/
  | lookup (path : String) (found : Bool)
  /-- The file at `path` was read: the SHA-256 of its bytes, or none for a
  file that exists but cannot be read. -/
  | read (path : String) (sha256 : Option String)
  /-- The canonical identity of the file at `path` (`#pragma once`,
  `#import`, include guards): the logical path of its real path, in the
  first root, in manifest order, that contains it. -/
  | identity (path : String) (canonical : String)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Event

def path : Event → String
  | .lookup p _ | .read p _ | .identity p _ => p

/-- What kind of observation it is, for deduplication. -/
def tag : Event → Nat
  | .lookup .. => 0 | .read .. => 1 | .identity .. => 2

def describe : Event → String
  | .lookup p true => s!"the lookup of '{p}' found it"
  | .lookup p false => s!"the lookup of '{p}' found nothing"
  | .read p (some h) => s!"the file '{p}' had SHA-256 {h}"
  | .read p none => s!"the file '{p}' could not be read"
  | .identity p c => s!"the file '{p}' was '{c}'"

def toJson : Event → Json
  | .lookup p f => .obj #[("lookup", .str p), ("found", .bool f)]
  | .read p (some h) => .obj #[("read", .str p), ("sha256", .str h)]
  | .read p none => .obj #[("read", .str p), ("readable", .bool false)]
  | .identity p c => .obj #[("identity", .str p), ("canonical", .str c)]

def ofJson : Json → Except String Event
  | .obj #[("lookup", .str p), ("found", .bool f)] => pure (.lookup p f)
  | .obj #[("read", .str p), ("sha256", .str h)] => pure (.read p (some h))
  | .obj #[("read", .str p), ("readable", .bool false)] => pure (.read p none)
  | .obj #[("identity", .str p), ("canonical", .str c)] => pure (.identity p c)
  | j => throw s!"not an event of a record: {j.render}"

end Event

/-- What elaborating one primary file in a pinned environment observed. -/
structure Record where
  /-- The manifest's digest (`Manifest.digest`). -/
  manifest : String
  /-- The primary file, as a logical path. -/
  main : String
  /-- The observations, in the order they were first made, each once: the
  primary file's read first. -/
  events : Array Event
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Record

def jsonFormat : String := "cfrontend/record"
def jsonVersion : Nat := 1

/-- The JSON text: one event per line, so that a change to the record
reads as a change to the lines of the files it concerns. -/
def render (r : Record) : String :=
  let head := s!"\{\"format\":\"{jsonFormat}\",\"version\":{jsonVersion},\"manifest\":{(Json.str r.manifest).render},\"main\":{(Json.str r.main).render},\"events\":["
  let evs := r.events.toList.map (·.toJson.render)
  head ++ (if evs.isEmpty then "" else "\n" ++ ",\n".intercalate evs ++ "\n") ++ "]}\n"

def ofJson (j : Json) : Except String Record := do
  let .obj fs := j | throw "a record must be a JSON object"
  for (k, _) in fs do
    unless ["format", "version", "manifest", "main", "events"].contains k do
      throw s!"unknown member '{k}' in a record"
  unless j.get? "format" == some (.str jsonFormat) do throw s!"not a '{jsonFormat}' document"
  match (j.get? "version").bind Json.int? with
  | some v => if v != jsonVersion then throw s!"unsupported record version {v} (expected {jsonVersion})"
  | none => throw "member 'version' must be an integer"
  let some (.str manifest) := j.get? "manifest" | throw "member 'manifest' must be a string"
  let some (.str main) := j.get? "main" | throw "member 'main' must be a string"
  let some (.arr es) := j.get? "events" | throw "member 'events' must be an array"
  return { manifest, main, events := ← es.mapM Event.ofJson }

def parse (s : String) : Except String Record := do ofJson (← Json.parse s)

/-- How the observation `now` differs from the expected `was`, of the same
kind and path. -/
def _root_.LeanCFrontend.Pinned.Event.change (was now : Event) : String :=
  match was, now with
  | .lookup p false, .lookup _ true => s!"{p}: a file is now found here, where the expected record has none"
  | .lookup p true, .lookup _ false => s!"{p}: no file is found here any more, where the expected record has one"
  | .read p (some h), .read _ (some h') =>
    s!"{p}: the file's bytes differ from the expected record (SHA-256 {h'}, expected {h})"
  | .read p (some _), .read _ none => s!"{p}: the file can no longer be read"
  | .read p none, .read _ (some _) => s!"{p}: the file can now be read, where the expected record has it unreadable"
  | .identity p c, .identity _ c' =>
    s!"{p}: the file's canonical identity is now '{c'}', where the expected record has '{c}'"
  | _, _ => s!"{now.path}: {now.describe}, where the expected record has that {was.describe}"

/-- The first difference between the expected record and the actual one,
described with the file or lookup it concerns. -/
def firstDifference (expected actual : Record) : Option String := Id.run do
  if expected.manifest != actual.manifest then
    return some "the manifest differs from the one the expected record was made with"
  if expected.main != actual.main then
    return some s!"the expected record is of '{expected.main}', not '{actual.main}'"
  let n := min expected.events.size actual.events.size
  for i in [0:n] do
    let e := expected.events[i]!
    let a := actual.events[i]!
    if e != a then
      if e.tag == a.tag && e.path == a.path then return some (e.change a)
      return some s!"{a.path}: the elaboration now observes that {a.describe}, where the expected record has that {e.describe}"
  if expected.events.size > n then
    let e := expected.events[n]!
    return some s!"{e.path}: the elaboration no longer observes that {e.describe}"
  if actual.events.size > n then
    let a := actual.events[n]!
    return some s!"{a.path}: the elaboration now also observes that {a.describe}"
  return none

end Record

/-- The path of the expected record of the primary file `rel` (relative to
the source root) of the manifest at `manifestPath`: `M.records/rel.json`
for `M.json`. -/
def recordPath (manifestPath rel : String) : String :=
  (if manifestPath.endsWith ".json" then (manifestPath.dropEnd 5).toString else manifestPath) ++
    ".records/" ++ rel ++ ".json"

/-! ## Elaboration -/

/-- A loaded pinned environment: the manifest, where it is, and its
binding for this build, with the real path of each bound directory. -/
structure Loaded where
  manifest : Manifest
  /-- The manifest file. -/
  path : String
  binding : Binding
  /-- The real path of each root's directory, in manifest order (none for
  `frontend`). -/
  realDirs : Array (Root × Option String)

/-- The directory part of a file name (`.` for none). -/
def dirName (p : String) : String :=
  match (p.splitOn "/").dropLast with
  | [] => "."
  | [""] => "/"
  | cs => "/".intercalate cs

/-- Read and bind the manifest at `path`, with the toolchain's sysroot
`sysroot` and the machine's local binding file next to it, if any. -/
def load (path : String) (sysroot : Option String) : IO (Except String Loaded) := do
  let text ← try IO.FS.readFile path
    catch e => return .error s!"{path}: cannot read the manifest: {e}"
  let m ← match Manifest.parse text with
    | .ok m => pure m
    | .error e => return .error s!"{path}: {e}"
  let lb := localBindingPath path
  let machine ← if ← System.FilePath.pathExists lb then
      match parseLocalBinding (← IO.FS.readFile lb) with
      | .ok rs => pure rs
      | .error e => return .error s!"{lb}: {e}"
    else pure #[]
  let b ← match bind m (dirName path) sysroot machine with
    | .ok b => pure b
    | .error e => return .error s!"{path}: {e}"
  let mut realDirs := #[]
  for r in m.roots do
    match b.get? r.name with
    | none => realDirs := realDirs.push (r, none)
    | some d =>
      let rd ← try pure (← IO.FS.realPath d).toString
        catch _ => return .error s!"{path}: the directory '{d}' of the root '{r.name}' does not exist"
      realDirs := realDirs.push (r, some rd)
  return .ok { manifest := m, path, binding := b, realDirs }

namespace Loaded

/-- The logical path, in the first root in manifest order that contains it,
of the real path `real`. -/
def logicalOf (l : Loaded) (real : String) : Option String :=
  l.realDirs.findSome? fun
    | (r, some d) =>
      if real == d then some r.name
      else if real.startsWith (if d.endsWith "/" then d else d ++ "/") then
        some (r.name ++ "/" ++ (real.drop (if d.endsWith "/" then d.length else d.length + 1)).toString)
      else none
    | _ => none

/-- The frontend's header at the logical path `p`, if it is one. -/
def frontendFile (p : String) : Option ByteArray :=
  if p.startsWith (frontendRoot ++ "/") then
    let n := (p.drop (frontendRoot.length + 1)).toString
    Headers.headers.findSome? fun (h, text) => if h == n then some text.toUTF8 else none
  else none

end Loaded

/-- The state of a pinned run: the observations, the files read (for the
environment it returns) and the errors. -/
structure RunState where
  events : Array Event := #[]
  seen : Std.HashSet (Nat × String) := {}
  files : FileMap := {}
  errors : Array String := #[]

def RunState.note (st : RunState) (e : Event) : RunState :=
  if st.seen.contains (e.tag, e.path) then st
  else { st with events := st.events.push e, seen := st.seen.insert (e.tag, e.path) }

/-- The disk path of the logical path `p`, or the error (recorded) that it
is not one. -/
def diskOf (l : Loaded) (ref : IO.Ref RunState) (p : String) : IO (Option (Logical × String)) := do
  match resolve l.manifest p with
  | .error e => ref.modify fun st => { st with errors := st.errors.push e }; return none
  | .ok lg =>
    match l.binding.get? lg.root.name with
    | some d => return some (lg, joinDisk d lg.rel)
    | none => return none

def isRegularFile (p : String) : IO Bool := do
  try
    if ← System.FilePath.isDir p then pure false else System.FilePath.pathExists p
  catch _ => pure false

/-- The real path of a file found at `disk`, if it stays inside some root:
otherwise the error, recorded, that `p` leaves every root through a
symbolic link. -/
def containedReal (l : Loaded) (ref : IO.Ref RunState) (p disk : String) : IO (Option String) := do
  let real ← try pure (← IO.FS.realPath disk).toString catch _ => pure disk
  match l.logicalOf real with
  | some lg => return some lg
  | none =>
    let e := s!"'{p}' leaves every root of the pinned environment (through a symbolic link, to '{real}')"
    ref.modify fun st => { st with errors := st.errors.push e }
    return none

/-- The host of a pinned run: logical paths are resolved to the disk
through the binding, the frontend's headers are served from memory, and
every observation is recorded in `ref`. -/
def host (l : Loaded) (ref : IO.Ref RunState) : Host IO.RealWorld :=
  let fileExists (p : String) : IO Bool := do
    if let some _ := Loaded.frontendFile p then
      ref.modify (·.note (.lookup p true)); return true
    if p.startsWith (frontendRoot ++ "/") then
      ref.modify (·.note (.lookup p false)); return false
    let some (_, disk) ← diskOf l ref p | return false
    let found ← isRegularFile disk
    let found ← if found then pure (← containedReal l ref p disk).isSome else pure false
    ref.modify (·.note (.lookup p found))
    -- A file found only by a query is in the returned environment too, so
    -- that `elaborateBytes` finds it (its bytes are observed only if it
    -- is read).
    if found && !(← ref.get).files.contains p then
      let r ← try some <$> IO.FS.readBinFile disk catch _ => pure none
      ref.modify fun st => { st with files := st.files.insert p (match r with
        | some b => { contents := b, timestamp := some l.manifest.timestamp }
        | none => { readable := false }) }
    return found
  let readFile (p : String) : IO (Option ByteArray) := do
    if let some b := Loaded.frontendFile p then
      ref.modify (·.note (.read p (some (Sha256.hexDigest b)))); return some b
    if p.startsWith (frontendRoot ++ "/") then return none
    let some (_, disk) ← diskOf l ref p | return none
    if !(← isRegularFile disk) then return none
    if (← containedReal l ref p disk).isNone then return none
    let r ← try some <$> IO.FS.readBinFile disk catch _ => pure none
    ref.modify fun st =>
      let st := st.note (.read p (r.map Sha256.hexDigest))
      { st with files := st.files.insert p (match r with
          | some b => { contents := b, timestamp := some l.manifest.timestamp }
          | none => { readable := false }) }
    return r
  let realPath (p : String) : IO String := do
    if (Loaded.frontendFile p).isSome then return p
    let some (_, disk) ← diskOf l ref p | return p
    if !(← isRegularFile disk) then return p
    let some c ← containedReal l ref p disk | return p
    ref.modify fun st =>
      let st := st.note (.identity p c)
      { st with files := st.files.modify p ({ · with realPath := if c == p then none else some c }) }
    return c
  -- The frontend's headers have none, as in `Env.lookup`.
  let timestamp (p : String) : IO String :=
    pure (if (Loaded.frontendFile p).isSome then InternalCpp.unknownTimestamp else l.manifest.timestamp)
  { readFile, fileExists, realPath, timestamp }

/-- One elaboration in a pinned environment. -/
structure Run where
  /-- The primary file, as a logical path. -/
  file : String
  /-- Its bytes. -/
  source : ByteArray
  /-- The environment, with every file read added under its logical path
  (with its canonical identity, and `__TIMESTAMP__`): `elaborateBytes` on
  it, with `source` and `file`, gives `result`. -/
  env : Env
  record : Record
  /-- The errors of the pinned environment: absolute names and paths that
  leave every root. -/
  errors : Array String
  result : Except (Array Diagnostic) Elaborated

/-- Elaborate the primary file `rel` (relative to the source root) in the
pinned environment `l`, with the built-in preprocessor, recording what it
observes. Fails only when the primary file cannot be read. -/
def run (l : Loaded) (rel : String) : IO (Except String Run) := do
  let m := l.manifest
  let file := m.source ++ "/" ++ rel
  let ref ← IO.mkRef ({} : RunState)
  let some (_, disk) ← diskOf l ref file |
    return .error ((← ref.get).errors[0]?.getD s!"'{file}' is not a file of the pinned environment")
  let source ← try IO.FS.readBinFile disk
    catch e => return .error s!"{file}: cannot read the primary file: {e}"
  ref.modify fun st =>
    let st := st.note (.read file (some (Sha256.hexDigest source)))
    { st with files := st.files.insert file { contents := source, timestamp := some m.timestamp } }
  let env := m.env
  let result ← elaborateBytesWith (host l ref) env source file
  let st ← ref.get
  let env := { env with files := st.files }
  return .ok { file, source, env, record := { manifest := m.digest, main := file, events := st.events },
               errors := st.errors, result }

/-- A pinned diagnostic, without a position. -/
def diag (id msg : String) : Diagnostic := Diagnostic.error id msg

/-- Elaborate the primary file `rel` in `l` against the expected record
`expected` (none when there is none): the program, with the record and
the run, or the diagnostics. The errors, in order of precedence: a path
the pinned environment refuses (`pinned.path`), no expected record
(`pinned.record-missing`), a record that differs from the expected one
(`pinned.drift`, naming the first file or lookup that differs), the
program's own diagnostics, and a result that `elaborateBytes` on the
returned environment does not reproduce (`pinned.equivalence`, a bug). -/
def checked (l : Loaded) (rel : String) (expected : Option Record) :
    IO (Except (Array Diagnostic) (Elaborated × Run)) := do
  let r ← match ← run l rel with
    | .ok r => pure r
    | .error e => return .error #[diag "pinned.path" e]
  if !r.errors.isEmpty then
    return .error (r.errors.map (diag "pinned.path") ++ match r.result with
      | .error ds => ds
      | .ok _ => #[])
  let some exp := expected |
    return .error #[diag "pinned.record-missing"
      s!"{recordPath l.path rel}: there is no expected record of '{r.file}'; write it with `lake exe lean-cfront-embed update {l.path} {rel}`"]
  if let some d := exp.firstDifference r.record then
    return .error #[diag "pinned.drift" s!"{d} (the expected record is {recordPath l.path rel})"]
  match r.result with
  | .error ds => return .error ds
  | .ok e =>
    match elaborateBytes r.env r.source r.file with
    | .ok e' =>
      if e'.program == e.program && e'.diagnostics == e.diagnostics then return .ok (e, r)
      return .error #[diag "pinned.equivalence"
        s!"internal error: elaborateBytes on the recorded environment of '{r.file}' gives another program; this is a bug in lean-cfront"]
    | .error _ => return .error #[diag "pinned.equivalence"
        s!"internal error: elaborateBytes on the recorded environment of '{r.file}' fails; this is a bug in lean-cfront"]

/-- Read the expected record of `rel`, if there is one. -/
def readExpected (l : Loaded) (rel : String) : IO (Except String (Option Record)) := do
  let p := recordPath l.path rel
  if !(← System.FilePath.pathExists p) then return .ok none
  match Record.parse (← IO.FS.readFile p) with
  | .ok r => return .ok (some r)
  | .error e => return .error s!"{p}: {e}"

/-! ## Replay -/

/-- What the disk says now about the observation `e`, as an event of the
same kind and path: the replay that the rebuild check runs before a module
that uses the record is reused. The raw bytes of every file are hashed,
with no newline normalization. -/
def observe (l : Loaded) (e : Event) : IO Event := do
  let ref ← IO.mkRef ({} : RunState)
  let h := host l ref
  match e with
  | .lookup p _ => return .lookup p (← h.fileExists p)
  | .read p _ => return .read p ((← h.readFile p).map Sha256.hexDigest)
  | .identity p _ => return .identity p (← h.realPath p)

/-- Replay every observation of a record: the first that differs, if any,
described as `Record.firstDifference` describes it. -/
def replay (l : Loaded) (r : Record) : IO (Option String) := do
  if r.manifest != l.manifest.digest then
    return some "the manifest differs from the one the expected record was made with"
  for e in r.events do
    let now ← observe l e
    if now != e then return some (e.change now)
  return none

end LeanCFrontend.Pinned
