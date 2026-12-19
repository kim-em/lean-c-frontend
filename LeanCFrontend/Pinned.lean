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
SHA-256 of its bytes, and the canonical identity of every file found.
Each query the preprocessor makes, by any route (`#include`,
`#include_next`, `#import`, `#embed`, `__has_include`,
`__has_include_next`, `__has_embed`), reaches the disk only through these
observations (the preprocessor's `Host`), and the record also keeps each
effective query, with its parameters and its answer
(`InternalCpp.FileQuery`): replaying the record (`replay`) repeats every
observation and every query, so it fails when any of them would be
answered differently. The record is compared with an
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
  /-- Clang's elementwise minimum and maximum builtins are accepted
  (`Env.elementwiseBuiltins`): a setting of the environment, so part of
  the manifest's digest, which the record keeps. -/
  elementwiseBuiltins : Bool := false
  /-- The minimal variant of the frontend's `<math.h>` (`Env.minimalMath`):
  a setting of the environment, so part of the manifest's digest, which
  the record keeps, and of its predefined macros. -/
  minimalMath : Bool := false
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
    frontendIncludeDir := frontendRoot, date := m.date, time := m.time,
    elementwiseBuiltins := m.elementwiseBuiltins, minimalMath := m.minimalMath }

/-- The predefined-macro set the manifest elaborates under (#279,
`Env.predefines`): one `#define` line per macro that the built-in
preprocessor has defined at the first line of every primary file and
inline unit, sorted by name, then the `#undef` lines of the standard
macros (and `-U` names) it lacks; an error for a set that would not read
back the same, or a malformed `-D`. It follows from the target, the dialect, the
rejected features, the `-D` and `-U` options (applied, in order) and the
version of the frontend; the record keeps its digest
(`Record.predefines`). -/
def predefines (m : Manifest) : Except String String := m.env.predefines

/-- The SHA-256 of `predefines`. -/
def predefinesDigest (m : Manifest) : Except String String := m.env.predefinesDigest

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
    (if m.timestamp == (default : Manifest).timestamp then #[] else #[("timestamp", .str m.timestamp)]) ++
    (if m.elementwiseBuiltins then #[("elementwiseBuiltins", .bool true)] else #[]) ++
    (if m.minimalMath then #[("minimalMath", .bool true)] else #[]))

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
    "source", "date", "time", "timestamp", "elementwiseBuiltins", "minimalMath"] j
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
      timestamp := (← str? j "timestamp").getD d.timestamp,
      elementwiseBuiltins := (← bool? j "elementwiseBuiltins").getD false,
      minimalMath := (← bool? j "minimalMath").getD false }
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

/-- The name of a roots file: a binding file that binds machine roots for
the manifests in its directory and below it, within a Lake workspace
(`bindingScope`), so that the root package of a workspace binds the
machine roots of its dependencies' manifests, under `.lake/packages`, with
one in its own directory. Its format is that of a local binding file
(`parseLocalBinding`); a relative directory in it is relative to its own
directory. It is never checked in. -/
def rootsFileName : String := "cfrontend-roots.local.json"

/-- `a/b` with `.` and empty components dropped and `..` taken back: none
if a `..` has nothing left to take back. -/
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

/-- The lexical normal form of the absolute path `p`: `.` and empty
components dropped and `..` taken back (`/a/./b/../c` is `/a/c`; `..` at
`/` stays there). -/
def normalizeAbs (p : String) : String :=
  "/" ++ "/".intercalate (go [] (p.splitOn "/"))
where
  go (acc : List String) : List String → List String
    | [] => acc.reverse
    | "" :: r | "." :: r => go acc r
    | ".." :: r => go acc.tail r
    | c :: r => go (c :: acc) r

/-- `dir/rel`. -/
def joinDisk (dir rel : String) : String :=
  if rel.isEmpty then dir else if dir.endsWith "/" then dir ++ rel else dir ++ "/" ++ rel

/-- Whether the absolute, normalized path `p` is `d` or inside it. -/
def within (d p : String) : Bool :=
  p == d || p.startsWith (if d.endsWith "/" then d else d ++ "/")

/-- Where a logical path is. -/
inductive Place where
  /-- The frontend's header of this name (normalized). -/
  | frontend (name : String)
  /-- The disk path, which the system resolves (`..` after a symbolic
  link is the link target's parent). -/
  | disk (path : String)
  deriving DecidableEq, Repr

/-- Where the logical path `p` is, with `dirs` the absolute, normalized
directory of each root but `frontend`: or why `p` is refused. An absolute
name is refused; so is a path whose first component is no root, a path
that leaves the root `frontend` through `..`, and one that leaves every
root through `..` (`src/../inc/a.h` is in the root `inc` if its directory
is that one). -/
def resolve (m : Manifest) (dirs : Array (String × String)) (p : String) : Except String Place := do
  if p.startsWith "/" then throw s!"the absolute name '{p}' is not allowed in a pinned environment"
  match p.splitOn "/" with
  | r :: rest =>
    if (m.root? r).isNone then throw s!"'{p}' is in no root of the pinned environment"
    if r == frontendRoot then
      let some parts := normalizeRel rest | throw s!"'{p}' leaves the root '{frontendRoot}'"
      return .frontend ("/".intercalate parts)
    let some (_, d) := dirs.find? (·.1 == r) | throw s!"'{p}' is in no root of the pinned environment"
    let disk := joinDisk d ("/".intercalate rest)
    if dirs.any fun (_, d) => within d (normalizeAbs disk) then return .disk disk
    throw s!"'{p}' leaves every root of the pinned environment"
  | [] => throw s!"'{p}' is in no root of the pinned environment"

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

open InternalCpp (FileQuery) in
/-- One observation of the disk, or one effective query. -/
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
  /-- A query the preprocessor answered, with its parameters and its
  answer. -/
  | query (q : FileQuery)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace Event

/-- The path an event concerns: a query's name, or its resource. -/
def path : Event → String
  | .lookup p _ | .read p _ | .identity p _ => p
  | .query (.find _ n ..) => n
  | .query (.embed _ p ..) => p

/-- What kind of observation it is, for deduplication. -/
def tag : Event → Nat
  | .lookup .. => 0 | .read .. => 1 | .identity .. => 2 | .query .. => 3

def describeQuery : InternalCpp.FileQuery → String
  | .find op n q d s f =>
    let name := if q then s!"\"{n}\"" else s!"<{n}>"
    let from_ := (match d with | some d => s!" in '{d}', then" | none => "") ++
      (if n.startsWith "/" then "" else s!" from search directory {s}")
    s!"{op} {name}{from_} found " ++ (match f with | some f => s!"'{f}'" | none => "nothing")
  | .embed op p l s a =>
    let lim := match l with | some l => s!" limit({l})" | none => ""
    if !s then s!"{op} of '{p}' with a parameter it does not support was 0"
    else match a with
      | some a => s!"{op} of '{p}'{lim} was {a}"
      | none => s!"{op} of '{p}'{lim} could not read it"

def describe : Event → String
  | .lookup p true => s!"the lookup of '{p}' found it"
  | .lookup p false => s!"the lookup of '{p}' found nothing"
  | .read p (some h) => s!"the file '{p}' had SHA-256 {h}"
  | .read p none => s!"the file '{p}' could not be read"
  | .identity p c => s!"the file '{p}' was '{c}'"
  | .query q => describeQuery q

private def optStr : Option String → Json | some s => .str s | none => .null
private def optNat : Option Nat → Json | some n => .num n | none => .null

def toJson : Event → Json
  | .lookup p f => .obj #[("lookup", .str p), ("found", .bool f)]
  | .read p (some h) => .obj #[("read", .str p), ("sha256", .str h)]
  | .read p none => .obj #[("read", .str p), ("readable", .bool false)]
  | .identity p c => .obj #[("identity", .str p), ("canonical", .str c)]
  | .query (.find op n q d s f) =>
    .obj (#[("query", .str op), ("name", .str n), ("quoted", .bool q)] ++
      (match d with | some d => #[("dir", .str d)] | none => #[]) ++
      #[("start", .num s), ("found", optStr f)])
  | .query (.embed op p l s a) =>
    .obj (#[("query", .str op), ("path", .str p)] ++
      (match l with | some l => #[("limit", .num l)] | none => #[]) ++
      #[("supported", .bool s), ("answer", optNat a)])

private def natOf? : Json → Option Nat
  | j => j.int?.bind fun i => if i ≥ 0 then some i.toNat else none

def ofJson (j : Json) : Except String Event :=
  match j with
  | .obj #[("lookup", .str p), ("found", .bool f)] => pure (.lookup p f)
  | .obj #[("read", .str p), ("sha256", .str h)] => pure (.read p (some h))
  | .obj #[("read", .str p), ("readable", .bool false)] => pure (.read p none)
  | .obj #[("identity", .str p), ("canonical", .str c)] => pure (.identity p c)
  | .obj #[("query", .str op), ("name", .str n), ("quoted", .bool q), ("start", s), ("found", f)] =>
    find op n q none s f
  | .obj #[("query", .str op), ("name", .str n), ("quoted", .bool q), ("dir", .str d), ("start", s), ("found", f)] =>
    find op n q (some d) s f
  | .obj #[("query", .str op), ("path", .str p), ("supported", .bool s), ("answer", a)] =>
    embed op p none s a
  | .obj #[("query", .str op), ("path", .str p), ("limit", l), ("supported", .bool s), ("answer", a)] =>
    match natOf? l with
    | some l => embed op p (some l) s a
    | none => bad
  | _ => bad
where
  bad : Except String Event := throw s!"not an event of a record: {j.render}"
  find (op n : String) (q : Bool) (d : Option String) (s f : Json) : Except String Event :=
    match natOf? s, f with
    | some s, .str f => pure (.query (.find op n q d s (some f)))
    | some s, .null => pure (.query (.find op n q d s none))
    | _, _ => bad
  embed (op p : String) (l : Option Nat) (s : Bool) (a : Json) : Except String Event :=
    match a with
    | .null => pure (.query (.embed op p l s none))
    | a => match natOf? a with
      | some a => pure (.query (.embed op p l s (some a)))
      | none => bad

end Event

/-- What elaborating one primary file in a pinned environment observed. -/
structure Record where
  /-- The manifest's digest (`Manifest.digest`). -/
  manifest : String
  /-- The primary file, as a logical path. -/
  main : String
  /-- The SHA-256 of the predefined-macro set (`Manifest.predefines`,
  #279), which depends on the frontend's version as well as on the
  manifest. Always written by a run that `checkRun` accepts; none in a
  record written before it was (#279), which is still read, and compared
  without it. -/
  predefines : Option String := none
  /-- The SHA-256 of the feature-query table (`Env.featureQueries`, #330):
  the answers of `__has_builtin`, `__has_attribute`, `__has_c_attribute`
  and `__has_extension`, which are not macros, and so not in the
  predefined-macro set, and which depend on the frontend's version as well
  as on the manifest. Always written by a run; none in a record written
  before #330, which is still read, and compared as made with the table of
  then (`Env.legacyFeatureQueriesDigest`: `__has_extension(c_atomic)` 1
  whatever the profile), so such a record of a manifest that rejects
  atomics is a drift. -/
  queries : Option String := none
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
  let pre := match r.predefines with
    | some h => s!",\"predefines\":{(Json.str h).render}"
    | none => ""
  let qs := match r.queries with
    | some h => s!",\"queries\":{(Json.str h).render}"
    | none => ""
  let head := s!"\{\"format\":\"{jsonFormat}\",\"version\":{jsonVersion},\"manifest\":{(Json.str r.manifest).render},\"main\":{(Json.str r.main).render}{pre}{qs},\"events\":["
  let evs := r.events.toList.map (·.toJson.render)
  head ++ (if evs.isEmpty then "" else "\n" ++ ",\n".intercalate evs ++ "\n") ++ "]}\n"

def ofJson (j : Json) : Except String Record := do
  let .obj fs := j | throw "a record must be a JSON object"
  for (k, _) in fs do
    unless ["format", "version", "manifest", "main", "predefines", "queries", "events"].contains k do
      throw s!"unknown member '{k}' in a record"
  unless j.get? "format" == some (.str jsonFormat) do throw s!"not a '{jsonFormat}' document"
  match (j.get? "version").bind Json.int? with
  | some v => if v != jsonVersion then throw s!"unsupported record version {v} (expected {jsonVersion})"
  | none => throw "member 'version' must be an integer"
  let some (.str manifest) := j.get? "manifest" | throw "member 'manifest' must be a string"
  let some (.str main) := j.get? "main" | throw "member 'main' must be a string"
  let some (.arr es) := j.get? "events" | throw "member 'events' must be an array"
  -- Absent in the records written before #279.
  let predefines ← match j.get? "predefines" with
    | none => pure none
    | some (.str h) => pure (some h)
    | some _ => throw "member 'predefines' must be a string"
  -- Absent in the records written before #330.
  let queries ← match j.get? "queries" with
    | none => pure none
    | some (.str h) => pure (some h)
    | some _ => throw "member 'queries' must be a string"
  return { manifest, main, predefines, queries, events := ← es.mapM Event.ofJson }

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
  | .query q, .query q' =>
    s!"{was.path}: the query {Event.describeQuery q'} now, where the expected record has that {Event.describeQuery q}"
  | _, _ => s!"{now.path}: {now.describe}, where the expected record has that {was.describe}"

/-- The predefined macros now have the digest `now`, where the expected
record has `was`. -/
def predefinesChange (was : String) (now : Option String) : String :=
  s!"the predefined macros differ from those the expected record was made with (SHA-256 " ++
    (now.getD "unknown") ++ s!", expected {was}); `lean-cfront-embed predefines` prints them"

/-- The feature queries now have the digest `now`, where the expected
record has `was` (#330). -/
def queriesChange (was : String) (now : Option String) : String :=
  s!"the answers of the feature queries (__has_builtin, __has_extension and the like) differ from those the expected record was made with (SHA-256 " ++
    (now.getD "unknown") ++ s!", expected {was})"

/-- The digest of the feature-query table that the expected record `r` was
made with: its own, or for a record written before #330, which has none,
`legacy` (`Env.legacyFeatureQueriesDigest` of its environment), when
given. -/
def queriesOf (r : Record) (legacy : Option String) : Option String :=
  match r.queries with
  | some h => some h
  | none => legacy

/-- The first difference between the expected record and the actual one,
described with the file or lookup it concerns. A record written before
#330 is compared with the feature-query table `legacyQueries`, when
given. -/
def firstDifference (expected actual : Record) (legacyQueries : Option String := none) :
    Option String := Id.run do
  if expected.manifest != actual.manifest then
    return some "the manifest differs from the one the expected record was made with"
  if expected.main != actual.main then
    return some s!"the expected record is of '{expected.main}', not '{actual.main}'"
  -- A record written before #279 has no digest of the predefined macros.
  if let some h := expected.predefines then
    if actual.predefines != some h then
      return some (predefinesChange h actual.predefines)
  if let some h := expected.queriesOf legacyQueries then
    if actual.queries != some h then
      return some (queriesChange h actual.queries)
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

/-- The path of the expected record of the inline unit with the logical
name `file` (#220, `inline_c`) of the manifest at `manifestPath`:
`M.inline-records/file.json` for `M.json`, apart from the primary files'
records, so that the two never share a path. -/
def inlineRecordPath (manifestPath file : String) : String :=
  (if manifestPath.endsWith ".json" then (manifestPath.dropEnd 5).toString else manifestPath) ++
    ".inline-records/" ++ file ++ ".json"

/-! ## Elaboration -/

/-- A loaded pinned environment: the manifest, where it is, and its
binding for this build, with the real path of each bound directory. -/
structure Loaded where
  manifest : Manifest
  /-- The manifest file. -/
  path : String
  binding : Binding
  /-- The real path of the directory of each root but `frontend`, in
  manifest order, for lookups (`resolve`). -/
  dirs : Array (String × String)
  /-- The real path of each root's directory, in manifest order (none for
  `frontend`). -/
  realDirs : Array (Root × Option String)

/-- The directory part of a file name (`.` for none). -/
def dirName (p : String) : String :=
  match (p.splitOn "/").dropLast with
  | [] => "."
  | [""] => "/"
  | cs => "/".intercalate cs

/-- The parent of the absolute, normalized directory `d` (none for `/`). -/
def parentDir? (d : String) : Option String :=
  if d == "/" then none else some (dirName d)

/-- The environment variable that names the machine's roots file: a roots
file (`rootsFileName`'s format) consulted after those of the workspace, the
only source of machine-wide bindings. Unset or empty, there is none. -/
def rootsEnvVar : String := "CFRONTEND_ROOTS"

/-- The largest binding file read, in bytes. -/
def maxBindingBytes : Nat := 1 <<< 20

/-- The text of the binding file `f`: none when there is nothing at `f`, an
error when it is not a regular file (after symbolic links), is larger than
`maxBindingBytes` or is not UTF-8. Only a regular file is opened, so a FIFO
or a device never blocks the build. -/
def readBindingFile (f : String) : IO (Except String (Option String)) := do
  let md ← try pure (some (← System.FilePath.metadata f))
    catch
      | .noFileOrDirectory .. => pure none
      | e => return .error s!"{f}: cannot read the binding file: {e}"
  let some md := md | return .ok none
  unless md.type == .file do return .error s!"{f}: the binding file is not a regular file"
  if md.byteSize.toNat > maxBindingBytes then
    return .error s!"{f}: the binding file is larger than {maxBindingBytes} bytes"
  let bytes ← try IO.FS.withFile f .read fun h => do
      let mut acc := ByteArray.empty
      repeat
        let chunk ← h.read 65536
        if chunk.isEmpty || acc.size > maxBindingBytes then break
        acc := acc ++ chunk
      return acc
    catch e => return .error s!"{f}: cannot read the binding file: {e}"
  if bytes.size > maxBindingBytes then
    return .error s!"{f}: the binding file is larger than {maxBindingBytes} bytes"
  match String.fromUTF8? bytes with
  | some t => return .ok (some t)
  | none => return .error s!"{f}: the binding file is not UTF-8"

/-- The roots of the binding file `f` (none when there is nothing at `f`),
each directory relative to `base` unless it is absolute. -/
def readBinding (f base : String) : IO (Except String (Option (Array (String × String)))) := do
  match ← readBindingFile f with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some text) =>
    match parseLocalBinding text with
    | .ok rs => return .ok (some (rs.map fun (n, d) => (n, if d.startsWith "/" then d else joinDisk base d)))
    | .error e => return .error s!"{f}: {e}"

/-- The directory that bounds the search for roots files of a manifest in
the real directory `dir`: the root of the Lake workspace, `W` for a
directory under `W/.lake/packages/P` (the outermost such), and otherwise
the manifest's own package's directory, the nearest of `dir` and the
directories above it with a `lakefile.lean` or `lakefile.toml`; `dir`
itself when there is none. -/
def bindingScope (dir : String) : IO String := do
  let parts := (dir.splitOn "/").toArray
  for h : i in [0:parts.size] do
    if parts[i] == ".lake" && parts[i+1]? == some "packages" && i + 2 < parts.size then
      let w := "/".intercalate (parts[0:i].toArray.toList)
      return if w.isEmpty then "/" else w
  let mut d? := some dir
  while h : d?.isSome do
    let d := d?.get h
    -- `lakefile.lean` and `lakefile.toml`.
    for ext in ["lean", "toml"] do
      if ← System.FilePath.pathExists (joinDisk d ("lakefile." ++ ext)) then return d
    d? := parentDir? d
  return dir

/-- The binding files of the manifest `m` at `path`, nearest first, with
their roots (each directory made absolute): the local binding file
(`localBindingPath`; a relative directory in it is relative to the current
directory), and, when `m` has machine roots, the roots files
(`rootsFileName`) in the manifest's real directory and each directory above
it up to its `bindingScope`, then the file that `rootsEnv` (the value of
`rootsEnvVar`) names, if any (a relative directory in a roots file is
relative to the file's directory). A roots file that is the local binding
file (of a manifest named `cfrontend-roots.json`) is read once, as the
local binding file. Also returns the places looked at. -/
def bindingFiles (m : Manifest) (path : String) (rootsEnv : Option String) :
    IO (Except String (Array (String × Array (String × String)) × Array String)) := do
  let cwd := (← IO.currentDir).toString
  let abs (p : String) := if p.startsWith "/" then p else joinDisk cwd p
  let mut out := #[]
  let lb := localBindingPath path
  let mut looked := #[lb]
  match ← readBinding lb cwd with
  | .ok (some rs) => out := out.push (lb, rs)
  | .ok none => pure ()
  | .error e => return .error e
  unless m.roots.any (·.kind == .machine) do return .ok (out, looked)
  let dir ← try pure (← IO.FS.realPath (dirName path)).toString
    catch e => return .error s!"{path}: cannot resolve the manifest's directory: {e}"
  let lbReal ← try pure (some (← IO.FS.realPath lb).toString) catch _ => pure none
  let scope ← bindingScope dir
  let mut d? := some dir
  while h : d?.isSome do
    let d := d?.get h
    let f := joinDisk d rootsFileName
    let fReal ← try pure (some (← IO.FS.realPath f).toString) catch _ => pure none
    unless lbReal.isSome && fReal == lbReal do
      looked := looked.push f
      match ← readBinding f d with
      | .ok (some rs) => out := out.push (f, rs)
      | .ok none => pure ()
      | .error e => return .error e
    d? := if d == scope then none else parentDir? d
  if let some f := rootsEnv.filter (!·.isEmpty) then
    looked := looked.push s!"{f} ({rootsEnvVar})"
    match ← readBinding f (dirName (abs f)) with
    | .ok (some rs) => out := out.push (f, rs)
    | .ok none => return .error s!"{f}: the roots file that {rootsEnvVar} names does not exist"
    | .error e => return .error e
  return .ok (out, looked)

/-- The real directory of each machine root of `m`, from the binding files
of the manifest at `path` (`bindingFiles`): each root must be bound by at
least one; each directory that binds it must resolve, and all must have
the same real path, or the binding is ambiguous. -/
def machineBinding (m : Manifest) (path : String) (rootsEnv : Option String) :
    IO (Except String (Array (String × String))) := do
  let (files, looked) ← match ← bindingFiles m path rootsEnv with
    | .ok r => pure r
    | .error e => return .error e
  let mut out := #[]
  for r in m.roots do
    unless r.kind == .machine do continue
    let found := files.filterMap fun (f, rs) => (rs.find? (·.1 == r.name)).map fun (_, d) => (f, d)
    let some (f, d) := found[0]? |
      return .error s!"{path}: the root '{r.name}' has no directory in the local binding of this machine: \
        no binding file binds it (looked at {", ".intercalate looked.toList})"
    let mut real? : Option String := none
    for (f', d') in found do
      let c ← try pure (← IO.FS.realPath d').toString
        catch e => return .error s!"{f'}: the directory '{d'}' of the root '{r.name}' cannot be resolved: {e}"
      match real? with
      | none => real? := some c
      | some c0 =>
        unless c == c0 do
          return .error s!"{path}: the binding of the root '{r.name}' is ambiguous: \
            {f} binds it to '{d}' ({c0}) and {f'} to '{d'}' ({c})"
    out := out.push (r.name, real?.getD d)
  return .ok out

/-- Read and bind the manifest at `path`, with the toolchain's sysroot
`sysroot` and the machine roots bound by the binding files of the manifest
(`machineBinding`), with `rootsEnv` for the value of `rootsEnvVar`. -/
def loadWith (path : String) (sysroot : Option String) (rootsEnv : Option String) :
    IO (Except String Loaded) := do
  let text ← try IO.FS.readFile path
    catch e => return .error s!"{path}: cannot read the manifest: {e}"
  let m ← match Manifest.parse text with
    | .ok m => pure m
    | .error e => return .error s!"{path}: {e}"
  let machine ← match ← machineBinding m path rootsEnv with
    | .ok rs => pure rs
    | .error e => return .error e
  let b ← match bind m (dirName path) sysroot machine with
    | .ok b => pure b
    | .error e => return .error s!"{path}: {e}"
  let mut realDirs := #[]
  let mut dirs := #[]
  for r in m.roots do
    match b.get? r.name with
    | none => realDirs := realDirs.push (r, none)
    | some d =>
      let rd ← try pure (← IO.FS.realPath d).toString
        catch _ => return .error s!"{path}: the directory '{d}' of the root '{r.name}' does not exist"
      realDirs := realDirs.push (r, some rd)
      -- Lookups use the real path too, so that what a path names does not
      -- depend on how the directory was spelled (a symbolic link and `..`).
      dirs := dirs.push (r.name, rd)
  return .ok { manifest := m, path, binding := b, dirs, realDirs }

/-- Read and bind the manifest at `path` (`loadWith`), with the machine's
roots file from `rootsEnvVar`. -/
def load (path : String) (sysroot : Option String) : IO (Except String Loaded) := do
  loadWith path sysroot (← IO.getEnv rootsEnvVar)

namespace Loaded

/-- The logical path, in the first root in manifest order that contains it,
of the real path `real`. -/
def logicalOf (l : Loaded) (real : String) : Option String :=
  l.realDirs.findSome? fun
    | (r, some d) =>
      if real == d then some r.name
      else if within d real then
        some (r.name ++ "/" ++ (real.drop (if d.endsWith "/" then d.length else d.length + 1)).toString)
      else none
    | _ => none

/-- The frontend's header of the normalized name `n`, if there is one, in
the header set of the manifest's `minimalMath` (`minimal`,
`Headers.headersFor`). -/
def frontendFile (n : String) (minimal : Bool := false) : Option ByteArray :=
  (Headers.headersFor minimal).findSome? fun (h, text) => if h == n then some text.toUTF8 else none

end Loaded

/-! ## The frontend root on the disk -/

/-- The files of the root `frontend`, as the pinned host serves them: each
bundled header's name in the root and its bytes (`Headers.headersFor
minimal`, in UTF-8, for a manifest whose `minimalMath` is `minimal`),
sorted by name. A record's read of `frontend/N` (with `N` normalized:
`frontend/./stddef.h` is `stddef.h`) has the SHA-256 of the bytes of `N`
here. -/
def frontendHeadersFor (minimal : Bool) : Array (String × ByteArray) :=
  (((Headers.headersFor minimal).map fun (n, t) => (n, t.toUTF8)).toArray).qsort (·.1 < ·.1)

/-- The files of the root `frontend` of a manifest without `minimalMath`
(`frontendHeadersFor false`). -/
def frontendHeaders : Array (String × ByteArray) := frontendHeadersFor false

/-- Write the files of the root `frontend` (`frontendHeadersFor minimal`) into the
directory `dir`, which must not exist or be empty, so that it then holds
exactly them (#248): a C compiler run with `-nostdinc` and this directory
where the manifest's search list has `frontend` compiles the bytes that
the pinned environment elaborated. The files are written, and each handle
flushed (a write error is an error), in a private sibling directory made
by exclusive creation (`.NAME.tmp-PID-RANDOM`), which is then renamed to
`dir`: the rename replaces a missing or empty `dir` and fails on one that
another writer has filled meanwhile, so `dir` is never seen partly
written, and of two concurrent calls only one succeeds. Returns each
file's name and the SHA-256 of its bytes as read back from `dir` (an
error if they are not the frontend's), as a record's read events of the
root have them. -/
def writeFrontendHeaders (dir : String) (minimal : Bool := false) :
    IO (Except String (Array (String × String))) := do
  let d := if dir.all (· == '/') then dir else (dir.dropEndWhile (· == '/')).toString
  let notEmpty := s!"the directory '{dir}' is not empty: the frontend's headers are written into an empty one, which then holds them alone"
  try
    if ← System.FilePath.pathExists d then
      unless ← System.FilePath.isDir d do return .error s!"'{dir}' is not a directory"
      unless (← System.FilePath.readDir d).isEmpty do return .error notEmpty
    let parent := dirName d
    let base := ((d.splitOn "/").getLast?).getD d
    IO.FS.createDirAll parent
    let stage := joinDisk parent s!".{base}.tmp-{← Headers.uniqueSuffix}"
    IO.FS.createDir stage
    try
      for (n, b) in frontendHeadersFor minimal do
        IO.FS.withFile (joinDisk stage n) .write fun h => do
          h.write b
          h.flush
      IO.FS.rename stage d
    catch e =>
      try IO.FS.removeDirAll stage catch _ => pure ()
      if ← System.FilePath.isDir d then
        unless (← System.FilePath.readDir d).isEmpty do return .error notEmpty
      throw e
    let mut out := #[]
    for (n, b) in frontendHeadersFor minimal do
      let b' ← IO.FS.readBinFile (joinDisk d n)
      unless b' == b do return .error s!"'{joinDisk d n}' does not have the frontend's bytes after it was written"
      out := out.push (n, Sha256.hexDigest b')
    return .ok out
  catch e => return .error s!"cannot write the frontend's headers into '{dir}': {e}"

/-- The state of a pinned run: the observations, the files found (for the
environment it returns) and the errors. -/
structure RunState where
  events : Array Event := #[]
  seen : Std.HashSet (Nat × String) := {}
  queries : Std.HashSet InternalCpp.FileQuery := {}
  files : FileMap := {}
  errors : Array String := #[]

/-- Record an observation, once for its kind and path; a query, once for
its parameters and answer. -/
def RunState.note (st : RunState) (e : Event) : RunState :=
  match e with
  | .query q =>
    if st.queries.contains q then st
    else { st with events := st.events.push e, queries := st.queries.insert q }
  | _ =>
    if st.seen.contains (e.tag, e.path) then st
    else { st with events := st.events.push e, seen := st.seen.insert (e.tag, e.path) }

/-- Where the logical path `p` is, or none, with the error recorded, when
the pinned environment refuses it. -/
def placeOf (l : Loaded) (ref : IO.Ref RunState) (p : String) : IO (Option Place) := do
  match resolve l.manifest l.dirs p with
  | .error e => ref.modify fun st => { st with errors := st.errors.push e }; return none
  | .ok pl => return some pl

/-- Whether `p` is a regular file, by its metadata (after symbolic links):
not a directory, a FIFO or a device, which are never opened. -/
def isRegularFile (p : String) : IO Bool := do
  try return (← System.FilePath.metadata p).type == .file
  catch _ => return false

/-- The canonical identity of a file found at `disk`, if its real path is
inside some root: otherwise the error, recorded, that `p` leaves every
root through a symbolic link. -/
def containedReal (l : Loaded) (ref : IO.Ref RunState) (p disk : String) : IO (Option String) := do
  let real ← try pure (← IO.FS.realPath disk).toString catch _ => pure disk
  match l.logicalOf real with
  | some lg => return some lg
  | none =>
    let e := s!"'{p}' leaves every root of the pinned environment (through a symbolic link, to '{real}')"
    ref.modify fun st => { st with errors := st.errors.push e }
    return none

/-- The canonical identity of the regular file at `disk`, the place of the
logical path `p`, if there is one inside some root. -/
def locate (l : Loaded) (ref : IO.Ref RunState) (p disk : String) : IO (Option String) := do
  if !(← isRegularFile disk) then return none
  containedReal l ref p disk

/-- The entry of the returned environment for the file `p` with the
canonical identity `c`: with the bytes read, when `read` is some (none for
a file that cannot be read); otherwise, for a file only found, the existence
marker (`readable` false, no contents), which the preprocessor never reads
since it did not, kept as is once the file is read. -/
def RunState.entry (st : RunState) (ts p c : String) (read : Option (Option ByteArray)) : RunState :=
  let set (e? : Option FileEntry) : FileEntry :=
    let e : FileEntry := e?.getD { readable := false }
    let e : FileEntry := match read with
      | some (some b) => { e with contents := b, readable := true }
      | some none => { e with contents := .empty, readable := false }
      | none => e
    { e with realPath := if c == p then none else some c, timestamp := some ts }
  { st with files := st.files.alter p (some ∘ set) }

/-- The host of a pinned run: logical paths are resolved to the disk
through the binding, the frontend's headers are served from memory, and
every observation and query is recorded in `ref`. A file's bytes are read
only when the preprocessor reads the file. -/
def host (l : Loaded) (ref : IO.Ref RunState) : Host IO.RealWorld :=
  let ts := l.manifest.timestamp
  let canonicalFrontend (n : String) := frontendRoot ++ "/" ++ n
  let frontendFile (n : String) := Loaded.frontendFile n l.manifest.minimalMath
  let fileExists (p : String) : IO Bool := do
    match ← placeOf l ref p with
    | none => return false
    | some (.frontend n) =>
      let b := frontendFile n
      ref.modify fun st =>
        let st := st.note (.lookup p b.isSome)
        -- Under another name than its own (`frontend/./stddef.h`), it is
        -- in the environment, with its own name as its identity.
        match b with
        | some b => if p == canonicalFrontend n then st else st.entry ts p (canonicalFrontend n) (some (some b))
        | none => st
      return b.isSome
    | some (.disk disk) =>
      match ← locate l ref p disk with
      | none => ref.modify (·.note (.lookup p false)); return false
      | some c =>
        ref.modify fun st => ((st.note (.lookup p true)).note (.identity p c)).entry ts p c none
        return true
  let readFile (p : String) : IO (Option ByteArray) := do
    match ← placeOf l ref p with
    | none => return none
    | some (.frontend n) =>
      let some b := frontendFile n | return none
      ref.modify fun st =>
        let st := st.note (.read p (some (Sha256.hexDigest b)))
        if p == canonicalFrontend n then st else st.entry ts p (canonicalFrontend n) (some (some b))
      return some b
    | some (.disk disk) =>
      let some c ← locate l ref p disk | return none
      let r ← try some <$> IO.FS.readBinFile disk catch _ => pure none
      ref.modify fun st => ((st.note (.read p (r.map Sha256.hexDigest))).note (.identity p c)).entry ts p c (some r)
      return r
  let realPath (p : String) : IO String := do
    match ← placeOf l ref p with
    | none => return p
    | some (.frontend n) => return if (frontendFile n).isSome then canonicalFrontend n else p
    | some (.disk disk) =>
      let some c ← locate l ref p disk | return p
      ref.modify fun st => (st.note (.identity p c)).entry ts p c none
      return c
  -- The frontend's headers have none, as in `Env.lookup`.
  let timestamp (p : String) : IO String :=
    pure (if p.startsWith (frontendRoot ++ "/") then InternalCpp.unknownTimestamp else ts)
  let onQuery (q : InternalCpp.FileQuery) : IO Unit := ref.modify (·.note (.query q))
  { readFile, fileExists, realPath, timestamp, onQuery }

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
  /-- Why the predefined-macro set (`Manifest.predefines`) could not be
  written, when it could not: then the record has no digest of it, and
  `checkRun` refuses the run (`pinned.predefines`). -/
  predefinesError : Option String := none
  result : Except (Array Diagnostic) Elaborated

/-- The elaboration of `run` and `runInline`, after the primary file's
observations (in `ref`): `source`, the bytes of the primary file `file`, in
the pinned environment `l`, through its host. -/
def runFrom (l : Loaded) (ref : IO.Ref RunState) (file : String) (source : ByteArray)
    (h : Host IO.RealWorld := host l ref) : IO Run := do
  let m := l.manifest
  let env := m.env
  -- The declarations' provenance takes the record's digests of the files
  -- read through the host (#194), which hash the same bytes. The primary
  -- file's is that of `source`, not of a read of the same path through the
  -- host, which the record does not note again: it is left out.
  let digests : IO (String → Option String) := do
    let reads : Std.HashMap String String := (← ref.get).events.foldl (init := {}) fun m e =>
      match e with
      | .read p (some h) => if p == file then m else m.insert p h
      | _ => m
    return reads.get?
  let result ← elaborateBytesWith h env source file digests
  let st ← ref.get
  let (predefines, predefinesError) := match env.predefinesDigest with
    | .ok d => (some d, none)
    | .error e => (none, some e)
  let queries := some env.featureQueriesDigest
  let env := { env with files := st.files }
  return { file, source, env, record := { manifest := m.digest, main := file, predefines, queries, events := st.events },
           errors := st.errors, predefinesError, result }

/-- Elaborate the primary file `rel` (a path in the source root) in the
pinned environment `l`, with the built-in preprocessor, recording what it
observes. Fails only when `rel` is not a regular file inside the source
root, checked before it is opened, or cannot be read. -/
def run (l : Loaded) (rel : String) : IO (Except String Run) := do
  let m := l.manifest
  if rel.startsWith "/" then
    return .error s!"the primary file '{rel}' is an absolute name, not a path in the source root '{m.source}'"
  let some parts := normalizeRel (rel.splitOn "/") |
    return .error s!"the primary file '{rel}' leaves the source root '{m.source}'"
  if parts.isEmpty then return .error s!"the primary file '{rel}' names no file in the source root '{m.source}'"
  let file := m.source ++ "/" ++ "/".intercalate parts
  let ref ← IO.mkRef ({} : RunState)
  let fail (why : String) : IO (Except String Run) := do
    return .error ((← ref.get).errors[0]?.getD s!"'{file}' {why}")
  let some (.disk disk) ← placeOf l ref file | fail "is not a file of the pinned environment"
  let some c ← locate l ref file disk | fail "is not a regular file of the pinned environment"
  let source ← try IO.FS.readBinFile disk
    catch e => return .error s!"{file}: cannot read the primary file: {e}"
  ref.modify fun st => (st.note (.read file (some (Sha256.hexDigest source)))).entry m.timestamp file c (some (some source))
  return .ok (← runFrom l ref file source)

/-- Elaborate the inline unit `source`, whose logical name is `file` (#220,
`inline_c`): as `run`, but its bytes are given, not read. The unit is not a
file: the record has no observation of it, the returned environment does
not have it, its canonical identity is its logical name (whatever the disk
has there), and its `__TIMESTAMP__` is the unknown timestamp, which
`elaborateBytes` gives a name the environment lacks. A lookup of `file`
by the C (`#include __FILE__`) is one of the disk, recorded like any
other. `file` must be a path in a root of `l` other than `frontend`. -/
def runInline (l : Loaded) (file : String) (source : ByteArray) : IO (Except String Run) := do
  match resolve l.manifest l.dirs file with
  | .error e => return .error e
  | .ok (.frontend _) => return .error s!"the inline unit '{file}' cannot be in the root '{frontendRoot}'"
  | .ok (.disk _) =>
    let ref ← IO.mkRef {}
    let h := host l ref
    let h := { h with
      realPath := fun p => if p == file then pure file else h.realPath p
      timestamp := fun p => if p == file then pure InternalCpp.unknownTimestamp else h.timestamp p }
    return .ok (← runFrom l ref file source h)

/-- Whether two programs are equal, in time linear in the size of their
shared types, where the derived `BEq`, which walks the tree, takes
exponential time (`Ast.TypeIntern`): by their JSON encodings, which are
exact (the decoder inverts the encoder: typedef names, spellings and
positions included, and the widths of the `bits` integer kinds, #276; the
test suite checks it, with `JsonCodec.roundTrip`, on every program it
elaborates, so that two programs with the same encoding are equal),
unless one has a floating constant that the encoding does not keep
exactly (`EncState.badFloat`), or an integer kind of a width the decoder
refuses (`EncState.badWidth`), which is compared with `BEq`. The embedder
builtins are also compared with `BEq` (they share no types, so it is
linear): the encoding spells their types in C (`BuiltinType.spelling`),
which has no spelling for a `bits` integer kind, and an embedder that
builds an `Env` in Lean may give one. -/
def sameProgram (a b : Ast.Program) : Bool :=
  a.builtins == b.builtins &&
  match Ast.JsonCodec.encodeStringAux a, Ast.JsonCodec.encodeStringAux b with
  | (s, _, none), (t, _, none) => s == t
  | _, _ => a == b

/-- Whether two elaborations are equal: `sameProgram` and the diagnostics. -/
def sameElaborated (a b : Elaborated) : Bool :=
  a.diagnostics == b.diagnostics && sameProgram a.program b.program

/-- A pinned diagnostic, without a position. -/
def diag (id msg : String) : Diagnostic := Diagnostic.error id msg

/-- The checks of `checked` (below) on the run `r`, whose expected record,
at `recPath`, is `expected`, which the command `update` writes. -/
def checkRun (r : Run) (recPath update : String) (expected : Option Record) :
    IO (Except (Array Diagnostic) (Elaborated × Run)) := do
  if !r.errors.isEmpty then
    return .error (r.errors.map (diag "pinned.path") ++ match r.result with
      | .error ds => ds
      | .ok _ => #[])
  -- A set that cannot be written (#279): the program's own errors when it
  -- has some (a malformed `-D` is one of every unit), and otherwise this.
  if let some e := r.predefinesError then
    return .error (match r.result with
      | .error ds => ds
      | .ok _ => #[diag "pinned.predefines" s!"the predefined macros of the manifest cannot be pinned: {e}"])
  let some exp := expected |
    return .error #[diag "pinned.record-missing"
      s!"{recPath}: there is no expected record of '{r.file}'; write it with {update}"]
  if let some d := exp.firstDifference r.record (some r.env.legacyFeatureQueriesDigest) then
    return .error #[diag "pinned.drift" s!"{d} (the expected record is {recPath})"]
  match r.result with
  | .error ds => return .error ds
  | .ok e =>
    match elaborateBytes r.env r.source r.file with
    | .ok e' =>
      if sameElaborated e' e then return .ok (e, r)
      return .error #[diag "pinned.equivalence"
        s!"internal error: elaborateBytes on the recorded environment of '{r.file}' gives another program; this is a bug in lean-cfront"]
    | .error _ => return .error #[diag "pinned.equivalence"
        s!"internal error: elaborateBytes on the recorded environment of '{r.file}' fails; this is a bug in lean-cfront"]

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
  checkRun r (recordPath l.path rel) s!"`lake exe lean-cfront-embed update {l.path} {rel}`" expected

/-- Read the expected record of `rel`, if there is one. -/
def readExpected (l : Loaded) (rel : String) : IO (Except String (Option Record)) := do
  let p := recordPath l.path rel
  if !(← System.FilePath.pathExists p) then return .ok none
  match Record.parse (← IO.FS.readFile p) with
  | .ok r => return .ok (some r)
  | .error e => return .error s!"{p}: {e}"

/-! ## Replay -/

/-- The answer the disk gives now to the query `q`, through the host `h`,
as the preprocessor answers it (`InternalCpp.findInclude`,
`embedAvailability`, `embedDirective`). -/
def answer (l : Loaded) (h : Host IO.RealWorld) : InternalCpp.FileQuery → IO InternalCpp.FileQuery
  | .find op n q d s _ => do
    let mut found := none
    for (c, _, _) in InternalCpp.includeCandidates l.manifest.env.searchDirs n (d.map (·, false)) s do
      if ← h.fileExists c then found := some c; break
    return .find op n q d s found
  | .embed op p lim sup _ => do
    if !sup then return .embed op p lim sup (some 0)
    let r ← h.readFile p
    let n := r.map fun b => match lim with | some k => min k b.size | none => b.size
    let a := if op == "#embed" then n else some (match n with | none => 0 | some 0 => 2 | some _ => 1)
    return .embed op p lim sup a

/-- What the disk says now about the observation or query `e`, as an
event of the same kind and path, with the errors of the pinned environment
it gives (a path that now leaves every root): the replay that the rebuild
check runs before a module that uses the record is reused. The raw bytes of
every file are hashed, with no newline normalization. -/
def observe (l : Loaded) (e : Event) : IO (Event × Array String) := do
  let ref ← IO.mkRef ({} : RunState)
  let h := host l ref
  let now ← match e with
    | .lookup p _ => pure (.lookup p (← h.fileExists p))
    | .read p _ => pure (.read p ((← h.readFile p).map Sha256.hexDigest))
    | .identity p _ => pure (.identity p (← h.realPath p))
    | .query q => pure (.query (← answer l h q))
  return (now, (← ref.get).errors)

/-- Replay every observation and query of a record: the first that differs
or that the pinned environment now refuses, if any, described as
`Record.firstDifference` and `checked` describe it. -/
def replay (l : Loaded) (r : Record) : IO (Option String) := do
  if r.manifest != l.manifest.digest then
    return some "the manifest differs from the one the expected record was made with"
  if let some h := r.predefines then
    let now := l.manifest.predefinesDigest.toOption
    if now != some h then return some (Record.predefinesChange h now)
  if let some h := r.queriesOf (some l.manifest.env.legacyFeatureQueriesDigest) then
    let now := l.manifest.env.featureQueriesDigest
    if now != h then return some (Record.queriesChange h (some now))
  for e in r.events do
    let (now, errs) ← observe l e
    if let some err := errs[0]? then return some s!"{e.path}: {err}"
    if now != e then return some (e.change now)
  return none


/-! ### The pinned entry points lower their typed source trees

A pinned run's result (`Run.result`) is what `elaborateBytesWith` gave,
through the run's host, in the manifest's environment, on the run's bytes
and file name (`runFrom_result`); so on success it is the lowering of the
tree of that run of `typeSourceBytesWith` (`runFrom_lower`, from
`elaborateBytesWith_lower`). `run` (`include_c`, through `checked`) and
`runInline` (`inline_c`, then `checkRun`) are such runs (`run_result`,
`runInline_result`). Besides, `checkRun` accepts a run only when
`elaborateBytes` on the environment the run recorded gives an equal
elaboration (`sameElaborated`, which compares encodings: it is not proved
to be equality, so the replay's program is its own). -/

/-- `runFrom`'s result is a run of `elaborateBytesWith` through its host,
from the state it started in. -/
theorem runFrom_result {l : Loaded} {ref : IO.Ref RunState} {file : String} {source : ByteArray}
    {h : Host IO.RealWorld} {w w' : ST.Internal.Void IO.RealWorld} {r : Run}
    (hr : runFrom l ref file source h w = .ok r w') :
    ∃ digests w₁, elaborateBytesWith h l.manifest.env source file digests w = .ok r.result w₁ ∧
      r.file = file ∧ r.source = source := by
  unfold runFrom at hr
  obtain ⟨result, w₁, hres, hr⟩ := io_bind_ok hr
  obtain ⟨st, w₂, _, hr⟩ := io_bind_ok hr
  cases hp : l.manifest.env.predefinesDigest <;>
  · simp only [hp, io_pure_run, EST.Out.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨_, w₁, hres, rfl, rfl⟩

/-- `run`'s run is a `runFrom` through the pinned host (`host`). -/
theorem run_result {l : Loaded} {rel : String} {w w' : ST.Internal.Void IO.RealWorld} {r : Run}
    (hr : run l rel w = .ok (.ok r) w') :
    ∃ ref w₁ w₂, runFrom l ref r.file r.source (host l ref) w₁ = .ok r w₂ := by
  unfold run at hr
  split at hr
  · simp [io_pure_run] at hr
  · cases hn : normalizeRel (rel.splitOn "/") with
    | none => simp [hn, io_pure_run] at hr
    | some parts =>
      simp only [hn] at hr
      split at hr
      · simp [io_pure_run] at hr
      · obtain ⟨ref, w₀, _, hr⟩ := io_bind_ok hr
        obtain ⟨pl, w₁, _, hr⟩ := io_bind_ok hr
        split at hr
        · obtain ⟨c, w₂, _, hr⟩ := io_bind_ok hr
          split at hr
          · obtain ⟨e, w₃, he, hr⟩ := io_bind_ok hr
            cases e with
            | error a =>
              -- (Only the handler returns early, with an error.)
              rw [io_tryCatch_run] at he
              split at he
              next b w₄ hb =>
                obtain ⟨_, _, _, hb⟩ := io_bind_ok hb
                cases hb
                cases he
              next =>
                cases he
                simp [EarlyReturn.runK, io_pure_run] at hr
            | ok source =>
              simp only [EarlyReturn.runK] at hr
              obtain ⟨_, w₄, _, hr⟩ := io_bind_ok hr
              obtain ⟨r₀, w₅, hrun, hr⟩ := io_bind_ok hr
              simp only [io_pure_run, EST.Out.ok.injEq, Except.ok.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              obtain ⟨_, _, _, hf, hs⟩ := runFrom_result hrun
              rw [hf, hs]
              exact ⟨ref, w₄, _, hrun⟩
          · obtain ⟨_, _, _, hr⟩ := io_bind_ok hr
            simp [io_pure_run] at hr
        · obtain ⟨_, _, _, hr⟩ := io_bind_ok hr
          simp [io_pure_run] at hr

/-- `runFrom` lowers its typed source tree: a successful result is the
lowering of the tree of the run of `typeSourceBytesWith` through the host,
from the same state (`TypedRun`), with its warnings. -/
theorem runFrom_lower {l : Loaded} {ref : IO.Ref RunState} {file : String} {source : ByteArray}
    {h : Host IO.RealWorld} {w w' : ST.Internal.Void IO.RealWorld} {r : Run} {e : Elaborated}
    (hr : runFrom l ref file source h w = .ok r w') (he : r.result = .ok e) :
    ∃ digests w₁ t, typeSourceBytesWith h l.manifest.env source file digests w = .ok (.ok t) w₁ ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      TypedRun h l.manifest.env source file digests w w₁ t := by
  obtain ⟨digests, w₁, hel, _, _⟩ := runFrom_result hr
  rw [he] at hel
  obtain ⟨t, ht, hl, hd, hrun⟩ := elaborateBytesWith_lower hel
  exact ⟨digests, w₁, t, ht, hl, hd, hrun⟩

/-- `runInline`'s run is a `runFrom`, through some host. -/
theorem runInline_result {l : Loaded} {file : String} {source : ByteArray}
    {w w' : ST.Internal.Void IO.RealWorld} {r : Run}
    (hr : runInline l file source w = .ok (.ok r) w') :
    ∃ h ref w₁ w₂, runFrom l ref file source h w₁ = .ok r w₂ := by
  unfold runInline at hr
  cases hres : resolve l.manifest l.dirs file with
  | error _ => simp [hres, io_pure_run] at hr
  | ok pl =>
    cases pl with
    | frontend _ => simp [hres, io_pure_run] at hr
    | disk _ =>
      simp only [hres] at hr
      obtain ⟨ref, w₀, _, hr⟩ := io_bind_ok hr
      obtain ⟨r₀, w₁, hrun, hr⟩ := io_bind_ok hr
      simp only [io_pure_run, EST.Out.ok.injEq, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, ref, w₀, w₁, hrun⟩

/-- **A checked run lowers its typed source tree** (`checkRun`): a run
that the checks accept has elaborated, and `elaborateBytes` on the
environment it recorded, with its bytes and file name, gives an equal
elaboration (`sameElaborated`: the same diagnostics, and programs with the
same encoding, `sameProgram`), which is the lowering of the tree that
`typeSourceBytes` gives on the same input, with typing's warnings
(`elaborateBytes_lower`). -/
theorem checkRun_lower {r : Run} {recPath update : String} {expected : Option Record}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated} {r' : Run}
    (h : checkRun r recPath update expected w = .ok (.ok (e, r')) w') :
    r' = r ∧ r.result = .ok e ∧
      ∃ e' t, elaborateBytes r.env r.source r.file = .ok e' ∧ sameElaborated e' e = true ∧
        typeSourceBytes r.env r.source r.file = .ok t ∧
        TypedSource.lower t.program = .ok e'.program ∧ e'.diagnostics = t.diagnostics := by
  unfold checkRun at h
  split at h
  · simp [io_pure_run] at h
  · cases hpe : r.predefinesError with
    | some _ => simp [hpe, io_pure_run] at h
    | none =>
      cases expected with
      | none => simp [hpe, io_pure_run] at h
      | some exp =>
        cases hd : exp.firstDifference r.record (some r.env.legacyFeatureQueriesDigest) with
        | some _ => simp [hpe, hd, io_pure_run] at h
        | none =>
          cases hr : r.result with
          | error _ => simp [hpe, hd, hr, io_pure_run] at h
          | ok e₀ =>
            cases he : elaborateBytes r.env r.source r.file with
            | error _ => simp [hpe, hd, hr, he, io_pure_run] at h
            | ok e' =>
              by_cases hs : sameElaborated e' e₀ = true
              · simp only [hpe, hd, hr, he, hs, ↓reduceIte, io_pure_run, EST.Out.ok.injEq,
                  Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨⟨rfl, rfl⟩, -⟩ := h
                obtain ⟨t, ht, hl, hdg⟩ := elaborateBytes_lower he
                exact ⟨rfl, rfl, e', t, rfl, hs, ht, hl, hdg⟩
              · simp [hpe, hd, hr, he, hs, io_pure_run] at h

/-- **A checked elaboration lowers its typed source tree** (`checked`, the
entry point of `include_c`; `inline_c` is `runInline_checkRun_lower`): for
a successful run, the run of `run` from the same state gave the run `r`,
whose result is the elaboration returned, `e`; `e` is the lowering of the
tree of the run of `typeSourceBytesWith` through the pinned host, in the
manifest's environment, on `r`'s bytes and file name (`TypedRun`), with
its warnings; and, as `checkRun_lower` states, `elaborateBytes` on the
environment `r` recorded gives an elaboration `sameElaborated` with `e`,
the lowering of the tree that `typeSourceBytes` gives there. -/
theorem checked_lower {l : Loaded} {rel : String} {expected : Option Record}
    {w w' : ST.Internal.Void IO.RealWorld} {e : Elaborated} {r : Run}
    (h : checked l rel expected w = .ok (.ok (e, r)) w') :
    (∃ w₁, run l rel w = .ok (.ok r) w₁) ∧ r.result = .ok e ∧
      (∃ ref digests w₁ w₂ t,
        typeSourceBytesWith (host l ref) l.manifest.env r.source r.file digests w₁ = .ok (.ok t) w₂ ∧
        TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
        TypedRun (host l ref) l.manifest.env r.source r.file digests w₁ w₂ t) ∧
      ∃ e' t, elaborateBytes r.env r.source r.file = .ok e' ∧ sameElaborated e' e = true ∧
        typeSourceBytes r.env r.source r.file = .ok t ∧
        TypedSource.lower t.program = .ok e'.program ∧ e'.diagnostics = t.diagnostics := by
  unfold checked at h
  obtain ⟨x, w₁, hx, h⟩ := io_bind_ok h
  cases x with
  | error _ => simp [io_pure_run] at h
  | ok r₀ =>
    obtain ⟨r₁, w₂, h1, h⟩ := io_bind_ok h
    simp only [io_pure_run, EST.Out.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, hres, rest⟩ := checkRun_lower h
    obtain ⟨ref, v₁, _, hrun⟩ := run_result hx
    obtain ⟨digests, v₂, t, ht, hl, hd, htr⟩ := runFrom_lower hrun hres
    exact ⟨⟨w₁, hx⟩, hres, ⟨ref, digests, v₁, v₂, t, ht, hl, hd, htr⟩, rest⟩

/-- **An inline unit lowers its typed source tree** (`inline_c`:
`runInline`, then `checkRun`): when both succeed, the elaboration returned
is the lowering of the tree of a run of `typeSourceBytesWith` through the
inline unit's host, in the manifest's environment, on the unit's bytes and
name (`TypedRun`), with its warnings. -/
theorem runInline_checkRun_lower {l : Loaded} {file : String} {source : ByteArray}
    {recPath update : String} {expected : Option Record}
    {w w' v v' : ST.Internal.Void IO.RealWorld} {r r' : Run} {e : Elaborated}
    (hr : runInline l file source w = .ok (.ok r) w')
    (hc : checkRun r recPath update expected v = .ok (.ok (e, r')) v') :
    ∃ h digests w₁ w₂ t, typeSourceBytesWith h l.manifest.env source file digests w₁ = .ok (.ok t) w₂ ∧
      TypedSource.lower t.program = .ok e.program ∧ e.diagnostics = t.diagnostics ∧
      TypedRun h l.manifest.env source file digests w₁ w₂ t := by
  obtain ⟨h, ref, w₁, _, hrun⟩ := runInline_result hr
  obtain ⟨_, hres, _⟩ := checkRun_lower hc
  obtain ⟨digests, w₂, t, ht, hl, hd, htr⟩ := runFrom_lower hrun hres
  exact ⟨h, digests, w₁, w₂, t, ht, hl, hd, htr⟩

end LeanCFrontend.Pinned
