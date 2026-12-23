/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target
import LeanCFrontend.Dialect
import LeanCFrontend.Profile
import LeanCFrontend.MacroOption
import LeanCFrontend.Warnings
import LeanCFrontend.Util.Json
import LeanCFrontend.Util.Sha256

/-!
# The data of pinned environments

The types of a pinned environment's manifest and record (`Manifest`,
`Root`, `RootKind`, `Record`, `Event`), the preprocessor's file queries
that a record keeps (`InternalCpp.FileQuery`), with their JSON forms, and
the path helpers `InternalCpp.joinPath` and `InternalCpp.dirOf`, which the
kernel can evaluate (#355). `LeanCFrontend.Pinned`, which elaborates in a
pinned environment, and the built-in preprocessor
(`Preprocess/Internal/State.lean`) import this module, so these names are
unchanged.

This module imports only basic data: the target (and its assembler
dialect), the dialect, the profile, the `-D` and `-U` options, the JSON
values and SHA-256; not the syntax tree, the elaborator, the lexers or the
preprocessor. So a specification can name these types without the whole
frontend (`tests/LeanCFrontendTests/LightPinned.lean` checks the imports).
-/

namespace LeanCFrontend.InternalCpp

/-- A query the preprocessor answered about files, with its parameters and
its answer (`Host.onQuery`), so that a host can record the effective
queries as well as what it observed of the disk. -/
inductive FileQuery where
  /-- A search for the file `name` by `op` (`#include`, `#include_next`,
  `#import`, `#embed`, `__has_include`, `__has_include_next`, `__has_embed`
  or `#pragma GCC dependency`): an absolute name is looked for as it is;
  otherwise, with `quoted`, first in `dir` (the directory of the including
  file, with its final `/`; none for an angled name, and for
  `#include_next` and `__has_include_next` except in the main file, where
  they are `#include` and `__has_include`), then in the search list from its entry `start`
  (`includeCandidates`). `found` is the path of the first that exists. -/
  | find (op name : String) (quoted : Bool) (dir : Option String) (start : Nat)
      (found : Option String)
  /-- `__has_embed` or `#embed` (`op`) of the resource found at `path`, with
  its `limit` parameter; `supported`: whether `__has_embed` supports every
  parameter (none is read otherwise, and the answer is 0). `answer` is
  `__has_embed`'s value, or the number of bytes `#embed` gives; none when
  `#embed` cannot read the resource. -/
  | embed (op path : String) (limit : Option Nat) (supported : Bool) (answer : Option Nat)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- `__TIMESTAMP__` when the time is not known, as GCC writes it. -/
def unknownTimestamp : String := "\"??? ??? ?? ??:??:?? ????\""

/-- `dir/name`, as GCC spells it. -/
def joinPath (dir name : String) : String :=
  if dir.isEmpty then name else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

/-- The characters of `dirOf`: with `acc` the characters read so far and
`keep` those up to the last `/` among them, both reversed. Structural and
tail-recursive, so the kernel reduces it and it runs in constant stack. -/
def dirOfGo : List Char → List Char → List Char → List Char
  | [], _, keep => keep.reverse
  | c :: cs, acc, keep => dirOfGo cs (c :: acc) (if c == '/' then c :: acc else keep)

/-- The directory part of a path, with its final `/` (empty for none). It
is defined over the path's characters, not with `String.revFind?`, so that
`decide +kernel` evaluates it. -/
def dirOf (path : String) : String :=
  String.ofList (dirOfGo path.toList [] [])

end LeanCFrontend.InternalCpp

namespace LeanCFrontend.Pinned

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
  /-- `-fcommon` (`Env.fcommon`): external tentative definitions are common
  symbols. A setting of the elaboration, so part of the manifest's digest,
  which the record keeps. -/
  fcommon : Bool := false
  /-- `--empty-params-as-void` (`Env.emptyParamsAsVoid`): a call with
  arguments of a function whose definition has an empty identifier list is
  refused. A setting of the
  elaboration, so part of the manifest's digest, which the record keeps. -/
  emptyParamsAsVoid : Bool := false
  /-- The warning options (`Env.warnings`), in order, as on the command
  line: they decide which diagnostics are errors, so they are part of the
  manifest's digest, which the record keeps. -/
  warnings : Array WarningOption := #[]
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
    (if m.minimalMath then #[("minimalMath", .bool true)] else #[]) ++
    (if m.fcommon then #[("fcommon", .bool true)] else #[]) ++
    (if m.emptyParamsAsVoid then #[("emptyParamsAsVoid", .bool true)] else #[]) ++
    (if m.warnings.isEmpty then #[] else #[("warnings", .arr (m.warnings.map (.str ·.spelling)))]))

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
    "source", "date", "time", "timestamp", "elementwiseBuiltins", "minimalMath", "fcommon",
    "emptyParamsAsVoid", "warnings"] j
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
      minimalMath := (← bool? j "minimalMath").getD false,
      fcommon := (← bool? j "fcommon").getD false,
      emptyParamsAsVoid := (← bool? j "emptyParamsAsVoid").getD false,
      warnings := ← match j.get? "warnings" with
        | none => pure #[]
        | some (.arr ws) => ws.mapM fun
          | .str w => match WarningOption.parse? w with
            | some o => pure o
            | none => throw s!"'{w}' is not a warning option"
          | _ => throw "the elements of 'warnings' must be strings"
        | some _ => throw "member 'warnings' must be an array" }
  m.validate
  return m

def parse (s : String) : Except String Manifest := do ofJson (← Json.parse s)

end Manifest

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

end LeanCFrontend.Pinned
