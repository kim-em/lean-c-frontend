/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendEmbed.IncludeC
import LeanCFrontendEmbed.InlineC

/-!
# `lean-cfront-embed`

The commands around pinned environments (`docs/INTERFACE.md`, *Embedding C
in Lean*):

* `lean-cfront-embed update [--sysroot DIR] MANIFEST FILE...` elaborates each primary file
  (a path in the manifest's source root) in the pinned environment and
  writes its expected record (`MANIFEST`'s `.records` directory). It is the
  only thing that writes one.
* `lean-cfront-embed update-inline FILE.lean...` writes the expected
  records of the inline units (`inline_c`, #220) of each Lean file
  (`Embed.updateInline`: it runs `lake lean` on the file, whose inline
  units write their records).
* `lean-cfront-embed check [--sysroot DIR] MANIFEST...` replays every expected record of
  each manifest against the disk (every lookup, misses included, and the
  raw bytes of every file read, every query with its answer), those of
  its inline units too (`M.inline-records`), and prints
  one line, a SHA-256 over the manifests, their locators (#247), the records, what the replay
  observed and the paths it found that the pinned environment refuses. The lakefile
  pattern makes that line the trace of a target that the modules using
  `include_c` depend on, so a drift (a changed byte, a file added earlier
  in the search list) changes the trace and refuses the module's reuse,
  from the build directory or from Lake's artifact cache. A drift is also
  described on the standard error; the module's rebuild reports it.
  The line also has the digest of each manifest's predefined-macro set
  (#279), computed now, so a frontend that predefines otherwise changes
  it, and that of its feature-query table (#330, `Env.featureQueries`),
  so does a frontend that answers `__has_extension` and the like
  otherwise. With `--text`, `check` prints the text it hashes instead of its
  SHA-256.

* `lean-cfront-embed headers [--minimal-math] --out DIR` writes the files
  of the root `frontend` (`Pinned.frontendHeadersFor`, the bytes the pinned
  host serves, for a manifest with `"minimalMath": true` under
  `--minimal-math`) into `DIR`, which must not exist or be empty, and
  prints one line per file, its SHA-256, two spaces and its name (as
  `sha256sum` does), the
  digests a record's read events of `frontend/NAME` have (#248). A C
  compiler run with `-nostdinc` and `DIR` where the manifest's search list
  has `frontend` compiles exactly the headers the frontend elaborated.

* `lean-cfront-embed predefines MANIFEST` prints the predefined-macro set
  that every unit of the manifest elaborates under (#279,
  `Pinned.Manifest.predefines`): one `#define` line per macro, sorted by
  name, exactly as the built-in preprocessor has defined them at the first
  line of the main file, for the manifest's target, dialect, rejected
  features and `-D`/`-U` options, then an `#undef` line for each standard
  macro (or `-U` name) the set lacks. It fails, printing nothing, for a
  set that would not read back the same and for a malformed `-D`. Its
  SHA-256 is the `predefines` member of each record made with the
  manifest. It reads the manifest only (no roots are bound).

The toolchain roots are bound under `--sysroot`, the Lean toolchain's
directory: the lakefile passes Lake's (`getLeanSysroot`), the toolchain
that elaborates the modules. `check` needs it for a manifest with a
toolchain root; `update`, run by hand through `lake exe`, defaults to
`Lean.findSysroot` (`LEAN_SYSROOT`, which `lake exe` sets).
-/

open LeanCFrontend

def usage : String :=
  "usage: lean-cfront-embed update [--sysroot DIR] MANIFEST FILE...\n       lean-cfront-embed update-inline FILE.lean...\n       lean-cfront-embed check [--sysroot DIR] [--text] MANIFEST...\n       lean-cfront-embed headers [--minimal-math] --out DIR\n       lean-cfront-embed predefines MANIFEST"

def loadOrFail (m : String) (sysroot : Option String) : IO Pinned.Loaded := do
  match ← Pinned.load m sysroot with
  | .ok l => return l
  | .error e => throw (IO.userError e)

def update (sysroot : Option String) (manifest : String) (files : List String) : IO UInt32 := do
  let sysroot ← match sysroot with
    | some s => pure s
    | none => pure (← Lean.findSysroot).toString
  let l ← loadOrFail manifest (some sysroot)
  let mut status : UInt32 := 0
  for rel in files do
    match ← Pinned.run l rel with
    | .error e => IO.eprintln e; status := 1
    | .ok r =>
      if !r.errors.isEmpty then
        for e in r.errors do IO.eprintln s!"{r.file}: {e}"
        status := 1
      else if let (some e, .ok _) := (r.predefinesError, r.result) then
        IO.eprintln s!"{r.file}: the predefined macros of the manifest cannot be pinned: {e}"
        IO.eprintln s!"{r.file}: not pinned, so no record written"
        status := 1
      else match r.result with
        | .error ds =>
          for d in ds do IO.eprintln d.render
          IO.eprintln s!"{r.file}: not elaborated, so no record written"
          status := 1
        | .ok _ =>
          let p := Pinned.recordPath manifest rel
          if let some d := (System.FilePath.mk p).parent then IO.FS.createDirAll d
          IO.FS.writeFile p r.record.render
          IO.println s!"wrote {p}"
  return status

/-- The expected records of a manifest, by their primary files' relative
paths (with `inline`, of its inline units, by their logical names), sorted. -/
partial def recordsOf (manifest : String) (inline := false) : IO (Array String) := do
  let dir := if inline then Pinned.inlineRecordPath manifest "" else Pinned.recordPath manifest ""
  let dir := (dir.dropEnd ".json".length).toString
  if !(← System.FilePath.isDir dir) then return #[]
  let files ← System.FilePath.walkDir dir
  let rels := files.filterMap fun f =>
    let s := f.toString
    if s.endsWith ".json" then
      some ((s.drop (dir.length)).dropEnd ".json".length).toString
    else none
  return rels.qsort (· < ·)

/-- The manifest's locator, as `include_c` freezes it (`Included.manifestPath`)
for a Lean file of the manifest's own package: its real path relative to
that package's root, which no absolute path enters; `-` for none. -/
def locatorOf (m : String) : IO String := do
  match ← Embed.manifestLocator (Pinned.joinDisk (Pinned.dirName m) "_.lean") m with
  | .ok p => return p
  | .error _ => return "-"

def check (sysroot : Option String) (manifests : List String) (text := false) : IO UInt32 := do
  let mut acc : String := ""
  for m in manifests do
    let l ← loadOrFail m sysroot
    acc := acc ++ s!"manifest {m} {Sha256.hexDigest (← IO.FS.readBinFile m)}\n"
    -- The locator that `include_c` freezes (#247): retargeting a symbolic
    -- link above the manifest to an identical copy changes it, and so the
    -- line, and so the modules' traces.
    acc := acc ++ s!"locator {← locatorOf m}\n"
    -- The predefined macros (#279), which a new frontend may change
    -- without a change to the manifest.
    let pre := l.manifest.predefinesDigest.toOption
    acc := acc ++ s!"predefines {pre.getD "-"}\n"
    -- The feature queries (#330), which are not macros.
    let qs := l.manifest.env.featureQueriesDigest
    acc := acc ++ s!"queries {qs}\n"
    let recs := (← recordsOf m).map (fun rel => (Pinned.recordPath m rel, "record", rel)) ++
      (← recordsOf m (inline := true)).map fun f => (Pinned.inlineRecordPath m f, "inline-record", f)
    for (p, kind, rel) in recs do
      let bytes ← IO.FS.readBinFile p
      acc := acc ++ s!"{kind} {rel} {Sha256.hexDigest bytes}\n"
      let r ← match Pinned.Record.parse (String.fromUTF8! bytes) with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"{p}: {e}")
      if r.manifest != l.manifest.digest then
        IO.eprintln s!"{p}: the manifest differs from the one the expected record was made with"
      if let some h := r.predefines then
        if pre != some h then IO.eprintln s!"{p}: {Pinned.Record.predefinesChange h pre}"
      -- A record written before #330 was made with the table of then.
      if let some h := r.queriesOf (some l.manifest.env.legacyFeatureQueriesDigest) then
        if qs != h then
          IO.eprintln s!"{p}: {Pinned.Record.queriesChange h (some qs)}"
          acc := acc ++ s!"drift queries {h}\n"
      for e in r.events do
        let (now, errs) ← Pinned.observe l e
        -- A path the pinned environment now refuses changes the line too.
        for err in errs do
          IO.eprintln s!"{p}: {e.path}: {err}"
          acc := acc ++ s!"error {err}\n"
        if now != e then IO.eprintln s!"{p}: {e.change now}"
        acc := acc ++ (now.toJson.render) ++ "\n"
  if text then IO.print acc else IO.println (Sha256.hexDigest acc.toUTF8)
  return 0

/-- `predefines MANIFEST`: the manifest's predefined-macro set. -/
def predefines (manifest : String) : IO UInt32 := do
  let m ← match Pinned.Manifest.parse (← IO.FS.readFile manifest) with
    | .ok m => pure m
    | .error e => IO.eprintln s!"lean-cfront-embed: {manifest}: {e}"; return 1
  match m.predefines with
  | .ok s => IO.print s; return 0
  | .error e => IO.eprintln s!"lean-cfront-embed: {e}"; return 1

def headers (dir : String) (minimal : Bool := false) : IO UInt32 := do
  match ← Pinned.writeFrontendHeaders dir minimal with
  | .error e => IO.eprintln s!"lean-cfront-embed: {e}"; return 1
  | .ok fs =>
    for (n, h) in fs do IO.println s!"{h}  {n}"
    return 0

def main (args : List String) : IO UInt32 := do
  try
    let (sysroot, rest) := match args with
      | c :: "--sysroot" :: d :: rest => (some d, c :: rest)
      | _ => (none, args)
    match rest with
    | "update" :: m :: files@(_ :: _) => update sysroot m files
    | "check" :: "--text" :: ms@(_ :: _) => check sysroot ms (text := true)
    | "check" :: ms@(_ :: _) => check sysroot ms
    | "update-inline" :: fs@(_ :: _) =>
      if sysroot.isSome then do IO.eprintln usage; return 2
      Embed.updateInline fs
    | ["headers", "--out", d] =>
      if sysroot.isSome then do IO.eprintln usage; return 2
      headers d
    | ["headers", "--minimal-math", "--out", d] =>
      if sysroot.isSome then do IO.eprintln usage; return 2
      headers d (minimal := true)
    | ["predefines", m] =>
      if sysroot.isSome then do IO.eprintln usage; return 2
      predefines m
    | _ => IO.eprintln usage; return 2
  catch e =>
    IO.eprintln s!"lean-cfront-embed: {e}"
    return 1
