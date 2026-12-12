/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend

/-!
# Robustness fuzzing of the lexer and parser

`lake exe fuzz [--std STD] [--seed N] [--count N] [--time-limit MS] FILE...`
`lake exe fuzz --time-limit MS --check-deadline` (self-test: a case that
never finishes must fail at the deadline)

Everything runs in the dialect `--std` (default `gnu17`), which must be
the dialect the files were written and preprocessed for.

Two sources of inputs:

* **grammar-based generation**: random programs from a small C grammar,
  with a fraction of the productions corrupted, so most inputs are
  ill-formed;
* **token-level mutation** of each preprocessed `FILE`: random deletions,
  duplications and swaps of tokens.

For every input the lexer and parser, and the round trip of a clean parse,
must finish within the time limit, which is enforced: one watchdog thread
checks the running case, and a case still running at the deadline fails the
run at once (the process exits with status 1). Every diagnostic must carry
a valid source location, and an input that parses without diagnostics must
pass the parser-level round trip. Run with `LEAN_ABORT_ON_PANIC=1` so that
a panic is a crash. The run ends by reporting the number of threads the
process has, which must stay small.
-/

namespace LeanCFrontendTests.Fuzz
open LeanCFrontend LeanCFrontend.Syntax

/-- A small deterministic generator (a 64-bit LCG). -/
structure Rng where
  state : UInt64

def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.state * 6364136223846793005 + 1442695040888963407
  ({ state := s }, (s >>> 33).toNat)

abbrev G := StateM Rng

def rand (n : Nat) : G Nat := do
  let (r, v) := (← get).next
  set r
  return if n == 0 then 0 else v % n

def pick (xs : Array String) : G String := do
  return xs[← rand xs.size]!

def chance (pct : Nat) : G Bool := return (← rand 100) < pct

def idents : Array String := #["a", "b", "x", "T", "S", "f", "main", "n", "p"]
def binops : Array String := #["+", "-", "*", "/", "%", "<<", ">>", "<", "<=", "==", "!=",
  "&", "|", "^", "&&", "||", "=", "+=", ",", "?", ":"]
def types : Array String := #["int", "char", "unsigned long", "double", "struct S", "T",
  "const int *", "void", "_Bool", "enum E", "union U", "long long", "float"]
def junk : Array String := #["(", ")", "{", "}", "[", "]", ";", ",", "int", "if", "else",
  "struct", "typedef", "*", "=", "0", "\"s\"", "'c'", "...", "->", ".", "#", "@", "\\",
  "__attribute__", "((", "))", "case", "default", ":", "_Generic", "sizeof", "(int)"]

partial def genExpr (d : Nat) : G String := do
  if (← chance 3) then return ← pick junk
  if d == 0 then
    match ← rand 4 with
    | 0 => return toString (← rand 1000)
    | 1 => return "'" ++ (← pick #["a", "\\n", "\\0", "\\x41"]) ++ "'"
    | 2 => return "\"str\""
    | _ => return ← pick idents
  match ← rand 10 with
  | 0 => return (← genExpr (d - 1)) ++ " " ++ (← pick binops) ++ " " ++ (← genExpr (d - 1))
  | 1 => return "(" ++ (← genExpr (d - 1)) ++ ")"
  | 2 => return (← pick idents) ++ "(" ++ (← genExpr (d - 1)) ++ ", " ++ (← genExpr (d - 1)) ++ ")"
  | 3 => return "(" ++ (← pick types) ++ ")" ++ (← genExpr (d - 1))
  | 4 => return "sizeof(" ++ (← pick types) ++ ")"
  | 5 => return (← genExpr (d - 1)) ++ "[" ++ (← genExpr (d - 1)) ++ "]"
  | 6 => return (← pick #["-", "!", "~", "*", "&", "++"]) ++ (← genExpr (d - 1))
  | 7 => return (← genExpr (d - 1)) ++ " ? " ++ (← genExpr (d - 1)) ++ " : " ++ (← genExpr (d - 1))
  | 8 => return "(" ++ (← pick types) ++ "){" ++ (← genExpr (d - 1)) ++ "}"
  | _ => return (← genExpr (d - 1)) ++ (← pick #[".x", "->y", "++", "--"])

partial def genStmt (d : Nat) : G String := do
  if (← chance 3) then return ← pick junk
  if d == 0 then return (← genExpr 1) ++ ";"
  match ← rand 9 with
  | 0 =>
    let els ← if (← chance 50) then pure (" else " ++ (← genStmt (d - 1))) else pure ""
    return "if (" ++ (← genExpr 2) ++ ") " ++ (← genStmt (d - 1)) ++ els
  | 1 => return "while (" ++ (← genExpr 2) ++ ") " ++ (← genStmt (d - 1))
  | 2 => return "for (" ++ (← pick types) ++ " i = 0; i < " ++ (← genExpr 1) ++ "; i++) " ++ (← genStmt (d - 1))
  | 3 => return "{ " ++ (← genStmt (d - 1)) ++ " " ++ (← genStmt (d - 1)) ++ " }"
  | 4 => return "switch (" ++ (← genExpr 1) ++ ") { case 1: " ++ (← genStmt (d - 1)) ++ " default: break; }"
  | 5 => return (← pick types) ++ " " ++ (← pick idents) ++ " = " ++ (← genExpr 2) ++ ";"
  | 6 => return "return " ++ (← genExpr 2) ++ ";"
  | 7 => return (← pick idents) ++ ": " ++ (← genStmt (d - 1))
  | _ => return (← genExpr 3) ++ ";"

partial def genDecl : G String := do
  match ← rand 7 with
  | 0 => return "typedef " ++ (← pick types) ++ " " ++ (← pick idents) ++ ";"
  | 1 => return "struct S { " ++ (← pick types) ++ " x; " ++ (← pick types) ++ " y : 3; };"
  | 2 => return "enum E { A, B = " ++ (← genExpr 1) ++ " };"
  | 3 => return (← pick types) ++ " " ++ (← pick idents) ++ "(" ++ (← pick types) ++ " n) { " ++
      (← genStmt 3) ++ " " ++ (← genStmt 3) ++ " }"
  | 4 => return (← pick types) ++ " *" ++ (← pick idents) ++ "[" ++ (← genExpr 1) ++ "] = { " ++
      (← genExpr 2) ++ " };"
  | 5 => return "int " ++ (← pick idents) ++ " __attribute__((aligned(" ++ (← genExpr 1) ++ ")));"
  | _ => return (← pick junk) ++ " " ++ (← pick junk)

def genProgram : G String := do
  let n := 1 + (← rand 8)
  let mut out := "# 1 \"<generated>\"\n"
  for _ in [0:n] do out := out ++ (← genDecl) ++ "\n"
  return out

/-- Print tokens back as text, one space apart. -/
def tokensText (ts : Array Token) : String :=
  " ".intercalate (ts.toList.filterMap fun t =>
    match t.kind with
    | .eof => none
    | .pragma p => some ("\n#pragma " ++ p ++ "\n")
    | k => some (Print.tokKind k))

def mutate (ts : Array Token) : G (Array Token) := do
  let mut ts := ts.filter (·.kind != .eof)
  let edits := 1 + (← rand 4)
  for _ in [0:edits] do
    if ts.isEmpty then break
    let i ← rand ts.size
    match ← rand 3 with
    | 0 => ts := ts.eraseIdx! i
    | 1 => ts := ts.insertIdx! i ts[i]!
    | _ =>
      let j ← rand ts.size
      let a := ts[i]!; let b := ts[j]!
      ts := (ts.set! i b).set! j a
  return ts

/-- The checks on one input, without the deadline; returns a failure
message, or whether it parsed cleanly. -/
def checkInputBody (d : Dialect) (label text : String) : IO (Except String Bool) := do
  let (tu, ds) := parseText d label text
  for diag in ds do
    match diag.range with
    | none => return .error s!"{label}: diagnostic without a location: {diag.render}"
    | some r =>
      if r.start.line == 0 || r.start.col == 0 || r.start.file.isEmpty then
        return .error s!"{label}: invalid location in {diag.render}"
  if ds.isEmpty then
    if let some msg := checkRoundTrip d tu then
      return .error s!"{label}: round trip failed: {msg}"
    -- Elaborate too: no panics, a time limit, and valid locations.
    let t2 ← IO.monoMsNow
    let (p, eds) := Elab.elaborate { dialect := d } {} tu
    let m := p.globals.size + p.functions.size + eds.size
    let t3 ← IO.monoMsNow
    if t3 - t2 > limitMs then
      return .error s!"{label}: elaboration took {t3 - t2} ms (limit {limitMs} ms, {m} items)"
    for diag in eds do
      match diag.range with
      | none => return .error s!"{label}: elaborator diagnostic without a location: {diag.render}"
      | some r =>
        if r.start.line == 0 || r.start.col == 0 || r.start.file.isEmpty then
          return .error s!"{label}: invalid location in {diag.render}"
  return .ok ds.isEmpty

/-- The case being run, for the watchdog: its label and start time (ms),
or `none` between cases. -/
abbrev Running := IO.Ref (Option (String × Nat))

/-- Start the watchdog: a single thread that, every few milliseconds, checks
whether the running case has passed its deadline of `limitMs`. A case cannot
be interrupted (it is pure code), so the watchdog reports it and exits the
process with status 1. It stops when `stop` is set. -/
def startWatchdog (limitMs : Nat) (stop : IO.Ref Bool) : IO Running := do
  let running ← IO.mkRef none
  let rec loop (fuel : Nat) : IO Unit := do
    match fuel with
    | 0 => return
    | fuel + 1 =>
      if ← stop.get then return
      if let some (label, t0) ← running.get then
        if (← IO.monoMsNow) - t0 > limitMs then
          IO.eprintln s!"FAIL {label}: still running at the deadline ({limitMs} ms); stopping"
          IO.Process.exit 1
      IO.sleep 10
      loop fuel
  -- The fuel outlasts any run (more than ten years of 10 ms steps).
  let _ ← IO.asTask (loop (2 ^ 40)) (prio := .dedicated)
  return running

/-- Run `body` under the watchdog with a deadline of `limitMs`; a case that
finishes after the deadline (before the watchdog saw it) also fails. -/
def withDeadline (running : Running) (label : String) (limitMs : Nat)
    (body : IO (Except String Bool)) : IO (Except String Bool) := do
  let t0 ← IO.monoMsNow
  running.set (some (label, t0))
  let r ← try body catch e => pure (.error s!"{label}: exception: {e}")
  running.set none
  let t1 ← IO.monoMsNow
  if t1 - t0 > limitMs then
    return .error s!"{label}: took {t1 - t0} ms (limit {limitMs} ms)"
  return r

/-- The number of threads of this process (Linux). -/
def threadCount : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  for line in status.splitOn "\n" do
    if line.startsWith "Threads:" then
      return (String.ofList (line.toList.filter Char.isDigit)).toNat!
  return 0

/-- Check one input within the deadline; returns a failure message, or
whether it parsed cleanly. -/
def checkInput (running : Running) (d : Dialect) (label text : String) (limitMs : Nat) :
    IO (Except String Bool) :=
  withDeadline running label limitMs (checkInputBody d label text)

/-- A case that never finishes, for the deadline self-test. -/
partial def spin (n : Nat) : IO Nat := do
  if n == 0 then return 0  -- never: `n` only grows
  spin (n + 1)

def main (args : List String) : IO UInt32 := do
  if args.contains "--check-deadline" then
    let rec limitOf : List String → Nat
      | "--time-limit" :: v :: _ => v.toNat!
      | _ :: rest => limitOf rest
      | [] => 1000
    let running ← startWatchdog (limitOf args) (← IO.mkRef false)
    let _ ← withDeadline running "deadline-self-test" (limitOf args) do
      let _ ← spin 1
      return .ok true
    IO.eprintln "FAIL deadline-self-test: a nonterminating case finished"
    return 2
  let rec parseOpts : List String → Nat × Nat × Nat × List String → Nat × Nat × Nat × List String
    | "--seed" :: v :: rest, (_, c, l, fs) => parseOpts rest (v.toNat!, c, l, fs)
    | "--count" :: v :: rest, (s, _, l, fs) => parseOpts rest (s, v.toNat!, l, fs)
    | "--time-limit" :: v :: rest, (s, c, _, fs) => parseOpts rest (s, c, v.toNat!, fs)
    | "--std" :: _ :: rest, acc => parseOpts rest acc
    | f :: rest, (s, c, l, fs) => parseOpts rest (s, c, l, fs ++ [f])
    | [], acc => acc
  let (seed, count, limit, files) := parseOpts args (1, 200, 5000, [])
  let rec stdOf : List String → Option String
    | "--std" :: v :: _ => some v
    | _ :: rest => stdOf rest
    | [] => none
  let d ← match stdOf args with
    | none => pure Dialect.default
    | some v => match Dialect.parse? v with
      | some d => pure d
      | none => IO.eprintln s!"fuzz: unknown dialect '{v}'"; return 2
  let stop ← IO.mkRef false
  let running ← startWatchdog limit stop
  let mut rng : Rng := { state := seed.toUInt64 }
  let mut failures := 0
  let mut inputs := 0
  let mut cleanCount := 0
  -- Grammar-based generation.
  for i in [0:count] do
    let (text, r) := genProgram.run rng
    rng := r
    inputs := inputs + 1
    match ← checkInput running d s!"generated-{seed}-{i}" text limit with
    | .error m =>
      failures := failures + 1
      IO.eprintln s!"FAIL {m}\n--- input ---\n{text}"
    | .ok clean => if clean then cleanCount := cleanCount + 1
  -- Token-level mutation of each file.
  for f in files do
    let text ← IO.FS.readFile f
    let (toks, _) := lex d f text
    for i in [0:count / 4 + 1] do
      let (ts, r) := (mutate toks).run rng
      rng := r
      inputs := inputs + 1
      match ← checkInput running d s!"{f}-mutant-{i}" (tokensText ts) limit with
      | .error m =>
        failures := failures + 1
        IO.eprintln s!"FAIL {m}"
      | .ok clean => if clean then cleanCount := cleanCount + 1
  let threads ← threadCount
  stop.set true
  IO.println s!"fuzz [{d.name}]: {inputs} inputs from {files.length} files ({cleanCount} parsed cleanly and were round-tripped), {failures} failures (seed {seed}); {threads} threads"
  return if failures == 0 then 0 else 1

end LeanCFrontendTests.Fuzz

def main (args : List String) : IO UInt32 := LeanCFrontendTests.Fuzz.main args
