/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Frontend
import LeanCFrontend.Elab.Dump
import LeanCFrontend.Check.Checker
import LeanCFrontend.Emit.C
import LeanCFrontend.Ast.Json
import LeanCFrontend.Ast.EraseEnums
import LeanCFrontend.TypedSource.Json
import LeanCFrontend.TypedSource.Coverage
import LeanCFrontend.Emit.Normal
import LeanCFrontend.Link
import LeanCFrontend.Syntax.RoundTrip
import LeanCFrontend.Reconstruct
import LeanCFrontend.Util.Str
import LeanCFrontend.Interp.ConstFold

/-!
# Command-line interface

`lean-cfront [options] file.c`. The exit status is 0 on success and 1 on
errors (including usage errors).
-/

namespace LeanCFrontend.Cli

inductive Emit where
  | json
  | c
  | summary
  /-- The syntax tree printed as C (a debugging aid). -/
  | parse
  /-- Check the parser-level round trip (a test aid). -/
  | parseRoundTrip
  /-- The reconstruction test of PLAN.md, *Source fidelity* (a test aid). -/
  | reconstruct
  /-- Check that decoding the JSON encoding gives back the program (a test
  aid). -/
  | jsonRoundTrip
  /-- The typed source tree's JSON encoding (PLAN.md, *Staged
  elaboration*). -/
  | typedJson
  /-- Check that decoding the typed source tree's JSON encoding gives back
  the tree (a test aid). -/
  | typedJsonRoundTrip
  /-- Check that the typed source tree keeps every construct of the syntax
  tree as written, with its span (`TypedSource.Coverage`, a test aid). -/
  | typedCoverage
  /-- The composite and enum tables, for the layout cross-checks. -/
  | layout
  /-- The static data of every defined object, for the static-data
  cross-check. -/
  | data
  /-- Run the program in the interpreter (`docs/INTERP.md`). -/
  | run
  /-- The constant-folding property test on the program (a test aid). -/
  | constfoldCheck
  /-- Check that every function's typed body declares the automatic
  objects typing made (`Options.checkLocals`, a test aid). -/
  | localsCheck
  /-- The declarations, tables and static data, normalised for comparing a
  program with the elaboration of its `--emit=c` output (a test aid). -/
  | decls
  deriving DecidableEq, Repr, Inhabited

inductive DiagFormat where
  | text
  | json
  deriving DecidableEq, Repr, Inhabited

/-- What the command line asks for. -/
inductive Action where
  | run
  | preprocess
  | printCppCommand
  | printCppEnv
  /-- Read an encoded program (`--decode-json`). -/
  | decodeJson
  | help
  | version
  /-- Print the frontend's capabilities (`frontendCapabilities`), one per
  line (`--capabilities`). -/
  | capabilities
  /-- Print the supported GCC warning names, each with the diagnostics it
  controls (`warningNamesText`, `--warning-names`). -/
  | warningNames
  deriving DecidableEq, Repr, Inhabited

structure Config where
  opts : Options := {}
  action : Action := .run
  emit : Emit := .summary
  diagFormat : DiagFormat := .text
  output : Option String := none
  noCheck : Bool := false
  /-- `--erase-enums`: replace each complete enumerated type by its
  compatible integer type (`Ast.Program.eraseEnums`) before writing the
  program (`--emit=json`, `--emit=data`), checking its round trip
  (`--emit=json-roundtrip`) or running it (`--run`). -/
  eraseEnums : Bool := false
  /-- Report the time of each phase on standard error. -/
  timePhases : Bool := false
  /-- Run the calibration workload of this size (a test aid). -/
  calibrate : Option Nat := none
  files : Array String := #[]
  /-- Interpreter options (`--run`). -/
  interp : Interp.Config := {}
  /-- `-mlong-double-64`: the target's variant with a binary64 `long
  double` (`Target.withLongDouble64`), applied after the whole command line
  is read, whatever the order of `--target=` and this option. -/
  longDouble64 : Bool := false

instance : Inhabited Config := ⟨{}⟩

def usage : String :=
"usage: lean-cfront [options] file.c   ('-' reads standard input)

options:
  -I DIR, -D NAME[=VALUE], -U NAME, -include FILE
                          preprocessor options, as for cc
  -E                      preprocess only: write the preprocessed text
  -std=STD                c11, c17, c23, gnu11, gnu17 (default) or gnu23
  --target=TARGET         x86_64-linux (default), aarch64-linux or
                          x86_64-linux-ldbl64
  -mlong-double-64        long double is binary64, 8 bytes with 8-byte alignment,
                          as with GCC's -mlong-double-64 (x86-64 only: the
                          target x86_64-linux-ldbl64)
  --cpp=internal|external choose the preprocessor (default internal)
  --cc=CC                 the host compiler, probed for the search list and
                          run by --cpp=external (default cc)
  --max-preprocessed-size=BYTES
                          the largest preprocessed text accepted (default 64 MiB)
  --emit=json|c|summary   what to write (default summary)
  --emit=json-roundtrip   check that the JSON encoding decodes to the same program
                          (both JSON outputs: with several files, their
                          translation units linked, as for --run)
  --emit=typed-json       the typed source tree (before lowering), as JSON
  --emit=typed-json-roundtrip
                          check that its JSON encoding decodes to the same tree
  --emit=typed-coverage   check that the typed source tree keeps every construct
                          as written, with its span (testing aid)
  --emit=locals-check     check that each typed body declares the automatic objects
                          typing made (testing aid)
  --decode-json           read FILE as an encoded program (--emit=json output),
                          check its round trip and write it (summary or json)
  --emit=parse            the syntax tree, printed as C (debugging aid)
  --emit=parse-roundtrip  check the parser-level round trip (testing aid)
  --emit=reconstruct      check the nodes' source text and re-parse it (testing aid)
                          The parse emits check syntax only: rules applied
                          during elaboration, such as the rejection of
                          asm goto, are not checked.
  --emit=layout           the composite and enum tables (for cross-checks)
  --emit=data             the static data of every defined object (for cross-checks)
  --emit=decls            the declarations, tables and static data, normalised
                          for the --emit=c round trip (testing aid)
  --time-phases           report the time of each phase on standard error
  --run, --emit=run       run the program in the interpreter and print the
                          set of permitted observations (docs/INTERP.md);
                          with several files, their translation units linked
  --fuel N                interpreter step budget per run (default 20000000)
  --seed N                one run, with unspecified orders chosen from seed N
                          (default: explore every order, up to --max-runs)
  --max-runs N            exploration bound (default 64)
  --max-depth N           deepest call nesting (default 100000)
  -o FILE                 write the output to FILE (- for standard output)
  --diagnostics=text|json diagnostic format (default text)
  -fpermissive            downgrade seven common errors to warnings
  -fcommon, -fno-common   external tentative definitions are common symbols, as
                          GCC's -fcommon makes them (default -fno-common;
                          docs/INTERFACE.md, Tentative definitions)
  --empty-params-as-void  refuse a call with arguments of a function defined with
                          an empty identifier list, void f() { ... }, as C23's
                          (void) would; the definition's type is unchanged
                          (docs/INTERFACE.md, Empty parameter lists)
  --no-check              do not run the checker on the output
  --erase-enums           with --emit=json, --emit=json-roundtrip, --emit=data or
                          --run: replace each complete enumerated type by its
                          compatible integer type, and check the result
                          (docs/AST.md, Erasing enumerated types)
  -w                      suppress warnings
  -Werror=NAME, -Wno-error=NAME, -WNAME, -Wno-NAME
                          GCC's warning options, in order, for the names
                          --warning-names lists; GCC's other names are refused
                          where they could change the result, a name GCC does
                          not know is an error, and -Werror and -pedantic-errors
                          are refused (docs/INTERFACE.md, Warning options)
  --reject=CLASS,...      the elaboration profile: reject these feature classes
                          (stmt-expr, switch, vla, atomics, thread-local, complex,
                          int128, long-double, bitint, memcpy, annex-f,
                          nested-tag-body, array-self-init, alloca, alignof-expr,
                          or all)
                          with profile.CLASS errors, and set their macros
                          (docs/INTERFACE.md, Elaboration profiles)
  --elementwise-builtins  accept Clang's __builtin_elementwise_{minimum,maximum,
                          minimumnum,maximumnum} on float and double, and say so
                          through __has_builtin (docs/AST.md, Builtins)
  --minimal-math          the minimal <math.h>: isnan and signbit only, on
                          functions that test the bits, with no pragma and no
                          builtin; glibc's definitions of the other macros
                          (docs/PREPROCESSING.md, The frontend's headers)
  --print-cpp-command     print the external preprocessor command and exit
  --print-cpp-env         print the probed preprocessing environment and exit
  --capabilities          print the frontend's capabilities, one per line, and exit
  --warning-names         print the supported GCC warning names, one per line, each
                          followed by the diagnostics it controls, and exit
  --version, --help
"

/-- The target of `-mlong-double-64` (`Config.longDouble64`) for the target
`t` of the command line: `Target.x86_64_linux_ldbl64` for x86-64 Linux (or
itself); an error for AArch64, whose GCC does not accept the option. -/
def longDouble64Target (t : Target) : Except String Target :=
  if t.sameFacts Target.x86_64_linux || t.sameFacts Target.x86_64_linux_ldbl64 then
    .ok Target.x86_64_linux_ldbl64
  else .error s!"-mlong-double-64 is not supported for the target '{t.name}' (only for x86_64-linux)"

/-- The note of a usage error about the command line's syntax. -/
def usageNote : DiagNote := { message := "run 'lean-cfront --help' for usage" }

/-- A command-line usage error (docs/INTERFACE.md, *Diagnostics*): an error
with no range, its identifier one of `cli.unknown-option`,
`cli.missing-argument`, `cli.bad-value`, `cli.conflict`, `cli.input-count`
and `cli.output-is-input`, written in the format `--diagnostics=` selects
like any other diagnostic, the exit status 1 in either. With `help`, the
note `usageNote`. -/
def usageError (id msg : String) (help : Bool := true) : Diagnostic :=
  { Diagnostic.error id msg with notes := if help then [usageNote] else [] }

/-- The options that take the next argument as their value (`parseArgs`'s
`needArg`). -/
def argOptions : List String :=
  ["-I", "-D", "-U", "-include", "-o", "--fuel", "--seed", "--max-runs", "--max-depth"]

/-- The diagnostic format a command line selects, read without parsing the
rest of it, for an error `parseArgs` reports before it reaches a later
`--diagnostics=json` (`--bogus --diagnostics=json`): the last
`--diagnostics=text` or `--diagnostics=json` that is not the value of an
option (`-o --diagnostics=json` names a file), as `parseArgs` reads them. -/
def diagFormatOf : List String → DiagFormat → DiagFormat
  | [], f => f
  | a :: rest, f =>
    if argOptions.contains a then
      match rest with
      | _ :: rest' => diagFormatOf rest' f
      | [] => f
    else if a == "--diagnostics=json" then diagFormatOf rest .json
    else if a == "--diagnostics=text" then diagFormatOf rest .text
    else diagFormatOf rest f

/-- Parse the command line. A usage error is the diagnostic to report
(`usageError`). -/
partial def parseArgs (args : List String) (cfg : Config := {}) : Except Diagnostic Config :=
  let withOpts (f : Options → Options) : Config := { cfg with opts := f cfg.opts }
  let bad (id msg : String) : Except Diagnostic Config := .error (usageError id msg)
  match args with
  | [] =>
    if cfg.longDouble64 then
      match longDouble64Target cfg.opts.target with
      | .ok t => .ok { cfg with opts := { cfg.opts with target := t } }
      | .error e => bad "cli.conflict" e
    else .ok cfg
  | a :: rest =>
    let needArg (k : String → Except Diagnostic Config) : Except Diagnostic Config :=
      match rest with
      | v :: rest' => do parseArgs rest' (← k v)
      | [] => bad "cli.missing-argument" s!"option '{a}' needs an argument"
    let value (pre : String) : String := (Str.drop a pre.length)
    if a == "--help" || a == "-h" then parseArgs rest { cfg with action := .help }
    else if a == "--version" then parseArgs rest { cfg with action := .version }
    else if a == "--capabilities" then parseArgs rest { cfg with action := .capabilities }
    else if a == "--warning-names" then parseArgs rest { cfg with action := .warningNames }
    else if a == "-E" then parseArgs rest { cfg with action := .preprocess }
    else if a == "--print-cpp-command" then parseArgs rest { cfg with action := .printCppCommand }
    else if a == "--print-cpp-env" then parseArgs rest { cfg with action := .printCppEnv }
    else if a == "-I" then needArg fun v => .ok (withOpts fun o =>
      { o with includeDirs := o.includeDirs.push v })
    else if a.startsWith "-I" then parseArgs rest (withOpts fun o =>
      { o with includeDirs := o.includeDirs.push (value "-I") })
    else if a == "-D" then needArg fun v => .ok (withOpts fun o =>
      { o with macros := o.macros.push (.define v) })
    else if a.startsWith "-D" then parseArgs rest (withOpts fun o =>
      { o with macros := o.macros.push (.define (value "-D")) })
    else if a == "-U" then needArg fun v => .ok (withOpts fun o =>
      { o with macros := o.macros.push (.undef v) })
    else if a.startsWith "-U" then parseArgs rest (withOpts fun o =>
      { o with macros := o.macros.push (.undef (value "-U")) })
    else if a == "-include" then needArg fun v => .ok (withOpts fun o =>
      { o with preIncludes := o.preIncludes.push v })
    else if a == "-o" then needArg fun v => .ok { cfg with output := some v }
    else if a.startsWith "-std=" then
      match Dialect.parse? (value "-std=") with
      | some d => parseArgs rest (withOpts fun o => { o with dialect := d })
      | none => bad "cli.bad-value" s!"unknown dialect '{value "-std="}'"
    else if a.startsWith "--target=" then
      match Target.byName? (value "--target=") with
      | some t => parseArgs rest (withOpts fun o => { o with target := t })
      | none => bad "cli.bad-value" s!"unknown target '{value "--target="}'"
    else if a == "-mlong-double-64" then parseArgs rest { cfg with longDouble64 := true }
    else if a == "--cpp=external" then parseArgs rest (withOpts fun o => { o with cpp := .external })
    else if a == "--cpp=internal" then parseArgs rest (withOpts fun o => { o with cpp := .internal })
    else if a.startsWith "--max-preprocessed-size=" then
      match (value "--max-preprocessed-size=").toNat? with
      | some n => parseArgs rest (withOpts fun o => { o with maxPreprocessedBytes := n })
      | none => bad "cli.bad-value" s!"invalid size '{value "--max-preprocessed-size="}'"
    else if a.startsWith "--cc=" then parseArgs rest (withOpts fun o => { o with hostCC := value "--cc=" })
    else if a == "--emit=json" then parseArgs rest { cfg with emit := .json }
    else if a == "--emit=json-roundtrip" then parseArgs rest { cfg with emit := .jsonRoundTrip }
    else if a == "--emit=typed-json" then parseArgs rest { cfg with emit := .typedJson }
    else if a == "--emit=typed-json-roundtrip" then parseArgs rest { cfg with emit := .typedJsonRoundTrip }
    else if a == "--emit=typed-coverage" then parseArgs rest { cfg with emit := .typedCoverage }
    else if a == "--decode-json" then parseArgs rest { cfg with action := .decodeJson }
    else if a == "--emit=c" then parseArgs rest { cfg with emit := .c }
    else if a == "--emit=summary" then parseArgs rest { cfg with emit := .summary }
    else if a == "--emit=parse" then parseArgs rest { cfg with emit := .parse }
    else if a == "--emit=parse-roundtrip" then parseArgs rest { cfg with emit := .parseRoundTrip }
    else if a == "--emit=reconstruct" then parseArgs rest { cfg with emit := .reconstruct }
    else if a == "--emit=layout" then parseArgs rest { cfg with emit := .layout }
    else if a == "--emit=data" then parseArgs rest { cfg with emit := .data }
    else if a == "--emit=run" || a == "--run" then parseArgs rest { cfg with emit := .run }
    else if a == "--emit=constfold-check" then parseArgs rest { cfg with emit := .constfoldCheck }
    else if a == "--emit=locals-check" then parseArgs rest { cfg with emit := .localsCheck }
    else if a == "--fuel" || a == "--seed" || a == "--max-runs" || a == "--max-depth" then
      needArg fun v => match v.toNat? with
        | none => bad "cli.bad-value" s!"option '{a}' needs a number"
        | some n =>
          let i := cfg.interp
          .ok { cfg with interp :=
            if a == "--fuel" then { i with fuel := n }
            else if a == "--seed" then { i with seed := some n }
            else if a == "--max-runs" then { i with maxRuns := n }
            else { i with maxDepth := n } }
    else if a == "--emit=decls" then parseArgs rest { cfg with emit := .decls }
    else if a == "--diagnostics=text" then parseArgs rest { cfg with diagFormat := .text }
    else if a == "--diagnostics=json" then parseArgs rest { cfg with diagFormat := .json }
    else if a == "-fpermissive" then parseArgs rest (withOpts fun o => { o with permissive := true })
    else if a == "-fcommon" then parseArgs rest (withOpts fun o => { o with fcommon := true })
    else if a == "-fno-common" then parseArgs rest (withOpts fun o => { o with fcommon := false })
    else if a == "--empty-params-as-void" then
      parseArgs rest (withOpts fun o => { o with emptyParamsAsVoid := true })
    else if a == "--no-check" then parseArgs rest { cfg with noCheck := true }
    else if a == "--erase-enums" then parseArgs rest { cfg with eraseEnums := true }
    else if a == "--time-phases" then parseArgs rest { cfg with timePhases := true }
    else if a.startsWith "--calibrate=" then
      match (value "--calibrate=").toNat? with
      | some n => parseArgs rest { cfg with calibrate := some n }
      | none => bad "cli.bad-value" s!"invalid calibration size in '{a}'"
    else if a == "-w" then parseArgs rest (withOpts fun o => { o with noWarnings := true })
    -- Checked before any input is read (`main`, `WarningOption.refusal`).
    else if let some w := WarningOption.parse? a then
      parseArgs rest (withOpts fun o => { o with warnings := o.warnings.push w })
    else if a == "--elementwise-builtins" then
      parseArgs rest (withOpts fun o => { o with elementwiseBuiltins := true })
    else if a == "--minimal-math" then
      parseArgs rest (withOpts fun o => { o with minimalMath := true })
    else if a.startsWith "--reject=" then
      match Profile.parseNames (value "--reject=") with
      | .ok fs => parseArgs rest (withOpts fun o => { o with profile := o.profile.add fs })
      | .error e => bad "cli.bad-value" e
    -- An option of these names with a value it does not take.
    else if let some (pre, opt) := [("--emit=", "--emit"), ("--cpp=", "--cpp"),
        ("--diagnostics=", "--diagnostics")].find? (fun (p, _) => a.startsWith p) then
      bad "cli.bad-value" s!"invalid value '{value pre}' for '{opt}'"
    else if a.startsWith "-" && a != "-" then bad "cli.unknown-option" s!"unknown option '{a}'"
    else parseArgs rest { cfg with files := cfg.files.push a }

/-- The diagnostics that are printed: under `-w`, no warnings, and no notes
that follow a warning (they belong to it); notes that follow an error are
kept. -/
def shownDiagnostics (noWarnings : Bool) (ds : Array Diagnostic) : Array Diagnostic := Id.run do
  if !noWarnings then return ds
  let mut out := #[]
  let mut inWarning := false
  for d in ds do
    match d.severity with
    | .warning => inWarning := true
    | .note => if !inWarning then out := out.push d
    | .error => inWarning := false; out := out.push d
  return out

def printDiagnostics (cfg : Config) (ds : Array Diagnostic) : IO Unit := do
  let stderr ← IO.getStderr
  for d in shownDiagnostics cfg.opts.noWarnings ds do
    match cfg.diagFormat with
    | .text => stderr.putStrLn d.render
    | .json => stderr.putStrLn d.toJson.render

/-- Write the output: to the `-o` file, or to standard output without `-o`
and with `-o -` (as GCC does). -/
def writeOutput (cfg : Config) (s : String) : IO Unit := do
  match cfg.output with
  | some f => if f == "-" then (← IO.getStdout).putStr s else IO.FS.writeFile f s
  | none => (← IO.getStdout).putStr s

/-- End the process with exit code 0 once the output is written, without
freeing `keep` (what the phases built): freeing the syntax tree and the
program of a large translation unit takes about a twentieth of the run
(0.1 s of SQLite's), and the process ends anyway. `keep` is held in a
reference that is used after the exit, so that the compiler does not free
it (or drop the argument) before. -/
def exitKeeping (keep : α) : IO UInt32 := do
  let r ← IO.mkRef (some keep)
  (← IO.getStdout).flush
  (← IO.getStderr).flush
  let code : UInt32 ← IO.Process.exit 0
  r.set none
  return code

/-- Run `act`; with `--time-phases`, report its wall-clock time on standard
error as `phase NAME MS`. -/
def timed (cfg : Config) (name : String) (act : IO α) : IO α := do
  if !cfg.timePhases then return ← act
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  let us := (t1 - t0) / 1000
  let frac := toString (us % 1000)
  (← IO.getStderr).putStrLn s!"phase {name} {us / 1000}.{"".pushn '0' (3 - frac.length)}{frac} ms"
  return r

/-- Time a pure computation. `IO.lazyPure` keeps the compiler from moving
it outside the measured interval. -/
def timedPure (cfg : Config) (name : String) (f : Unit → α) : IO α :=
  timed cfg name (IO.lazyPure f)

/-- A syntax tree of the calibration workload (`calibration`). -/
inductive CalTree where
  | leaf (name : String) (v : Nat)
  | node (op : Nat) (l r : CalTree)
  deriving Inhabited

/-- Rename and fold a calibration tree, through an environment. -/
def CalTree.walk (env : Std.HashMap String Nat) : CalTree → CalTree × Nat
  | .leaf n v => let w := env.getD n v; (.leaf (n ++ "'") w, w)
  | .node op l r =>
    let (l', a) := l.walk env
    let (r', b) := r.walk env
    (.node op l' r', (a * 31 + b + op) % 1000003)

/-- A fixed workload, sized by `n`, shaped like the frontend's own: build a
source text of `n` statements, split it into tokens (small heap objects in
an array), build a tree for each statement, walk the trees through a hash
map environment (building new trees), and drop everything. The
performance tests divide phase times by its time, so that their baseline
does not depend on the speed of the machine. Its working set is, as the
frontend's, large (over a hundred megabytes at the size the tests use) and
scattered over the heap, so that its time depends on the memory system as
the frontend's does, and not only on the processor. (A workload of
hashing and sorting that fitted in the caches, used before, varied between
CI runners independently of the frontend's phases, which vary together.) -/
def calibration (n : Nat) : Nat := Id.run do
  let mut src := ""
  for i in [0:n] do
    src := src ++ s!"v{i % 4093} = w{i * 7 % 4091} + {i} * x{i % 13};\n"
  -- Tokens: maximal runs of letters and digits, and single other characters.
  let mut toks : Array (Bool × String) := #[]
  let mut cur := ""
  for c in src.toList do
    if c.isAlphanum then cur := cur.push c
    else
      if !cur.isEmpty then toks := toks.push (true, cur); cur := ""
      if c != ' ' && c != '\n' then toks := toks.push (false, c.toString)
  -- Statements: `a = b + c * d ;`, 8 tokens each.
  let mut trees : Array CalTree := #[]
  let mut i := 0
  while i + 8 ≤ toks.size do
    let leaf (k : Nat) : CalTree :=
      let t := toks[i + k]!
      .leaf t.2 (t.2.length + k)
    trees := trees.push (.node 0 (leaf 0) (.node 1 (leaf 2) (.node 2 (leaf 4) (leaf 6))))
    i := i + 8
  let mut env : Std.HashMap String Nat := {}
  let mut acc := 0
  let mut out : Array CalTree := #[]
  for t in trees do
    let (t', v) := t.walk env
    if let .node _ (.leaf n _) _ := t then env := env.insert n v
    out := out.push t'
    acc := (acc + v) % 1000003
  return acc + out.size

/-- The summary of a decoded program: `Elab.summary`, with a first line
that names the encoded file. -/
def decodedSummary (opts : Options) (file : String) (p : Ast.Program) : String :=
  let s := Elab.summary opts file 0 p
  let rest := match s.splitOn "\n" with
    | _ :: ls => "\n".intercalate ls
    | [] => ""
  s!"decoded program {file}: JSON round trip ok\n" ++ rest

/-- `--decode-json FILE`: decode an encoded program, check its round trip
and write it (its summary, or with `--emit=json` its encoding). -/
def decodeJsonMain (cfg : Config) : IO UInt32 := do
  let err (id msg : String) : IO UInt32 := do
    printDiagnostics cfg #[Diagnostic.error id msg]; return 1
  let usage (d : Diagnostic) : IO UInt32 := do printDiagnostics cfg #[d]; return 1
  let #[file] := cfg.files | usage (usageError "cli.input-count" "expected exactly one input file")
  unless cfg.emit == .summary || cfg.emit == .json do
    return ← usage (usageError "cli.conflict" "--decode-json writes --emit=summary or --emit=json only")
  -- `-` is standard input, as for C input.
  let readAll : IO ByteArray := do
    if file != "-" then return ← IO.FS.readBinFile file
    let stdin ← IO.getStdin
    let mut acc := ByteArray.empty
    repeat
      let chunk ← stdin.read 65536
      if chunk.isEmpty then break
      acc := acc ++ chunk
    return acc
  let bytes ← try readAll catch e => return ← err "json.read" s!"{file}: {e}"
  -- With the capabilities the document declares (`declaredCapabilities`),
  -- which its encoding keeps: no more than the document had.
  let (p, caps) ← match Ast.JsonCodec.decodeBytesWithCapabilities bytes with
    | .ok r => pure r
    | .error e => return ← err e.id s!"{file}: {e}"
  let some target := Target.byName? p.target
    | err "json.target" s!"{file}: unknown target '{p.target}'"
  -- The checker runs on every decoded program (PLAN.md, Outputs), unless
  -- `--no-check` is given. A decoded program need not come from this
  -- frontend, so a failure is reported as an ill-typed input.
  if !cfg.noCheck then
    if let .error e := Check.checkWellTyped target p then
      printDiagnostics cfg #[Diagnostic.error "json.check"
        s!"{file}: the decoded program is not well typed ({e.msg})" (e.loc.map fun l => ⟨l, l⟩)]
      return 1
  let text ← match Ast.JsonCodec.roundTrip p with
    | .ok t => pure t
    | .error e => return ← err "internal.json-roundtrip" s!"{file}: {e}"
  let text := if caps == Ast.JsonCodec.capabilities then text
    else (Ast.JsonCodec.encodeStringAux p caps).1
  let opts := { cfg.opts with target }
  match cfg.emit with
  | .json => writeOutput cfg text
  | _ =>
    let canonical := if bytes == text.toUTF8 then ""
      else "note: the input is not in the canonical form (--emit=json writes that)\n"
    writeOutput cfg (decodedSummary opts file p ++ canonical)
  return 0

/-- Whether the `-o` file `output` is the input file `input`, which GCC
refuses to overwrite: the same file after resolving symbolic links, or a
hard link to it. Lean's file metadata have no inode number, so a hard link
is recognised by a link count above 1 and metadata (type, size, link count,
access and modification times, to the nanosecond) equal to the input's; a
distinct file with all of those equal is refused too, never overwritten.
Standard input and output (`-`) are never the same file. -/
def sameFile (input output : String) : IO Bool := do
  if input == "-" || output == "-" then return false
  try
    let a ← IO.FS.realPath input
    let b ← IO.FS.realPath output
    if a == b then return true
    let ma ← a.metadata
    let mb ← b.metadata
    return ma.type == .file && mb.type == .file && ma.numLinks > 1 &&
      ma.numLinks == mb.numLinks && ma.byteSize == mb.byteSize &&
      ma.modified == mb.modified && ma.accessed == mb.accessed
  catch _ => return false

/-- Write the interpreter's report. -/
def writeRun (cfg : Config) (r : Interp.Result) : IO UInt32 := do
  match cfg.output with
  | some f => if f != "-" then IO.FS.writeBinFile f r.render else
    let out ← IO.getStdout
    out.write r.render
    out.flush
  | none =>
    let out ← IO.getStdout
    out.write r.render
    out.flush
  return r.exitCode

/-- `--erase-enums`: the program with its enumerated types erased
(`Ast.Program.eraseEnums`), checked again unless `--no-check`
(`Check.WellTyped.eraseEnums` says it is well typed when the program is);
the program itself without `--erase-enums`. `none`, with the error
reported, when the erased program fails the checker. -/
def eraseEnumsChecked (cfg : Config) (p : Ast.Program) : IO (Option Ast.Program) := do
  if !cfg.eraseEnums then return some p
  let p ← timedPure cfg "erase-enums" fun _ => p.eraseEnums
  if !cfg.noCheck then
    if let .error e := ← timedPure cfg "check" fun _ => Check.checkWellTyped cfg.opts.target p then
      printDiagnostics cfg #[Diagnostic.error "internal.check"
        s!"internal error: the program with its enumerated types erased is not well typed ({e.msg}); this is a bug in lean-cfront"
        (e.loc.map fun l => ⟨l, l⟩)]
      return none
  return some p

/-- The identifier of a failure of the JSON encoder (`encodeChecked`): a
floating constant whose format is not its type's, or an integer kind of a
width no bit-field type has, comes only from an elaborator bug (the checker
rejects it); else the program is nested too deeply. -/
def jsonEncodeErrorId (e : String) : String :=
  if e.startsWith Ast.JsonCodec.badFloatPrefix then "internal.json-float"
  else if e.startsWith Ast.JsonCodec.badWidthPrefix then "internal.json-width"
  else "unsupported.json-depth"

/-- The usage error of an output file `out` that is the input `file`
(`sameFile`), which is not overwritten. -/
def outputIsInput (file : String) : Diagnostic :=
  usageError "cli.output-is-input" s!"input file '{file}' is the same as output file" (help := false)

/-- `--run`, `--emit=json` and `--emit=json-roundtrip` with several files:
each is elaborated (and checked) as its own translation unit, and the units
are linked (`Link.link`); the linked program is run, written as JSON, or
its JSON round trip checked. -/
def runLinked (env : ExternalCpp.CheckedEnv) (cfg : Config) : IO UInt32 := do
  -- As for one file, the output may not overwrite an input.
  if let some out := cfg.output then
    for file in cfg.files do
      if ← sameFile file out then
        printDiagnostics cfg #[outputIsInput file]
        return 1
  let mut units := #[]
  for file in cfg.files do
    let (diags, p?) ← timed cfg "elaborate" (elaborateFile env cfg.opts file)
    printDiagnostics cfg diags
    let some p := p? | return 1
    if diags.any (·.severity == .error) then return 1
    if !cfg.noCheck then
      if let .error e := ← timedPure cfg "check" fun _ => Check.checkWellTyped cfg.opts.target p then
        printDiagnostics cfg #[Diagnostic.error "internal.check"
          s!"internal error: the elaborated program is not well typed ({e.msg}); this is a bug in lean-cfront"
          (e.loc.map fun l => ⟨l, l⟩)]
        return 1
    units := units.push p
  match ← timedPure cfg "link" fun _ => Link.link units with
  | .error e => printDiagnostics cfg #[Diagnostic.error "link.error" e]; return 1
  | .ok p =>
    -- The JSON outputs are of a program that passes the checker (PLAN.md,
    -- Outputs), which a linked one need not do though its units do: units
    -- may declare one object or function with incompatible types (C11
    -- 6.2.7p2), as common symbols of one name and different types, which
    -- the ELF linker merges, or as a call between units that the run
    -- reports as undefined. `--run` runs such a program; the JSON outputs
    -- refuse it. (With `--erase-enums`, the erased program is checked
    -- again, below.)
    if (cfg.emit == .json || cfg.emit == .jsonRoundTrip) && !cfg.noCheck then
      if let .error e := ← timedPure cfg "check" fun _ => Check.checkWellTyped cfg.opts.target p then
        printDiagnostics cfg #[Diagnostic.error "link.incompatible"
          s!"the linked program is not well typed ({e.msg}): its units declare an entity with incompatible types (C11 6.2.7p2), which --run runs but the JSON outputs refuse"
          (e.loc.map fun l => ⟨l, l⟩)]
        return 1
    let some p ← eraseEnumsChecked cfg p | return 1
    match cfg.emit with
    | .json =>
      match ← timedPure cfg "serialise" fun _ => Ast.JsonCodec.encodeChecked p with
      | .ok text => writeOutput cfg text; return 0
      | .error e => printDiagnostics cfg #[Diagnostic.error (jsonEncodeErrorId e) e]; return 1
    | .jsonRoundTrip =>
      match Ast.JsonCodec.roundTrip p with
      | .ok text => writeOutput cfg s!"json round trip ok: {text.utf8ByteSize} bytes\n"; return 0
      | .error e => printDiagnostics cfg #[Diagnostic.error "internal.json-roundtrip" e]; return 1
    | _ => writeRun cfg (← timedPure cfg "run" fun _ => Interp.run p cfg.opts.target cfg.interp)

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error d =>
      printDiagnostics { diagFormat := diagFormatOf args .text } #[d]
      return 1
  if let some n := cfg.calibrate then
    let r ← timedPure { cfg with timePhases := true } "calibrate" fun _ => calibration n
    IO.println s!"calibration {n}: {r}"
    return 0
  if cfg.eraseEnums && !(cfg.action == .help || cfg.action == .version || cfg.action == .capabilities ||
      cfg.action == .warningNames) &&
      !(cfg.action == .run && (cfg.emit == .json || cfg.emit == .jsonRoundTrip || cfg.emit == .data ||
        cfg.emit == .run)) then
    printDiagnostics cfg #[usageError "cli.conflict"
      "--erase-enums applies to --emit=json, --emit=json-roundtrip, --emit=data and --run only"]
    return 1
  match cfg.action with
  | .help => IO.print usage; return 0
  | .version => IO.println s!"lean-cfront {versionString}"; return 0
  | .capabilities => for c in frontendCapabilities do IO.println c
                     return 0
  | .warningNames => IO.print warningNamesText; return 0
  | .decodeJson =>
    -- As for C input, the output may not overwrite the input.
    if let (#[file], some out) := (cfg.files, cfg.output) then
      if ← sameFile file out then
        printDiagnostics cfg #[outputIsInput file]
        return 1
    return ← decodeJsonMain cfg
  | _ => pure ()
  -- The warning options the frontend refuses (`WarningOption.refusal`), in
  -- every mode that reads C, preprocessing only included, before anything
  -- is read, as GCC checks its options first. (Elaboration through the
  -- API checks them too.)
  let refused := warningRefusals cfg.opts.warnings
  if !refused.isEmpty then
    printDiagnostics cfg (refused.map fun (id, msg) => Diagnostic.error id msg)
    return 1
  -- Probe failures are diagnostics like any other, in the selected format.
  let probeEnv : IO (Option ExternalCpp.CheckedEnv) := do
    match ← ExternalCpp.probeChecked cfg.opts with
    | .error d => printDiagnostics cfg #[d]; return none
    | .ok checked => return some checked
  let some env ← probeEnv | return 1
  match cfg.action with
  | .printCppEnv => IO.print env.env.describe; return 0
  | .printCppCommand =>
    let file := cfg.files[0]?.getD "file.c"
    match ← env.env.forRunWith cfg.opts.minimalMath (write := true) with
    | .ok e => IO.println (ExternalCpp.cppCommandLine e cfg.opts file); return 0
    | .error e =>
      printDiagnostics cfg #[Diagnostic.error "cpp.frontend-headers" e]; return 1
  | _ => pure ()
  if (cfg.emit == .run || cfg.emit == .json || cfg.emit == .jsonRoundTrip) && cfg.files.size > 1 &&
      cfg.action != .preprocess then
    return ← runLinked env cfg
  let #[file] := cfg.files
    | printDiagnostics cfg #[usageError "cli.input-count" "expected exactly one input file"]; return 1
  if let some out := cfg.output then
    if ← sameFile file out then
      printDiagnostics cfg #[outputIsInput file]
      return 1
  if cfg.action == .preprocess then
    let (diags, text?) ← preprocessFile env cfg.opts file
    printDiagnostics cfg diags
    match text? with
    | some t =>
      if diags.any (·.severity == .error) then return 1
      writeOutput cfg t; return 0
    | none => return 1
  if cfg.emit == .reconstruct then
    -- With `--time-phases`: preprocess, lex, parse and reconstruct.
    let (diags, r?) ← timed cfg "preprocess" (preprocessFull env cfg.opts file (history := true))
    let some (text, prov?) := r? | printDiagnostics cfg diags; return 1
    let (toks, lexDiags, origins) ← timedPure cfg "lex" fun _ =>
      lexPreprocessed cfg.opts.dialect (displayName file) text prov?
    let (tu, pds, toks, plog) ← timedPure cfg "parse" fun _ => Syntax.parseLogged cfg.opts.dialect toks (cfg.opts.target.arch == "x86_64")
    let ds := diags ++ TokenOrigins.annotate origins (lexDiags.map (lexDiagnostic cfg.opts) ++ pds)
    printDiagnostics cfg ds
    if ds.any (·.severity == .error) then return 1
    let r ← timedPure cfg "reconstruct" fun _ =>
      Reconstruct.check cfg.opts.dialect (cfg.opts.cpp == .internal) tu toks plog origins text
    let s := r.stats
    if r.failures == 0 then
      writeOutput cfg (s!"reconstruction ok: {s.nodes} nodes ({s.multiPiece} of several pieces, " ++
        s!"{s.withInvocation} with a macro invocation, {s.multiFile} from several files), " ++
        s!"{s.exact} exact, {s.reparsed} re-parsed\n")
      return 0
    printDiagnostics cfg r.diagnostics
    if r.failures > r.errors.size then
      (← IO.getStderr).putStrLn s!"lean-cfront: {r.failures} reconstruction failures in all"
    return 1
  if cfg.emit == .parse || cfg.emit == .parseRoundTrip then
    let r ← parseFile env cfg.opts file
    printDiagnostics cfg r.diagnostics
    let hasError := r.diagnostics.any (·.severity == .error)
    let some tu := r.tu | return 1
    if hasError then return 1
    match cfg.emit with
    | .parse => writeOutput cfg (Syntax.Print.translationUnit tu (guardGnu := !cfg.opts.dialect.gnu)); return 0
    | _ =>
      match Syntax.checkRoundTrip cfg.opts.dialect tu with
      | none =>
        writeOutput cfg s!"round trip ok: {tu.decls.size} external declarations\n"; return 0
      | some msg =>
        printDiagnostics cfg #[Diagnostic.error "internal.parse-roundtrip" msg]; return 1
  -- The phases are run one at a time here (rather than through
  -- `elaborateFile`) so that `--time-phases` can measure each of them.
  let (cppDiags, pre?) ← timed cfg "preprocess" (preprocessFull env cfg.opts file)
  let some (text, prov?) := pre? | printDiagnostics cfg cppDiags; return 1
  let (toks, lexDiags, origins) ← timedPure cfg "lex" fun _ =>
    lexPreprocessed cfg.opts.dialect (displayName file) text prov?
  let sys := Syntax.systemFiles toks
  let (tu, parseDiags) ← timedPure cfg "parse" fun _ => Syntax.parse cfg.opts.dialect toks (cfg.opts.target.arch == "x86_64")
  let frontDiags := cppDiags ++ TokenOrigins.annotate origins
    (lexDiags.map (lexDiagnostic cfg.opts) ++ parseDiags)
  if frontDiags.any (·.severity == .error) then
    printDiagnostics cfg frontDiags; return 1
  let elabOpts := if cfg.emit == .constfoldCheck then { cfg.opts with recordFolds := true }
    else if cfg.emit == .localsCheck then { cfg.opts with checkLocals := true } else cfg.opts
  -- Only the JSON outputs show the declarations' provenance, so only they
  -- pay for hashing the files (`declSource`), and the run, whose link
  -- check takes the declarations in system-header context to be the C
  -- library's (`Link.checkUses`).
  let withProvenance := cfg.emit == .json || cfg.emit == .jsonRoundTrip || cfg.emit == .run
  -- The typed source tree is written after typing: lowering and the
  -- checker do not run.
  if cfg.emit == .typedJson || cfg.emit == .typedJsonRoundTrip || cfg.emit == .typedCoverage then
    let (t, ds) ← timedPure cfg "elaborate" fun _ =>
      let (t, ds, _) := Elab.typeFull elabOpts sys tu (declSource toks origins)
      (t, ds)
    let diags := frontDiags ++ TokenOrigins.annotate origins ds
    printDiagnostics cfg diags
    if diags.any (·.severity == .error) then return 1
    if cfg.emit == .typedCoverage then
      let r := TypedSource.Coverage.check toks tu t
      writeOutput cfg (r.render toks)
      return if r.gaps.isEmpty then 0 else 1
    if cfg.emit == .typedJsonRoundTrip then
      match TypedSource.JsonCodec.roundTrip t with
      | .ok text => writeOutput cfg s!"typed json round trip ok: {text.utf8ByteSize} bytes\n"; return 0
      | .error e => printDiagnostics cfg #[Diagnostic.error "internal.typed-json-roundtrip" e]; return 1
    match ← timedPure cfg "serialise" fun _ => TypedSource.JsonCodec.encodeChecked t with
    | .ok out =>
      writeOutput cfg out
      return ← exitKeeping (text, toks, tu, t, out, origins, diags)
    | .error e =>
      printDiagnostics cfg #[Diagnostic.error (jsonEncodeErrorId e) s!"{displayName file}: {e}"]
      return 1
  -- Typing, then lowering (PLAN.md, *Staged elaboration*), one phase.
  -- (The typed tree is kept, as the other phases' results are, so that it
  -- is not freed inside the measured phase: `exitKeeping`.)
  let (t, p, ds, folds) ← timedPure cfg "elaborate" fun _ =>
    let (t, ds, folds) := Elab.typeFull elabOpts sys tu (declSource toks origins (provenance := withProvenance))
    let (p, ds) := Elab.lowerOrReport t ds
    (t, p, ds, folds)
  let diags := frontDiags ++ TokenOrigins.annotate origins ds
  printDiagnostics cfg diags
  if diags.any (·.severity == .error) then return 1
  -- The independent checker (PLAN.md, WellTyped); a failure is a bug in the
  -- elaborator, not in the program.
  if !cfg.noCheck then
    match ← timedPure cfg "check" fun _ => Check.checkWellTyped cfg.opts.target p with
    | .ok () => pure ()
    | .error e =>
      printDiagnostics cfg #[Diagnostic.error "internal.check"
        s!"internal error: the elaborated program is not well typed ({e.msg}); this is a bug in lean-cfront"
        (e.loc.map fun l => ⟨l, l⟩)]
      return 1
  let some p ← eraseEnumsChecked cfg p | return 1
  let empty := p.globals.isEmpty && p.functions.isEmpty && p.composites.size ≤ 1 && p.enums.isEmpty
  let out? ← match cfg.emit with
    | .summary => some <$> timedPure cfg "serialise" fun _ =>
        Elab.summary cfg.opts (displayName file) tu.decls.size p
    | .layout => some <$> timedPure cfg "serialise" fun _ => Elab.layout cfg.opts p
    | .data =>
      match ← timedPure cfg "serialise" fun _ => Elab.staticData cfg.opts p with
      | .ok text => pure (some text)
      | .error (e, loc) =>
        printDiagnostics cfg (TokenOrigins.annotate origins
          #[Diagnostic.error "unsupported.data-size" e (some ⟨loc, loc⟩)])
        return 1
    | .json =>
      match ← timedPure cfg "serialise" fun _ => Ast.JsonCodec.encodeChecked p with
      | .ok text => pure (some text)
      | .error e =>
        printDiagnostics cfg #[Diagnostic.error (jsonEncodeErrorId e) s!"{displayName file}: {e}"]
        return 1
    | .jsonRoundTrip =>
      match Ast.JsonCodec.roundTrip p with
      | .ok text => pure (some s!"json round trip ok: {text.utf8ByteSize} bytes\n")
      | .error e =>
        printDiagnostics cfg #[Diagnostic.error "internal.json-roundtrip" e]
        return 1
    | .decls => some <$> timedPure cfg "serialise" fun _ => Emit.Normal.decls cfg.opts.target p
    | _ => pure none
  if let some out := out? then
    writeOutput cfg out
    if cfg.timePhases then
      (← IO.getStderr).putStrLn (s!"sizes: {text.utf8ByteSize} bytes, {toks.size} tokens, " ++
        s!"{tu.decls.size} external declarations, {p.globals.size} objects, " ++
        s!"{p.functions.size} functions")
    -- This holds what every phase built, so none of it is freed inside a
    -- measured phase, nor at all.
    return ← exitKeeping (text, toks, tu, t, p, out, origins, diags)
  match cfg.emit with
  | .summary => writeOutput cfg (Elab.summary cfg.opts (displayName file) tu.decls.size p); return 0
  | .layout => writeOutput cfg (Elab.layout cfg.opts p); return 0
  | .run =>
    -- The program is the whole program: its uses are checked as a link's
    -- (`Link.checkUses`).
    if let .error e := Link.checkUses #[p] then
      printDiagnostics cfg #[Diagnostic.error "link.error" e]; return 1
    writeRun cfg (Interp.run p cfg.opts.target cfg.interp)
  | .localsCheck => writeOutput cfg s!"locals check ok: {p.functions.size} functions\n"; return 0
  | .constfoldCheck =>
    let r := Interp.checkConstFold cfg.opts p folds
    for m in r.mismatches do
      (← IO.getStderr).putStrLn s!"constfold mismatch: {m}"
    writeOutput cfg (s!"constfold: {r.checked} checked, {r.mismatches.size} mismatches\n" ++
      s!"constfold: {r.sites} of them where the elaborator folds a constant expression, {r.skipped} such expressions skipped (they name automatic constexpr objects)\n")
    return if r.mismatches.isEmpty then 0 else 1
  | _ =>
    let out ← timedPure cfg "serialise" fun _ =>
      if empty then s!"/* elaborated by lean-cfront {versionString}: empty translation unit */\n"
      else Emit.emitC cfg.opts.target cfg.opts.dialect p
    writeOutput cfg out
    exitKeeping (text, toks, tu, t, p, out, origins, diags)

end LeanCFrontend.Cli
