/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend

/-!
# The preprocessor agreement test (PLAN.md, Testing 8)

`cpp-agree [options] FILE...` preprocesses each file with both
preprocessors, with the same options, lexes both outputs with the
frontend's lexer, and compares the token streams: every token's kind and
value, its presumed file and line, and its system-header flag. White space
is not compared. The lexer's diagnostics (identifier, file and line) are
compared too.

For the comparison, the built-in preprocessor answers the `__has_attribute`,
`__has_c_attribute`, `__has_builtin`, `__has_feature` and `__has_extension`
queries as the host compiler does (asking it), since the external
preprocessor's answers describe the host compiler; with `--frontend-queries`
it answers them from this frontend, as in normal use.

It also checks the token-level interface: the tokens of
`InternalCpp.preprocessTokens` must be the lexed tokens of the text, at the
same presumed file and line.

`--mutate=N` (a self-test of the comparison) changes the built-in
preprocessor's lexed tokens before comparing (1: delete a token, 2: move a
token to the next line, 3: change a token's file, 4: swap two different
adjacent tokens, 5: change a token's value); the comparison must then
fail.

Output: one line per file (`ok FILE: N tokens` or `MISMATCH FILE: ...`),
then a total. The exit status is 1 if any file disagrees.
-/

open LeanCFrontend

namespace LeanCFrontendTests.CppAgree

/-- Ask the host compiler a `__has_*` query, or whether an operator is
defined (`defined(NAME)`). -/
def hostQuery (env : ExternalCpp.CppEnv) (q : String) : IO (Option Int) := do
  let marker := "__lean_cfront_q"
  let text := if q.startsWith "defined(" then
      s!"#if {q}\n{marker} 1\n#else\n{marker} 0\n#endif\n"
    else s!"{marker} {q}\n"
  match ← ExternalCpp.runCapture env.compiler
      #["-E", "-P", "-x", "c", env.stdFlag, "-undef", "-nostdinc", "-"] (some text) with
  | .error _ => return none
  | .ok out =>
    for line in out.stdout.splitOn "\n" do
      let l := Str.trim line
      if l.startsWith (marker ++ " ") then
        let v := Str.trim (Str.drop l (marker.length + 1))
        let v := String.ofList (v.toList.filter fun c => c.isDigit || c == '-')
        return v.toInt?
    return none

structure Lexed where
  toks : Array Syntax.Token
  diags : Array Syntax.LexDiag

def lexText (d : Dialect) (name text : String) : Lexed :=
  let (toks, diags) := Syntax.lex d name text
  { toks := toks.pop, diags }   -- without the end-of-file token

/-- A short description of a token kind. -/
def showKind : Syntax.TokKind → String
  | .ident n => n
  | .kw k => k.spelling
  | .punct p => p.spelling
  | .str l => s!"string({l.elems.size} elements)"
  | k => let r := toString (repr k); if r.length > 60 then (r.take 60).toString ++ "..." else r

def showTok (t : Syntax.Token) : String :=
  s!"{showKind t.kind} at {t.pos.file}:{t.pos.line}{if t.sysHeader then " (system)" else ""}"

def same (a b : Syntax.Token) : Bool :=
  a.kind == b.kind && a.pos.file == b.pos.file && a.pos.line == b.pos.line &&
    a.sysHeader == b.sysHeader

/-- A mutation of the internal tokens, for the self-test. -/
def mutate (n : Nat) (ts : Array Syntax.Token) : Array Syntax.Token :=
  if ts.size < 2 then ts else
  let i := ts.size / 2
  match n with
  | 1 => ts.eraseIdxIfInBounds i
  | 2 => ts.modify i fun t => { t with pos := { t.pos with line := t.pos.line + 1 } }
  | 3 => ts.modify i fun t => { t with pos := { t.pos with file := t.pos.file ++ "x" } }
  | 4 =>
    -- The first pair of different adjacent tokens from the middle on.
    match (List.range (ts.size - 1)).find? fun j => j ≥ i && !(ts[j]!.kind == ts[j+1]!.kind) with
    | some j => (ts.set! j ts[j+1]!).set! (j+1) ts[j]!
    | none => ts.pop
  | 5 => ts.modify i fun t => { t with kind := match t.kind with
      | .ident s => .ident (s ++ "_")
      | _ => .ident "mutated" }
  | _ => ts

/-- Lex, parse and elaborate preprocessed text, as `lean-cfront
--emit=summary` does: the summary (when there is no error) and the
diagnostics, each as its identifier and line. -/
def elaborateText (opts : Options) (name text : String) :
    Option String × List (String × String × Nat) :=
  let (toks, lexDiags) := Syntax.lex opts.dialect name text
  let sys := toks.foldl (fun (acc : Std.HashSet String) t =>
    if t.sysHeader then acc.insert t.pos.file else acc) {}
  let (tu, parseDiags) := Syntax.parse opts.dialect toks
  let key (ds : List Diagnostic) := ds.map fun d =>
    (d.id, (d.range.map (·.start.file)).getD "", (d.range.map (·.start.line)).getD 0)
  let front := lexDiags.toList.map (fun ld => (ld.id, ld.pos.file, ld.pos.line)) ++
    key parseDiags.toList
  if !lexDiags.isEmpty || parseDiags.any (·.severity == .error) then (none, front) else
  let (p, ds) := Elab.elaborate opts sys tu
  let all := front ++ key ds.toList
  if ds.any (·.severity == .error) then (none, all)
  else (some (Elab.summary opts name tu.decls.size p), all)

/-- Compare one file. Returns the number of tokens compared, or a
description of the first difference. With `elaborate`, the preprocessed
texts must also elaborate to the same summary with the same diagnostics. -/
def compareFile (checked : ExternalCpp.CheckedEnv) (opts : Options) (file : String) (hostQueries : Bool)
    (mutation : Nat) (answers : IO.Ref (Std.HashMap String (Option Int))) (elaborate := false) :
    IO (Except String Nat) := do
  let env := checked.env
  let ext ← ExternalCpp.run checked opts file
  let queries : InternalCpp.QueryMode := if hostQueries then
      .custom fun q => do
        if let some r := (← answers.get).get? q then return r
        let r ← hostQuery env q
        answers.modify (·.insert q r)
        return r
    else .frontend
  let int ← InternalCpp.preprocessTokens env opts file queries
  let name := if file == "-" then "<stdin>" else file
  let extErrors := ext.diagnostics.filter (·.severity == .error)
  let intErrors := int.diagnostics.filter (·.severity == .error)
  if ext.ok != int.ok then
    let showD (ds : Array Diagnostic) := "; ".intercalate (ds.toList.take 3 |>.map Diagnostic.render)
    return .error s!"external {if ext.ok then "succeeded" else "failed"} ({showD extErrors}), \
      internal {if int.ok then "succeeded" else "failed"} ({showD intErrors})"
  if !ext.ok then
    -- Both failed: the errors must be at the same lines.
    let lines (ds : Array Diagnostic) := ds.map fun d => d.range.map fun r => (r.start.file, r.start.line)
    if lines extErrors != lines intErrors then
      return .error s!"both failed, with errors at different places: external \
        {repr (lines extErrors)}, internal {repr (lines intErrors)}"
    return .ok 0
  let e := lexText opts.dialect name ext.text
  let i0 := lexText opts.dialect name int.text
  let i := { i0 with toks := mutate mutation i0.toks }
  -- The token-level interface against the lexed text.
  if mutation == 0 && i.diags.isEmpty then
    let lexed := i.toks.filter fun t => match t.kind with
      | .pragma _ => false
      | _ => true
    let api := int.tokens
    if lexed.size != api.size then
      return .error s!"token interface: {api.size} tokens, but the text lexes to {lexed.size}"
    for k in [0:api.size] do
      let a := api[k]!
      let l := lexed[k]!
      -- A token written on the line of the token before it (a source token
      -- after a spliced line with no white space between, as GCC does) lexes
      -- on an earlier line than it is in.
      let kept := k > 0 && a.line > l.pos.line && l.pos.line == lexed[k-1]!.pos.line &&
        a.file == lexed[k-1]!.pos.file
      if a.file != l.pos.file || (a.line != l.pos.line && !kept) then
        return .error s!"token interface: token {k} '{a.text}' is at {a.file}:{a.line}, \
          but lexes at {l.pos.file}:{l.pos.line}"
  let n := min e.toks.size i.toks.size
  for k in [0:n] do
    if !same e.toks[k]! i.toks[k]! then
      let ctx (ts : Array Syntax.Token) := ", ".intercalate
        ((ts.extract (k - min k 2) (k + 3)).toList.map showTok)
      return .error s!"token {k}: external {showTok e.toks[k]!}, internal {showTok i.toks[k]!}\n  \
        external: {ctx e.toks}\n  internal: {ctx i.toks}"
  if e.toks.size != i.toks.size then
    return .error s!"external has {e.toks.size} tokens, internal {i.toks.size}"
  let dl (l : Lexed) := l.diags.map fun d => (d.id, d.pos.file, d.pos.line)
  if dl e != dl i then
    return .error s!"lexer diagnostics differ: external {repr (dl e)}, internal {repr (dl i)}"
  if elaborate then
    let (es, ed) := elaborateText opts name ext.text
    let (is_, id) := elaborateText opts name int.text
    if ed != id then
      return .error s!"elaboration diagnostics differ: external {repr (ed.take 5)}, internal \
        {repr (id.take 5)}"
    if es != is_ then
      let el := (es.getD "").splitOn "\n"
      let il := (is_.getD "").splitOn "\n"
      let k := ((List.range (max el.length il.length)).find? fun j => el[j]? != il[j]?).getD 0
      return .error s!"elaboration summaries differ at line {k + 1}: external {el[k]?}, \
        internal {il[k]?}"
  return .ok n

def main (args : List String) : IO UInt32 := do
  let mut rest : List String := []
  let mut hostQueries := true
  let mut mutation := 0
  let mut elaborate := false
  for a in args do
    if a == "--frontend-queries" then hostQueries := false
    else if a.startsWith "--mutate=" then mutation := (Str.drop a 9).toNat!
    else if a == "--elaborate" then elaborate := true
    else rest := rest ++ [a]
  let cfg ← match Cli.parseArgs rest with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 2
  let env ← match ← ExternalCpp.probe cfg.opts with
    | .ok e =>
      match ExternalCpp.checkTarget e cfg.opts.target with
      | .ok c => pure c
      | .error e => IO.eprintln e; return 2
    | .error e => IO.eprintln e; return 2
  let answers ← IO.mkRef ({} : Std.HashMap String (Option Int))
  let mut files := 0
  let mut toks := 0
  let mut bad := 0
  for f in cfg.files do
    match ← compareFile env cfg.opts f hostQueries mutation answers elaborate with
    | .ok n =>
      files := files + 1
      toks := toks + n
      IO.println s!"ok {f}: {n} tokens"
    | .error msg =>
      bad := bad + 1
      IO.println s!"MISMATCH {f}: {msg}"
  IO.println s!"total: {files} files agree ({toks} tokens), {bad} disagree"
  return if bad == 0 then 0 else 1

end LeanCFrontendTests.CppAgree

def main (args : List String) : IO UInt32 := LeanCFrontendTests.CppAgree.main args
