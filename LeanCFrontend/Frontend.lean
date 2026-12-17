/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.External
import LeanCFrontend.Preprocess.Internal
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Elab.Decl
import LeanCFrontend.Util.Str
import LeanCFrontend.Util.Sha256

/-!
# The frontend driver

Preprocessing, followed by the later phases. Until the parser exists
(milestone 2), only translation units that are empty after preprocessing
are accepted.
-/

namespace LeanCFrontend

/-- Whether a line of preprocessed text is a line marker, in the form the
host preprocessor writes it: in column 1, `# `, a decimal line number, and
then either the end of the line or a space and a `"`-quoted file name,
optionally followed by flags (each a space and digits). A `#` produced by
macro expansion is never written in column 1, so it is not a marker. -/
def isLineMarker (line : String) : Bool :=
  let isDigits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit
  -- A quoted name: `"`, then characters with `\` escapes, then `"`; returns
  -- what follows the closing quote.
  let rec quoted : List Char → Option (List Char)
    | '\\' :: _ :: cs => quoted cs
    | '"' :: cs => some cs
    | _ :: cs => quoted cs
    | [] => none
  let flags : List Char → Bool
    | [] => true
    | ' ' :: cs => ((String.ofList cs).splitOn " ").all fun f => isDigits f.toList
    | _ => false
  -- Every other line is rejected before it is decoded: a line can be as long
  -- as the whole preprocessed text (a string literal of many megabytes).
  if !line.startsWith "# " then false else
  match (Str.trimRight line).toList with
  | '#' :: ' ' :: cs =>
    let (num, rest) := cs.span Char.isDigit
    isDigits num && match rest with
      | [] => true
      | ' ' :: '"' :: name => match quoted name with
        | some after => flags after
        | none => false
      | _ => false
  | _ => false

/-- Whether a line of preprocessed text carries no tokens: blank, or a
line marker. -/
def isTokenFreeLine (line : String) : Bool :=
  line.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c') ||
    isLineMarker line

/-- Whether preprocessed text is an empty translation unit. The lines are
views into `text`, and only line markers are copied, so a long line costs no
memory. -/
def isEmptyTranslationUnit (text : String) : Bool := Id.run do
  for line in text.split '\n' do
    let blank := line.all fun c => c == ' ' || c == '\t' || c == '\r' || c == '\x0b' || c == '\x0c'
    if !blank && !(line.startsWith "# " && isLineMarker line.toString) then return false
  return true

/-- Where the tokens of the lexed text came from: for each token produced
by macro replacement, by its offset in the text, its index among the
built-in preprocessor's output tokens. -/
structure TokenOrigins where
  prov : InternalCpp.Provenance
  byOffset : Std.HashMap Nat Nat := {}

/-- The outcome of running the frontend on a file. -/
structure FrontendResult where
  diagnostics : Array Diagnostic
  /-- The syntax tree, when preprocessing succeeded. -/
  tu : Option Syntax.TranslationUnit
  /-- Files flagged as system headers by the preprocessor. -/
  systemFiles : Std.HashSet String := {}
  /-- The tokens that the tree's locations index (`Syntax.Loc.first`,
  `Syntax.Loc.last`; see `Syntax.parseFull`). -/
  tokens : Array Syntax.Token := #[]
  /-- With the built-in preprocessor, the provenance of the tokens
  (`TokenOrigins.spelling?`). -/
  origins : Option TokenOrigins := none

/-- How a file is named in messages: `-` is the standard input. -/
def displayName (file : String) : String := if file == "-" then "<stdin>" else file

/-- Preprocess a file. The text is present when preprocessing succeeded;
with the built-in preprocessor it comes with the provenance of its tokens
(their exact columns and expansion chains). The environment comes from
`ExternalCpp.probeChecked`, for the target of `opts`. Without `track` the
built-in preprocessor records no provenance (none is returned). -/
def preprocessFull (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String)
    (track : Bool := true) :
    IO (Array Diagnostic × Option (String × Option InternalCpp.Provenance)) := do
  if opts.cpp == .internal then
    -- The same guard as `ExternalCpp.run`: the search list was probed and
    -- checked for the target record, the host compiler and the dialect of
    -- the options.
    if let some d := env.mismatch? opts then return (#[d], none)
    let r ← InternalCpp.run env.env opts file (track := track)
    return (r.diagnostics, if r.ok then some (r.text, r.provenance) else none)
  let r ← ExternalCpp.run env opts file
  return (r.diagnostics, if r.ok then some (r.text, none) else none)

/-- Preprocess a file only. The text is present when preprocessing
succeeded. The environment comes from `ExternalCpp.probeChecked`, for the
target of `opts`. No provenance is recorded: the text is all that is kept. -/
def preprocessFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option String) := do
  let (ds, r) ← preprocessFull env opts file (track := false)
  return (ds, r.map (·.1))


/-- Lex preprocessed text. With the built-in preprocessor's provenance,
each token that is one of its output tokens gets its exact column
(`InternalCpp.Provenance.cols`: the column of its spelling, or of the
outermost macro name for a token produced by macro replacement) instead of
its column in the text, and its index in the provenance (`Token.pp`), which
gives its spelling range and its expansion record
(`TokenOrigins.spelling?`, `TokenOrigins.exp`); the origins of the tokens
are returned so that diagnostics can be given expansion notes
(`TokenOrigins.annotate`).

This is the handoff of the built-in preprocessor's tokens to the parser:
the text is lexed again, as the external preprocessor's is, so that both
give the parser the same tokens, and the provenance of each output token
is joined to the token lexed at its place in the text (its offset and
length, `InternalCpp.Provenance.outs`). Where the lexer reads the text
differently from the preprocessor (a pp-number that is no constant is
dropped with an error; `1é` is one pp-number but two tokens), the tokens
concerned get no provenance, and the others are unaffected. -/
def lexPreprocessed (d : Dialect) (name text : String) (prov? : Option InternalCpp.Provenance) :
    Array Syntax.Token × Array Syntax.LexDiag × Option TokenOrigins := Id.run do
  let some prov := prov? |
    let (toks, lexDiags) := Syntax.lex d name text
    return (toks, lexDiags, none)
  let (toks, lexDiags) := Syntax.lex d name text prov.cols prov.outs
  let mut byOffset : Std.HashMap Nat Nat := {}
  for t in toks do
    if t.pp != 0 && prov.exps[t.pp - 1]! != 0 then byOffset := byOffset.insert t.pos.offset (t.pp - 1)
  return (toks, lexDiags, some { prov, byOffset })

/-- A token's spelling range (`InternalCpp.Provenance.spelling?`). -/
def TokenOrigins.spelling? (o : TokenOrigins) (t : Syntax.Token) : Option InternalCpp.SpellRange :=
  if t.pp == 0 then none else o.prov.spelling? (t.pp - 1)

/-- A token's macro-expansion record (0: no macro produced it), whose chain
is `InternalCpp.Provenance.expansions`. -/
def TokenOrigins.exp (o : TokenOrigins) (t : Syntax.Token) : Nat :=
  if t.pp == 0 then 0 else o.prov.exps[t.pp - 1]?.getD 0

/-- The token of `toks` (in the order of the text, as the lexer gives them)
that starts at the byte offset `off` of the text, if any. -/
def tokenAt? (toks : Array Syntax.Token) (off : Nat) : Option Syntax.Token := Id.run do
  let mut lo := 0
  let mut hi := toks.size
  -- Each step halves `hi - lo`.
  for _ in [0:64] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    let t := toks[mid]!
    if t.pos.offset == off then return some t
    if t.pos.offset < off then lo := mid + 1 else hi := mid
  return none

/-- The provenance of a declaration whose identifier is the token `t`
(`Ast.DeclProvenance`), with the digests of the physical files computed so
far, by source of bytes. With the built-in preprocessor's provenance, the system
context and the file are those of the token's expansion site
(`InternalCpp.Provenance.site?`); otherwise, and for a token the lexer read
differently from the preprocessor, they come from the line markers: the
flag of the one before the token. `known` gives the digests already
computed of the files read through the host, by name
(`annotateProvenance`). -/
def tokenProvenance (o? : Option TokenOrigins) (known : String → Option String)
    (digests : Std.HashMap Nat (Option String))
    (t : Syntax.Token) : Ast.DeclProvenance × Std.HashMap Nat (Option String) :=
  -- The flag of the line marker that governs the token (the last one
  -- before it), whatever an earlier marker said of the file.
  let fromMarkers : Ast.DeclProvenance := { system := t.sysHeader, origin := .marker }
  match o? with
  | none => (fromMarkers, digests)
  | some o =>
    if t.pp == 0 then (fromMarkers, digests) else
    match o.prov.site? (t.pp - 1) with
    | none => (fromMarkers, digests)
    | some (src, sys) =>
      let (h, digests) := match digests.get? src with
        | some h => (h, digests)
        | none =>
          let h := match o.prov.sources[src]? with
            | some (name, some b) =>
              -- `known` names files read through the host, not the main
              -- file's buffer (source 0), which may share a name with one.
              match if src == 0 then none else known name with
              | some h => h
              | none => Sha256.hexDigest b
            | _ => none
          (h, digests.insert src h)
      ({ system := sys, origin := .include, sha256 := h }, digests)

/-- Give every declaration of an object or function of `p` (those of the
names that share a symbol, `sharedGlobals` and `sharedFunctions`, included)
its provenance
(`Ast.DeclLoc.provenance`), from the token of its identifier among `toks`,
the lexed text (found by its offset, `SrcPos.offset`), and the built-in
preprocessor's provenance `o?`. Each source of bytes (the main file's
buffer, or a file read through the host) is hashed once, and only one with
a declaration, unless `known` gives the SHA-256 of the bytes the
preprocessor read through its host under that name (a pinned run's record
has them, `Pinned.run`). -/
def annotateProvenance (toks : Array Syntax.Token) (o? : Option TokenOrigins) (p : Ast.Program)
    (known : String → Option String := fun _ => none) : Ast.Program :=
  let annotate (ds : Array Ast.DeclLoc) : StateM (Std.HashMap Nat (Option String)) (Array Ast.DeclLoc) :=
    ds.mapM fun d => do
      let some t := tokenAt? toks d.loc.offset | return d
      let (pv, digests) := tokenProvenance o? known (← get) t
      set digests
      return { d with provenance := some pv }
  let go : StateM (Std.HashMap Nat (Option String)) Ast.Program := do
    let globals ← p.globals.mapM fun g => return { g with declLocs := ← annotate g.declLocs }
    let functions ← p.functions.mapM fun f => return { f with declLocs := ← annotate f.declLocs }
    let sharedGlobals ← p.sharedGlobals.mapM fun g => return { g with declLocs := ← annotate g.declLocs }
    let sharedFunctions ← p.sharedFunctions.mapM fun f =>
      return { f with declLocs := ← annotate f.declLocs }
    return { p with globals, functions, sharedGlobals, sharedFunctions }
  go.run' {} |>.run

/-- Give each diagnostic located at a token produced by macro replacement
the notes "in expansion of macro M" of that token's expansion chain, and
that chain as its `expansion`. -/
def TokenOrigins.annotate (o? : Option TokenOrigins) (ds : Array Diagnostic) : Array Diagnostic :=
  match o? with
  | none => ds
  | some o => ds.map fun d =>
    match d.range with
    | some r =>
      match o.byOffset.get? r.start.offset with
      | some k => if r.start.offset == 0 then d else { d with notes := d.notes ++ o.prov.notes k, expansion := d.expansion ++ o.prov.expansions k }
      | none => d
    | none => d

/-- The diagnostic for a lexer error. A `_BitInt` constant
(`unsupported.bitint`) is `profile.bitint` when the profile rejects
`_BitInt`, as the elaborator reports the type, and an imaginary constant
that the lexer refuses (`unsupported.complex`: an integer or `long double`
one) is `profile.complex` when the profile rejects complex types. -/
def lexDiagnostic (opts : Options) (ld : Syntax.LexDiag) : Diagnostic :=
  let asProfile (f : ProfileFeature) :=
    Diagnostic.error f.diagId (Profile.message f) (some ⟨ld.pos, ld.pos⟩)
  if ld.id == "unsupported.bitint" && opts.profile.rejects .bitInt then asProfile .bitInt
  else if ld.id == "unsupported.complex" && opts.profile.rejects .complex then asProfile .complex
  else Diagnostic.error ld.id ld.message (some ⟨ld.pos, ld.pos⟩)

/-- Run the preprocessor, lexer and parser on a file, with the external
preprocessor environment already probed and checked
(`ExternalCpp.probeChecked`). `-` is the standard input. -/
def parseFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO FrontendResult := do
  let r ← parseFileWithOrigins env opts file
  return r.1
where
  parseFileWithOrigins (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
      IO (FrontendResult × Option TokenOrigins) := do
    let (diags, r?) ← preprocessFull env opts file
    let some (text, prov?) := r? | return ({ diagnostics := diags, tu := none }, none)
    let (toks, lexDiags, origins) := lexPreprocessed opts.dialect (displayName file) text prov?
    let ds := lexDiags.map (lexDiagnostic opts)
    let sys := Syntax.systemFiles toks
    let (tu, pds, toks) := Syntax.parseFull opts.dialect toks
    return ({ diagnostics := diags ++ TokenOrigins.annotate origins (ds ++ pds), tu := some tu,
              systemFiles := sys, tokens := toks, origins }, origins)

/-- Preprocess, parse and elaborate a file. Elaboration runs only when
parsing produced no errors. The declarations get their provenance
(`annotateProvenance`). -/
def elaborateFile (env : ExternalCpp.CheckedEnv) (opts : Options) (file : String) :
    IO (Array Diagnostic × Option Ast.Program) := do
  let (r, origins) ← parseFile.parseFileWithOrigins env opts file
  -- After parsing, the tokens are needed only for the declarations'
  -- provenance (`annotateProvenance`).
  let diags := r.diagnostics
  let sys := r.systemFiles
  let some tu := r.tu | return (diags, none)
  if diags.any (·.severity == .error) then return (diags, none)
  let (p, ds) := Elab.elaborate opts sys tu
  return (diags ++ TokenOrigins.annotate origins ds, some (annotateProvenance r.tokens origins p))

end LeanCFrontend
