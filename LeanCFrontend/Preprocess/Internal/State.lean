/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.Lex
import LeanCFrontend.Preprocess.Internal.Expr
import LeanCFrontend.Preprocess.Internal.Features
import LeanCFrontend.Preprocess.Internal.Output
import LeanCFrontend.Diagnostic
import LeanCFrontend.Pinned.Types
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The state of the built-in preprocessor

Macro definitions, the stack of macro contexts (C11 6.10.3.4: the tokens
being rescanned, with the macro whose replacement they are, which is not
replaced again while they are read), the stack of open files with their
conditional groups, and the output.
-/

namespace LeanCFrontend.InternalCpp

open Std

/-- Macros whose expansion the preprocessor computes. -/
inductive Builtin where
  | none
  | file | line | counter | date | time | timestamp | includeLevel | baseFile | fileName
  | pragma
  | hasInclude | hasIncludeNext | hasEmbed
  | hasAttribute | hasCAttribute | hasCppAttribute | hasBuiltin | hasFeature | hasExtension
  deriving BEq, Inhabited, Repr, DecidableEq

/-- A replacement list, compiled. -/
inductive BItem where
  | tok (t : Tok)
  /-- A parameter. `raw`: it is an operand of `##`, so the argument is not
  macro-replaced (C11 6.10.3.1p1). -/
  | param (i : Nat) (t : Tok) (raw : Bool)
  /-- `#` and a parameter; `t` is the `#`. -/
  | str (i : Nat) (t : Tok)
  | paste (t : Tok)
  /-- `__VA_OPT__ ( items )` (C23 6.10.4.1). -/
  | vaopt (items : Array BItem) (t : Tok) (raw : Bool)
  /-- `# __VA_OPT__ ( items )`. -/
  | strVaopt (items : Array BItem) (t : Tok)
  deriving Inhabited

structure Macro where
  name : String
  fnLike : Bool := false
  params : Array String := #[]
  variadic : Bool := false
  body : Array Tok := #[]
  items : Array BItem := #[]
  /-- The body contains `##`. -/
  hasPaste : Bool := false
  builtin : Builtin := .none
  /-- Where it was defined (presumed file id, line, column). -/
  file : Nat := 0
  line : Nat := 0
  col : Nat := 0
  deriving Inhabited

/-- A context of the rescanning: tokens of a macro's replacement, a pushed
back token, or the tokens of an argument or a directive being expanded on
their own (a barrier: reading stops at its end). -/
structure Ctx where
  toks : Array Tok
  pos : Nat := 0
  /-- The macro whose replacement this is (`""` for none). -/
  macro_ : String := ""
  /-- White space to carry to the next token when the context ends (an
  empty expansion keeps the white space before it). -/
  trail : Bool := false
  barrier : Bool := false
  /-- The tokens of an `#embed` directive (`St.embedAt`). -/
  embed : Bool := false
  deriving Inhabited

/-- A directory of the `#include` search list. -/
structure SearchDir where
  path : String
  sys : Bool
  deriving Inhabited, Repr, BEq

structure Limits where
  /-- Nested `#include` depth (as GCC's limit). -/
  maxIncludeDepth : Nat := 200
  /-- Tokens produced by all macro replacements together. -/
  maxExpansionTokens : Nat := 200000000
  /-- Bytes of preprocessed text; `Env.config` takes it from the environment
  (`--max-preprocessed-size`). -/
  maxOutputBytes : Nat := 64 * 1024 * 1024
  /-- Nested argument pre-expansion (an argument containing an invocation
  whose argument contains an invocation, and so on). -/
  maxNesting : Nat := 1000
  deriving Inhabited, Repr

/-- How `__has_*` queries are answered. -/
inductive QueryMode where
  /-- From what this frontend supports (`Features.lean`). -/
  | frontend
  /-- From a function, for example one that asks a host compiler; the
  agreement test uses it so that both preprocessors see the same
  answers. The argument is the query as text (`__has_attribute(x)`, or
  `defined(__has_feature)` for whether an operator exists). -/
  | custom (f : String → IO (Option Int))

instance : Inhabited QueryMode := ⟨.frontend⟩

/-- What the preprocessor asks of the world outside the translation unit:
the files it reads, and the answers to `__has_*` queries when they are not
the frontend's own. The actions are in `EST IO.Error ω`. With `ω =
IO.RealWorld` that is `IO`, so they can read the disk (`ioHost` in
`Preprocess/Internal.lean`); with `ω` left variable they can only use
mutable state, so the preprocessor run on them is pure (`runEST`; see
`Host.ofFiles` in `LeanCFrontend/Env.lean`). -/
structure Host (ω : Type) where
  /-- The contents of the regular file `path`: `none` if there is none (no
  such file, a directory, or a file that cannot be read). -/
  readFile : String → EST IO.Error ω (Option ByteArray)
  /-- Whether there is a regular file `path` (not a directory). -/
  fileExists : String → EST IO.Error ω Bool
  /-- The canonical name of the file `path`, which identifies it for
  `#pragma once` and include guards. -/
  realPath : String → EST IO.Error ω String
  /-- `__TIMESTAMP__` in the file `path`: a string literal, quotes
  included. -/
  timestamp : String → EST IO.Error ω String
  /-- The answerer of `__has_*` queries (`QueryMode.custom`), if not the
  frontend. -/
  query? : Option (String → EST IO.Error ω (Option Int)) := none
  /-- Told of each file query, once it is answered. -/
  onQuery : FileQuery → EST IO.Error ω Unit := fun _ => pure ()

/-- A host with no files. -/
instance : Inhabited (Host ω) :=
  ⟨{ readFile := fun _ => pure none, fileExists := fun _ => pure false, realPath := pure,
     timestamp := fun _ => pure unknownTimestamp }⟩

structure Config where
  dialect : Dialect
  target : Target
  /-- The `#include <...>` search list, deduplicated, in order. -/
  dirs : Array SearchDir := #[]
  limits : Limits := {}
  /-- `__DATE__`, `__TIME__`, with their quotes. -/
  date : String := "\"Jan  1 1970\""
  time : String := "\"00:00:00\""
  /-- Also return the output tokens. -/
  collect : Bool := false
  /-- Also return the provenance of the output tokens (`Provenance`). -/
  track : Bool := false
  /-- With `track`, also return the history of the macro table and the
  files read (`History`), for the reconstruction test. -/
  history : Bool := false
  /-- The elaboration profile rejects the libc builtins
  (`--reject=libc-builtin`), so `__has_builtin` is 0 for them, as in the
  external preprocessor's features header. -/
  noLibcBuiltins : Bool := false
  /-- The elaboration profile rejects the alloca builtins
  (`--reject=alloca`), so `__has_builtin` is 0 for them, as in the external
  preprocessor's features header. -/
  noAllocaBuiltins : Bool := false
  /-- The elaboration profile rejects atomics (`--reject=atomics`), so
  `__has_extension(c_atomic)` is 0, as in the external preprocessor's
  features header. -/
  noAtomics : Bool := false
  /-- The canonical identity of the frontend's features header
  (`Headers.featuresName` in the directory of the frontend's headers), or
  empty for none. The built-in preprocessor answers the feature queries
  itself, so an `#include` of that header is skipped, as if it had been
  read before (`#pragma once`), as the external preprocessor, which has
  read it through `-include`, skips it. -/
  featuresKey : String := ""
  /-- The directory of the frontend's own headers (`Env.frontendIncludeDir`),
  and the name it has in presumed file names (#290): a file read from
  `frontendDir/NAME` is presumed to be `frontendName/NAME`, so that line
  markers, positions and diagnostics do not depend on where the headers
  are cached (`$HOME`). The path read stays the real one (`FileState.path`,
  and the physical file of the spelling ranges, `FileState.ofid`). Empty:
  no renaming. -/
  frontendDir : String := ""
  frontendName : String := ""
  /-- Clang's elementwise minimum and maximum builtins are accepted
  (`Env.elementwiseBuiltins`), so `__has_builtin` is 1 for them
  (`Headers.elementwiseBuiltins`), as in the external preprocessor's
  features header. -/
  elementwiseBuiltins : Bool := false
  deriving Inhabited

namespace Config
def trigraphs (c : Config) : Bool := !c.dialect.gnu && c.dialect.std != .c23
def c23 (c : Config) : Bool := c.dialect.std == .c23
/-- `#elifdef`, `#elifndef` and `#embed`: C23, and GNU dialects as an
extension (as GCC). -/
def hasC23Directives (c : Config) : Bool := c.dialect.std == .c23 || c.dialect.gnu
end Config

structure Cond where
  /-- The current group is processed. -/
  active : Bool
  /-- A group of this conditional has been processed (or the conditional
  is inside a skipped group). -/
  taken : Bool
  sawElse : Bool := false
  /-- The `#if` (for diagnostics). -/
  tok : Tok
  deriving Inhabited

/-- The multiple-include optimisation: a file whose only content is one
`#ifndef X` ... `#endif` group need not be read again while `X` is
defined. -/
inductive MI where
  | start
  | inGuard (name : String)
  | closed (name : String)
  | invalid
  deriving Inhabited, BEq

inductive FileKind where
  | main
  | include
  | preinclude
  deriving Inhabited, BEq

structure FileState where
  /-- The file after translation phases 1 and 2. -/
  src : Src
  lp : LexPos
  /-- Presumed file id (`#line` can change it). -/
  fid : Nat
  /-- The name id of the path the file was read from, for spelling ranges
(`Tok.ofile`); `#line` does not change it. -/
  ofid : Nat := 0
  /-- The path as found (`dir/name`), for the directory of `#include "..."`. -/
  path : String
  /-- Canonical identity, for `#pragma once` and include guards. -/
  key : String
  delta : Int := 0
  sys : Bool := false
  /-- The physical line from which `delta`, `fid` and `sys` hold: the line
  after the last `#line` directive or line marker (1 without one). -/
  mapLine : Nat := 1
  /-- Index of the search directory where the file was found. -/
  dirIdx : Option Nat := none
  /-- With `Config.track`: the index of the file's bytes among the sources
  read (`St.trackSources`). -/
  source : Nat := 0
  conds : Array Cond := #[]
  mi : MI := .start
  kind : FileKind := .include
  /-- This reading of the file, a number of its own (`St.trackIncls`). -/
  inst : Nat := 0
  deriving Inhabited

/-- A presumed file that the text is presumed to be included from, and so
returns to (#538): GCC keeps one chain of these, which an `#include` and a
line marker with flag 1 extend (with the includer's presumed file, at the
line after the directive, or, for a directive that is the file's last
logical line, where GCC goes on there, `returnLine`, #568), a line marker
with flag 2 shortens (only when it names the file at the end of the
chain), and the end of an included file shortens too, resuming the
includer at the end of the chain, wherever line markers have left it. -/
structure Includer where
  fid : Nat
  sys : Bool
  /-- The presumed line the text returns to. -/
  line : Nat
  /-- `<command-line>`, the includer of a `-include` file: returning to it
  goes on at the main file's first line. -/
  cmdLine : Bool := false
  deriving Inhabited

/-- The parameters of `#embed` (C23 6.10.4.2 to 6.10.4.5). -/
structure EmbedParams where
  limit : Option Nat := none
  pfx : Array Tok := #[]
  sfx : Array Tok := #[]
  ifEmpty : Array Tok := #[]
  deriving Inhabited

/-- The parts of the preprocessor's state (`St.cold`) that change rarely
(once a directive, a file or a diagnostic). They are kept apart from the
rest so that rebuilding the state, which happens for every token, rebuilds
fewer fields (the compiled code touches every field of a structure it
rebuilds). `St` reads them through functions of the same names. -/
structure Cold (ω : Type) where
  cfg : Config
  host : Host ω
  macros : HashMap String Macro := {}
  /-- Directive lines written while looking ahead, to be written after the
  next token (they follow it in the source). -/
  deferred : Array (String × Tok × Option Tok) := #[]
  /-- The number of directive lines processed so far. -/
  directives : Nat := 0
  /-- Reading stops at the end of a file when no more than this many files
  are open (1: the main file; 2 while a `-include` file is read). -/
  floor : Nat := 1
  nesting : Nat := 0
  names : Array String := #[]
  nameIds : HashMap String Nat := {}
  /-- The bytes of the presumed file names (of `names`) that are not UTF-8
  (a `#line` file name), as `Str.encodeNonUtf8` spells them: `__FILE__`
  in such a file is a string literal with these bytes, which the output
  check refuses, as the host's is. -/
  nonUtf8Names : HashMap Nat String := {}
  diags : Array Diagnostic := #[]
  errors : Nat := 0
  counter : Nat := 0
  once : HashSet String := {}
  guards : HashMap String String := {}
  /-- The files read (`readFileCached`): none for a failed read, which is
  not an answer to whether the file exists (`fileExists`). -/
  contents : HashMap String (Option ByteArray) := {}
  realPaths : HashMap String String := {}
  poisoned : HashSet String := {}
  pushed : HashMap String (Array (Option Macro)) := {}
  answers : HashMap String (Option Int) := {}
  baseFile : String := ""
  /-- The presumed includers of the text being read, innermost last
  (`Includer`). -/
  includers : Array Includer := #[]
  /-- How far GCC's include depth is below the chain of presumed includers
  (#558): the end of an included file reached with an empty chain (after a
  line marker with flag 2 returned past the includer) adds one, as GCC
  counts it a return, below 0 too; and entering a file (`#include` or a line
  marker with flag 1) while it is not 0 takes one off instead of extending
  the chain, as such a file has no includer in GCC to return to. -/
  endsPastChain : Nat := 0
  /-- Inside the operands of a directive that GCC does not carry `_Pragma`
  out in (`#if`, `#include`, `#line` and line markers): a `_Pragma` is kept
  as an identifier. -/
  keepPragma : Nat := 0
  deriving Inhabited

/-- With `Config.track`: where the invocations of the output tokens end
(`Track.ends`, #634). -/
structure Ends where
  /-- The output tokens produced by an invocation that ends at a `)` in
  the file (`Provenance.ends`), in runs of consecutive output entries with
  the same place, three numbers each: the index of the first, and the
  presumed line and column of that `)` (line 0: none, for the entries up
  to the next run); a run lasts until the next one, or the end
  (`endRuns`). -/
  runs : Array Nat := #[]
  /-- The place of the name of the last outermost invocation read outside
  the replacement of an argument (`startOuter`), which every output token
  it produces has (`Tok.pfile`, `Tok.pline`, `Tok.pcol`), and where it ends
  so far: `line * 16777216 + col`, the presumed line and column of the
  latest closing `)` read from the file, in the presumed file of its name,
  of an invocation in its chain (its own, or that of a function-like macro
  whose name it produced, `#define F ID` and `F('a')`; 0: none, an
  object-like macro whose replacement invokes none from the file, or a
  column from 16777216; `noteEnd`). GCC 14 reports a diagnostic about an
  escape in a literal from the invocation there (`Provenance.ends`). -/
  file : Nat := 0
  line : Nat := 0
  col : Nat := 0
  stop : Nat := 0
  deriving Inhabited

/-- The provenance being recorded (`St.tr`, with `Config.track`), apart
from the rest of the state as `Cold` is. -/
structure Track where
  /-- With `Config.track`: for each output token, its column and its
  expansion record. -/
  trackCols : Array Nat := #[]
  trackExps : Array Nat := #[]
  /-- With `Config.track`: for each output token, its spelling range
(`Tok.ofile` and `Tok.origin` packed by `packSpell`, `Tok.obeg`,
`Tok.oend`). -/
  trackSpellFiles : Array Nat := #[]
  trackSpellBegs : Array Nat := #[]
  trackSpellEnds : Array Nat := #[]
  trackOuts : Array Nat := #[]
  /-- With `Config.track`: for each output token, its expansion site
  (`Tok.site`), for declaration provenance. -/
  trackSites : Array Nat := #[]
  /-- With `Config.track`: the pp-numbers and other characters produced by
  macro replacement from tokens spelled in an invocation's arguments
  (`Provenance.written`): the index of the output token and the presumed
  line and column of its spelling. -/
  trackWritten : Array (Nat × Nat × Nat) := #[]
  /-- With `Config.track`: where the invocations of the output tokens
  end (`Provenance.ends`, `Ends`): one field, which most tokens leave as
  it is, since every field is copied for each token. -/
  ends : Ends := {}
  /-- With `Config.track`: the sources of bytes read (`FileState.src`): the
  main file's buffer first, then each file read through the host, once per
  path; each with its name and its bytes (none for the standard input). -/
  trackSources : Array (String × Option ByteArray) := #[]
  /-- The index in `trackSources` of each path read through the host. -/
  trackSourceIds : HashMap String Nat := {}
  /-- With `Config.track`: the output tokens whose invocation is not in
  their `exp` (`Tok.brec`), with that record: the index of the output
  token and the record. -/
  trackDirect : Array (Nat × Nat) := #[]
  /-- With `Config.track`: where each directive starts, its `#`, in the
  order read (`packDir`). -/
  trackDirs : Array Nat := #[]
  /-- With `Config.history`: each change of the macro table, with the
  number of output entries (`trackOuts`) before the first token it can
  affect: while looking for the `(` after a function-like macro's name,
  the name, written after the change but decided before it, is counted
  too. -/
  macroLog : Array (Nat × String × Option Macro) := #[]
  /-- With `Config.track`: each change of the file being read, with the
  number of output entries before it: the physical file read from then on
  (`FileState.ofid`) and its reading (`FileState.inst`). -/
  trackIncls : Array (Nat × Nat × Nat) := #[]
  /-- The number of the next reading of a file. -/
  nextInst : Nat := 1
  /-- With `Config.track`: the output entries that an `#embed` directive
  made, `k0` to `k1` (exclusive), with the directive's physical range. -/
  trackEmbeds : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  /-- With `Config.track`: the output entries of the `#pragma` lines read
  while collecting the arguments of an invocation from the file, which
  are inside its range. -/
  argLines : Array Nat := #[]
  /-- The `)` that ended the last operand read (`operand`). -/
  lastClose : Option Tok := none
  deriving Inhabited

structure St (ω : Type) where
  cold : Cold ω
  tr : Track := {}
  ctxs : Array Ctx := #[]
  /-- For each macro, how many of its contexts are on `ctxs` (so that
  `disabled` does not search the stack, which a chain of macros makes as
  long as the chain). -/
  active : HashMap String Nat := {}
  /-- White space to apply to the next token read. -/
  pending : Bool := false
  files : Array FileState := #[]
  line : Array Tok := #[]
  lineIdx : Nat := 0
  /-- Collecting macro arguments or looking for `(`: do not leave the
  current file at its end. -/
  inArgs : Nat := 0
  /-- Macro-replacing an argument before substitution: `_Pragma` is not
  carried out but kept, so that it is carried out where the argument is
  substituted and rescanned (as GCC does). -/
  argPrescan : Nat := 0
  /-- Looking past a function-like macro name for `(` (`lookParen`). -/
  lookahead : Nat := 0
  /-- Expanding a `#if` line: `defined` and the `__has_include` operators
  are evaluated. -/
  inIf : Bool := false
  /-- While a `#if` line is expanded: for each outermost macro name, by its
  presumed file, line and column, where its invocation ends, the latest
  closing `)` written in the directive of an invocation that it reaches
  (`ID(ID('ab'))`, `#define F ID` and `F('ab')`). GCC 14 reports a
  diagnostic about a character constant from a macro there (#628). -/
  ifEnds : Array ((Nat × Nat × Nat) × (Nat × Nat)) := #[]
  /-- After a `#if` line is expanded: for each token of the result, where
  `ifEnds` put the end of its outermost invocation when the token was
  produced (none: a token spelled in the directive, or one from an
  object-like macro that reaches no closing `)` of the directive). GCC 14
  reports a diagnostic about a character constant from a macro there,
  before the rest of the line is read (#642). -/
  ifAts : Array (Option (Nat × Nat)) := #[]
  exps : Array ExpRec := #[default]
  work : Nat := 0
  w : Writer := {}
  outToks : Array Tok := #[]
  /-- With `Config.track`, while the tokens of an `#embed` directive are
  read: the directive's physical range (file, start, stop). -/
  embedAt : Option (Nat × Nat × Nat) := none
  /-- Preprocessing stopped (a fatal error or a resource limit). -/
  stopped : Bool := false
  deriving Inhabited

-- The fields of `St.cold` and `St.tr`, read as fields of `St`.
@[inline] def St.cfg (st : St ω) : Config := st.cold.cfg
@[inline] def St.host (st : St ω) : Host ω := st.cold.host
@[inline] def St.macros (st : St ω) : HashMap String Macro := st.cold.macros
@[inline] def St.deferred (st : St ω) : Array (String × Tok × Option Tok) := st.cold.deferred
@[inline] def St.directives (st : St ω) : Nat := st.cold.directives
@[inline] def St.floor (st : St ω) : Nat := st.cold.floor
@[inline] def St.nesting (st : St ω) : Nat := st.cold.nesting
@[inline] def St.names (st : St ω) : Array String := st.cold.names
@[inline] def St.nameIds (st : St ω) : HashMap String Nat := st.cold.nameIds
@[inline] def St.diags (st : St ω) : Array Diagnostic := st.cold.diags
@[inline] def St.errors (st : St ω) : Nat := st.cold.errors
@[inline] def St.counter (st : St ω) : Nat := st.cold.counter
@[inline] def St.once (st : St ω) : HashSet String := st.cold.once
@[inline] def St.guards (st : St ω) : HashMap String String := st.cold.guards
@[inline] def St.contents (st : St ω) : HashMap String (Option ByteArray) := st.cold.contents
@[inline] def St.realPaths (st : St ω) : HashMap String String := st.cold.realPaths
@[inline] def St.poisoned (st : St ω) : HashSet String := st.cold.poisoned
@[inline] def St.pushed (st : St ω) : HashMap String (Array (Option Macro)) := st.cold.pushed
@[inline] def St.answers (st : St ω) : HashMap String (Option Int) := st.cold.answers
@[inline] def St.baseFile (st : St ω) : String := st.cold.baseFile
@[inline] def St.includers (st : St ω) : Array Includer := st.cold.includers
@[inline] def St.trackCols (st : St ω) : Array Nat := st.tr.trackCols
@[inline] def St.trackExps (st : St ω) : Array Nat := st.tr.trackExps
@[inline] def St.trackSpellFiles (st : St ω) : Array Nat := st.tr.trackSpellFiles
@[inline] def St.trackSpellBegs (st : St ω) : Array Nat := st.tr.trackSpellBegs
@[inline] def St.trackSpellEnds (st : St ω) : Array Nat := st.tr.trackSpellEnds
@[inline] def St.trackOuts (st : St ω) : Array Nat := st.tr.trackOuts
@[inline] def St.trackSites (st : St ω) : Array Nat := st.tr.trackSites
@[inline] def St.trackWritten (st : St ω) : Array (Nat × Nat × Nat) := st.tr.trackWritten
@[inline] def St.trackEnds (st : St ω) : Array Nat := st.tr.ends.runs
@[inline] def St.trackSources (st : St ω) : Array (String × Option ByteArray) := st.tr.trackSources
@[inline] def St.trackSourceIds (st : St ω) : HashMap String Nat := st.tr.trackSourceIds
@[inline] def St.trackDirect (st : St ω) : Array (Nat × Nat) := st.tr.trackDirect
@[inline] def St.trackDirs (st : St ω) : Array Nat := st.tr.trackDirs
@[inline] def St.macroLog (st : St ω) : Array (Nat × String × Option Macro) := st.tr.macroLog
@[inline] def St.trackIncls (st : St ω) : Array (Nat × Nat × Nat) := st.tr.trackIncls
@[inline] def St.nextInst (st : St ω) : Nat := st.tr.nextInst
@[inline] def St.trackEmbeds (st : St ω) : Array (Nat × Nat × Nat × Nat × Nat) := st.tr.trackEmbeds
@[inline] def St.argLines (st : St ω) : Array Nat := st.tr.argLines
@[inline] def St.lastClose (st : St ω) : Option Tok := st.tr.lastClose

/-- The preprocessor's monad. With `ω = IO.RealWorld` it is `StateRefT St IO`. -/
abbrev PPM (ω : Type) := StateRefT' ω (St ω) (EST IO.Error ω)

/-- Raised to stop preprocessing after a fatal diagnostic. -/
def abortMessage : String := "lean-cfront: internal preprocessor stopped"

end LeanCFrontend.InternalCpp
