/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
# Unit tests of source fidelity (PLAN.md, *Source fidelity*)

* tokens carry their byte range in the lexed text, and, with the built-in
  preprocessor, their spelling range in the source file, or for a pasted,
  stringised or predefined-macro token the range of what made it;
* syntax tree nodes record their first and last tokens, and parentheses
  are `paren` nodes;
* the structural round trip erases `paren` nodes, so `1[p]`, printed as
  `(1)[p]`, still round-trips;
* the elaborator looks through `paren`: a program with redundant
  parentheses elaborates to the same AST as without them.
-/

namespace LeanCFrontendTests.FidelityTests

open LeanCFrontend LeanCFrontend.Syntax

/-! ## Token ranges -/

/-- The bytes `a` to `b` of `s`, as a string. -/
def slice (s : String) (a b : Nat) : String :=
  String.fromUTF8? (s.toUTF8.extract a b) |>.getD "<invalid>"

/-- Lexed text: each token's range in the text is its spelling. -/
def textRanges : List TestCase :=
  let src := "int  x = (12) +y;\n# 7 \"h.c\"\nchar *s = \"a\\n\";\n"
  let (toks, _) := lex Dialect.default "t.c" src
  let spelled := (toks.filter (·.kind != .eof)).toList.map fun t => slice src t.start t.stop
  [checkEq "each token's range in the lexed text is its spelling" spelled
    ["int", "x", "=", "(", "12", ")", "+", "y", ";", "char", "*", "s", "=", "\"a\\n\"", ";"]]

/-- A source with a macro, a paste, a stringising, `__LINE__`, a predefined
macro and a spliced constant. -/
def ppSource : String :=
  "#define ONE 1\n#define CAT(a, b) a ## b\n#define STR(x) # x\n" ++
  "int v = ONE + 2;\nint CAT(fo, o) = 3;\nconst char *s = STR(hi);\n" ++
  "int l = __LINE__;\nint m = __x86_64__;\nint sp = 4\\\n2;\n"

/-- The built-in preprocessor's tokens for `src`, through the frontend's
handoff. -/
def ppTokensOf (src : String) (macros : Array MacroOption := #[]) :
    Array Token × Option TokenOrigins :=
  let env := { Env.x86_64LinuxGlibc #[] with macros }
  let r := InternalCpp.runPure env "main.c" src.toUTF8 (track := true)
  let (toks, _, o) := lexPreprocessed Dialect.default "main.c" r.text r.provenance
  (toks.filter (·.kind != .eof), o)

def ppTokens : Array Token × Option TokenOrigins := ppTokensOf ppSource

/-- Each token of `src`: its spelling, its spelling range's text in the
source (when the range is in `main.c`), its origin, and whether a macro
produced it. -/
def ppViewOf (src : String) (macros : Array MacroOption := #[]) :
    List (String × String × SpellKind × Bool) :=
  let (toks, o?) := ppTokensOf src macros
  toks.toList.map fun t =>
    let spelt := Print.tokKind t.kind
    match o? with
    | some o => match o.spelling? t with
      | some r =>
        (spelt, (if r.file == "main.c" then slice src r.start r.stop else "-"), r.origin, o.exp t != 0)
      | none => (spelt, "-", .spelled, false)
    | none => (spelt, "no origins", .spelled, false)

def ppView : List (String × SpellKind × Bool) := (ppViewOf ppSource).map (·.2)

def ppRanges : List TestCase :=
  let v := ppView
  let has (x : String × SpellKind × Bool) := v.contains x
  [check "every token has a spelling range in the source" (v.all (·.1 != "-")) (reprStr v),
   check "a token from a replacement list is spelled in the definition"
     (has ("1", .spelled, true)) (reprStr v),
   check "a spelled token has its range" (has ("int", .spelled, false) && has ("+", .spelled, false)),
   check "a pasted token has the range of the operator and its operands"
     (has ("a ## b", .pasted, true)) (reprStr v),
   check "a stringised token has the range of '#' and its parameter"
     (has ("# x", .stringised, true)) (reprStr v),
   check "__LINE__ has the range of the macro name" (has ("__LINE__", .predefined, false)) (reprStr v),
   check "a predefined macro's token has the range of the macro name"
     (has ("__x86_64__", .predefined, true)) (reprStr v),
   check "a spliced token's range includes the splice" (has ("4\\\n2", .spelled, false)) (reprStr v),
   check "a pasted token's range is from the first operand of its chain"
     (has ("a ## b", .pasted, true)) (reprStr v)]

/-- A macro argument's tokens keep their spelling at the invocation. -/
def argRanges : List TestCase :=
  let src := "#define ID(x) x\nint ID(fo) = 3;\n"
  let (toks, o?) := ppTokensOf src
  let fo := toks.find? (·.kind == .ident "fo")
  let r := fo.bind fun t => o?.bind (·.spelling? t)
  [checkEq "a substituted argument's range is its spelling at the call"
     (r.map fun r => (slice src r.start r.stop, slice src (r.start - 3) (r.stop + 1), r.origin))
     (some ("fo", "ID(fo)", .spelled)),
   check "the argument's token came from the expansion"
     ((fo.map fun t => (o?.map (·.exp t)).getD 0).getD 0 != 0)]

/-- Pastes: the range of the paste in the replacement list that made the
token, with whole `__VA_OPT__ ( ... )` operands, and for a command-line
macro the range of its name where it is used. -/
def pasteRanges : List TestCase :=
  let chain := "#define AB a ## b\n#define CAT(x, y) x ## y\n#define W(x, y) CAT(x, y)\nint W(AB, c);\n"
  let vaopt := "#define V(a, ...) a ## __VA_OPT__(b)\nint V(x, 1);\n"
  [checkEq "a pasted operand from another macro is not part of this paste's chain"
     ((ppViewOf chain).find? (·.1 == "abc") |>.map (·.2.1)) (some "x ## y"),
   checkEq "a __VA_OPT__ operand of ## is in the range whole"
     ((ppViewOf vaopt).find? (·.1 == "xb") |>.map (·.2.1)) (some "a ## __VA_OPT__(b)"),
   checkEq "a paste in a command-line macro has the range of the macro's name"
     ((ppViewOf "int n = NUM;\n" #[.define "NUM=1##2"]).find? (·.1 == "12") |>.map (·.2))
     (some ("NUM", .pasted, true))]

/-- A constant the lexer rejects is still the preprocessor's one token, with
its range: `08` (no constant) is an error, and a token with its range all
the same (`Syntax.errorConstant`, #583), and so is `1\u00e9`, one pp-number
with an invalid suffix, as in GCC (#591; the lexer used to split it in two,
which then had no range). -/
def joinRanges : List TestCase :=
  let both := ppViewOf "int a = 08; int b = 1\\u00e9 + 1\\u00ee+2;\n"
  let first := ppViewOf "int a = 08; int c;\n"
  [checkEq "every token's range is its own spelling"
     (both.map fun (t, r, _) => (t, r))
     [("int", "int"), ("a", "a"), ("=", "="), ("0", "08"), (";", ";"), ("int", "int"), ("b", "b"),
      ("=", "="), ("0", "1\\u00e9"), ("+", "+"), ("0", "1\\u00ee+2"), (";", ";")],
   checkEq "a rejected constant has its range, and leaves the other tokens theirs"
     (first.map fun (t, r, _) => (t, r))
     [("int", "int"), ("a", "a"), ("=", "="), ("0", "08"), (";", ";"), ("int", "int"), ("c", "c"),
      (";", ";")]]

/-- With `--cpp=external`-style text there is no spelling range. -/
def noSpellingFromText : List TestCase :=
  let (toks, _) := lex Dialect.default "t.c" "int x;\n"
  [check "lexed text gives no provenance" (toks.all (·.pp == 0))]

/-! ## Spans of syntax tree nodes -/

/-- The tokens `first` to `last` of `l`, printed with spaces between them. -/
def textOf (toks : Array Token) (l : Loc) : String :=
  " ".intercalate ((toks.extract l.first (l.last + 1)).toList.map (Print.tokKind ·.kind))

def parsed (src : String) : TranslationUnit × Array Token :=
  let (toks, _) := lex Dialect.default "t.c" src
  let (tu, _, toks) := parseFull Dialect.default toks
  (tu, toks)

/-- The statements of the body of the first function definition. -/
def bodyOf (tu : TranslationUnit) : Array Stmt :=
  match tu.decls.find? (· matches .func _) with
  | some (.func f) => match f.body with
    | .compound _ items => items.filterMap fun | .stmt s => some s | .decl _ => none
    | _ => #[]
  | _ => #[]

def spans : List TestCase :=
  let (tu, toks) := parsed "int f(int a, int b, int c) { return (a + b) * c; }\nint (*fp)(void), x[2] = {1, [1] = 2};\n"
  let ret := (bodyOf tu)[0]?.getD default
  let e := match ret with
    | .return _ (some e) => e
    | _ => default
  let inner := match e with
    | .binary _ _ l _ => l
    | _ => default
  let decl := tu.decls[1]?.getD default
  let (d0, d1) : Option Declarator × Option InitDeclarator := match decl with
    | .decl (.mk _ _ is) => (is[0]?.map fun | .mk _ _ d _ _ _ => d, is[1]?)
    | _ => (none, none)
  [checkEq "a statement spans its keyword to its ';'" (textOf toks ret.loc) "return ( a + b ) * c ;",
   checkEq "an operator node spans its operands" (textOf toks e.loc) "( a + b ) * c",
   check "parentheses are kept as a node" (inner matches .paren ..),
   checkEq "a paren node spans its parentheses" (textOf toks inner.loc) "( a + b )",
   checkEq "a function definition spans its specifiers to its body"
     (textOf toks (tu.decls[0]?.getD default).loc) "int f ( int a , int b , int c ) { return ( a + b ) * c ; }",
   checkEq "a declarator spans its parentheses and suffixes"
     ((d0.bind (·.loc?)).map (textOf toks)) (some "( * fp ) ( void )"),
   checkEq "an init-declarator spans its initialiser"
     (d1.map (textOf toks ·.loc)) (some "x [ 2 ] = { 1 , [ 1 ] = 2 }"),
   checkEq "a declaration spans its ';'" (textOf toks decl.loc)
     "int ( * fp ) ( void ) , x [ 2 ] = { 1 , [ 1 ] = 2 } ;"]

/-- Every location of an expression lies within the location of the
expression that contains it, and its tokens are in order. -/
partial def nested (outer : Loc) (e : Expr) : Bool :=
  let l := e.loc
  let ok := outer.first ≤ l.first && l.first ≤ l.last && l.last ≤ outer.last
  ok && match e with
    | .binary _ _ a b | .assign _ _ a b | .comma _ a b | .index _ a b => nested l a && nested l b
    | .cond _ c a b => nested l c && nested l a && nested l b
    | .unary _ _ x | .paren _ x | .postInc _ x | .postDec _ x | .member _ x _ | .arrow _ x _
    | .sizeofExpr _ x | .cast _ _ x | .extension _ x => nested l x
    | .call _ f as => nested l f && as.all (nested l)
    | _ => true

/-- Spans index the tokens in their order in the stream, lifted pragmas
included. -/
def pragmaSpans : List TestCase :=
  let (tu, toks) := parsed "void f(void) {\n  int x;\n#pragma foo\n}\nint y;\n"
  let body := match tu.decls[0]? with
    | some (.func f) => f.body
    | _ => default
  let pragma? : Option Loc := match body with
    | .compound _ items => items.findSome? fun (i : BlockItem) => match i with
      | .stmt (.pragma l _) => some l
      | _ => none
    | _ => none
  [checkEq "a lifted pragma's span is its token"
     ((pragma?.map fun l => (toks[l.first]?.map (·.kind))).join) (some (TokKind.pragma "foo")),
   check "a lifted pragma lies within the block that holds it"
     ((pragma?.map fun l => body.loc.first < l.first && l.last < body.loc.last).getD false),
   checkEq "a declaration after a lifted pragma spans its own tokens"
     ((tu.decls[1]?.map fun d => textOf toks d.loc)) (some "int y ;")]

/-- A declaration after `__extension__` starts at it, but is located (for
diagnostics) at its own first token. -/
def extensionSpans : List TestCase :=
  let (tu, toks) := parsed ("__extension__ int a;\nvoid f(void) { __extension__ int b; " ++
    "for (__extension__ int i = 0; ;) ; }\nstruct S { __extension__ int m; };\n")
  let file := tu.decls[0]?.getD default
  let items := match tu.decls[1]? with
    | some (.func f) => match f.body with
      | .compound _ items => items
      | _ => #[]
    | _ => #[]
  let blockDecl := items.findSome? fun (i : BlockItem) => match i with
    | .decl d => some d.loc
    | _ => none
  let forDecl := items.findSome? fun (i : BlockItem) => match i with
    | .stmt (.for _ i _ _ _) => i.loc?
    | _ => none
  let member := match tu.decls[2]? with
    | some (.decl (.mk _ specs _)) => specs.findSome? fun (sp : DeclSpec) => match sp with
      | .type (.struct _ (.mk _ _ _ (some ms) _ _)) => ms[0]?.map StructMember.loc
      | _ => none
    | _ => none
  [checkEq "at file scope" (textOf toks file.loc) "__extension__ int a ;",
   checkEq "... located at its specifiers" file.loc.pos.col 15,
   checkEq "in a block" (blockDecl.map (textOf toks)) (some "__extension__ int b ;"),
   checkEq "in a for statement's first clause" (forDecl.map (textOf toks))
     (some "__extension__ int i = 0 ;"),
   checkEq "in a member list" (member.map (textOf toks)) (some "__extension__ int m ;")]

/-- The end-of-file token added to a stream without one has no range and
no provenance. -/
def eofSpan : List TestCase :=
  let (toks, _) := lex Dialect.default "t.c" "int x;"
  let (_, _, all) := parseFull Dialect.default ((toks.filter (·.kind != .eof)).map fun t => { t with pp := 7 })
  [checkEq "an added end of file has no range or provenance"
     (all.back?.map fun t => (t.kind, t.stop, t.pp)) (some (.eof, 0, 0))]

/-- The brackets of array sizes and parameter lists, `[*]` and `...`. -/
def suffixSpans : List TestCase :=
  let (tu, toks) := parsed "int f(...);\nint g(int n, int a[*], int b[n + 1]);\n"
  let dd (i : Nat) : DirectDecl := match tu.decls[i]? with
    | some (.decl (.mk _ _ is)) => match (is[0]? : Option InitDeclarator) with
      | some (.mk _ _ (.mk _ d) _ _ _) => d
      | _ => .abstract
    | _ => .abstract
  let params (d : DirectDecl) : Array DirectDecl := match d with
    | .func _ _ (.prototype ps _) _ => ps.map fun (p : ParamDecl) => match p with | .mk _ _ (.mk _ d) _ => d
    | _ => #[]
  let g := params (dd 1)
  [checkEq "a parameter list's brackets" ((dd 0).suffix? toks |>.map (textOf toks)) (some "( ... )"),
   checkEq "the ... of a C23 variadic list" ((dd 0).ellipsis? toks |>.map (textOf toks)) (some "..."),
   checkEq "[*]" ((g[1]?.bind (·.arrayStar? toks)).map (textOf toks)) (some "*"),
   checkEq "an array size's brackets" ((g[2]?.bind (·.suffix? toks)).map (textOf toks)) (some "[ n + 1 ]"),
   checkEq "the brackets of a parameter list with parameters"
     ((dd 1).suffix? toks |>.map (textOf toks)) (some "( int n , int a [ * ] , int b [ n + 1 ] )")]

/-- The specifier around an attribute, and its arguments' parentheses. -/
def attrSpans : List TestCase :=
  let (toks, _) := lex { std := .c23, gnu := true } "t.c"
    "int __attribute__((aligned(8), unused)) x [[gnu::aligned(16), maybe_unused]];\n"
  let (tu, _, toks) := parseFull { std := .c23, gnu := true } toks
  let attrs := tu.nodes.toList.filterMap fun (_, n) => match n with
    | .attribute a => some a
    | _ => none
  [checkEq "the specifiers" (attrs.map fun a => (a.wrapper? toks).map (textOf toks))
     [some "__attribute__ ( ( aligned ( 8 ) , unused ) )", some "__attribute__ ( ( aligned ( 8 ) , unused ) )",
      some "[ [ gnu :: aligned ( 16 ) , maybe_unused ] ]", some "[ [ gnu :: aligned ( 16 ) , maybe_unused ] ]"],
   checkEq "the arguments" (attrs.map fun a => (a.args? toks).map (textOf toks))
     [some "( 8 )", none, some "( 16 )", none]]

def nestedSpans : List TestCase :=
  let (tu, _) := parsed "int g(int); int h(int *p, int n) { return n ? -(p[1]) + g((n, 2)) : (int)sizeof (p->x), *p = (n = 3); }"
  let es := (bodyOf tu).filterMap fun | .return _ (some e) => some e | _ => none
  [check "operand spans lie within their operators'" (es.size == 1 && es.all fun e => nested e.loc e)]

/-! ## The structural round trip -/

def roundTrip : List TestCase :=
  let rt (src : String) :=
    let (tu, ds) := parseText Dialect.default "t.c" src
    if !ds.isEmpty then some s!"the source does not parse: {ds.map (·.id)}"
    else checkRoundTrip Dialect.default tu
  [checkEq "1[p], printed as (1)[p], round-trips" (rt "int *p; int f(void) { return 1[p]; }") none,
   checkEq "(1)[p] round-trips" (rt "int *p; int f(void) { return (1)[p]; }") none,
   checkEq "redundant parentheses round-trip"
     (rt "int a, b; int f(void) { return ((a)) * (b + (1)) - (a ? (b) : 2); }") none,
   check "erasing removes paren nodes"
     ((parseText Dialect.default "t.c" "int x = ((1));").1.eraseParens ==
       (parseText Dialect.default "t.c" "int x = 1;").1)]

/-! ## The elaborator looks through `paren` -/

/-- The JSON encoding of the elaborated program, or the diagnostics. -/
def elabJson (src : String) : String :=
  let opts : Options := {}
  let (tu, pd) := parseText opts.dialect "t.c" src
  let (p, ds) := Elab.elaborate opts {} tu
  if (pd ++ ds).any (·.severity == .error) then
    "errors: " ++ ", ".intercalate ((pd ++ ds).toList.map (·.id))
  else Ast.JsonCodec.encodeString p

/-- `src` with every `⟪` and `⟫` replaced by parentheses, and without them,
elaborate to the same program. -/
def samePrograms (name src : String) : TestCase :=
  let with_ := src.replace "⟪" "(" |>.replace "⟫" ")"
  let without := src.replace "⟪" " " |>.replace "⟫" " "
  { name, run := pure <|
      let a := elabJson with_
      let b := elabJson without
      if a.startsWith "errors" then some s!"with parentheses: {a}"
      else if a == b then none else
        let i := ((List.range (min a.length b.length)).find? fun i => a.toList[i]! != b.toList[i]!).getD 0
        some s!"the programs differ: {(a.drop (i - 80)).take 200} / {(b.drop (i - 80)).take 200}" }

def elabIgnoresParen : List TestCase :=
  [samePrograms "lvalues, function designators and null pointer constants"
     "int x; int f(int); int *p; int g(void) { ⟪x⟫ = 1; ⟪⟪f⟫⟫(2); p = ⟪0⟫; ⟪*p⟫ += ⟪x⟫; return ⟪f⟫(⟪x⟫); }",
   samePrograms "a parenthesised string literal initialises an array"
     "char s[] = ⟪\"ab\"⟫; char t[4] = ⟪⟪\"c\"⟫⟫;",
   samePrograms "sizeof, address-of and member access"
     "struct S { int a; } s; unsigned long n = sizeof ⟪s⟫; int *q = &⟪s.a⟫; int g(void) { return (⟪&s⟫)->a + ⟪s⟫.a; }",
   samePrograms "builtins called through parentheses"
     "long g(long a) { return ⟪__builtin_expect⟫(a, 1) + __builtin_constant_p(⟪a⟫); } double d = __builtin_nan(⟪\"\"⟫);",
   samePrograms "a parenthesised compound literal initialises an object (GNU)"
     "struct P { int x, y; }; struct P q = ⟪(struct P){1, 2}⟫;",
   samePrograms "constant expressions and bit-fields"
     "enum { A = ⟪1⟫ << ⟪2⟫ }; struct B { unsigned f : ⟪3⟫; } b; int a[⟪A⟫]; _Static_assert(⟪A == 4⟫, \"\");"]

/-! ## Invocation ranges, pragmas and source pieces (milestone 17, second slice) -/

/-- A translation unit preprocessed by the built-in preprocessor, with the
history, and parsed with the contexts of its tokens. `files` are the other
files, by name. -/
structure Parsed where
  src : String
  tu : TranslationUnit
  toks : Array Token
  origins : TokenOrigins
  log : ParseLog
  diags : Array Diagnostic

def ppParsed (src : String) (files : List (String × String) := []) (d := Dialect.default) :
    Option Parsed := do
  let fs : FileMap := files.foldl (init := {}) fun m (n, c) => m.insert n { contents := c.toUTF8 }
  let env := { Env.x86_64LinuxGlibc #[] with files := fs, dialect := d }
  let r := InternalCpp.runPure env "main.c" src.toUTF8 (track := true) (history := true)
  let (toks, lds, o) := lexPreprocessed d "main.c" r.text r.provenance
  let o ← o
  let (tu, pds, toks, log) := parseLogged d toks
  let ds := r.diagnostics ++ TokenOrigins.annotate (some o) (lds.map (lexDiagnostic {}) ++ pds)
  return { src, tu, toks, origins := o, log, diags := ds }

/-- The bytes of a piece, from `src` (the main file) or `files`. -/
def pieceText (src : String) (files : List (String × String)) (p : SourcePiece) : String :=
  let text := if p.file == "main.c" then src else ((files.lookup p.file).getD "")
  slice text p.start p.stop

/-- The pieces of every node whose tokens' kinds, printed, are `what`. -/
def piecesOf (q : Parsed) (files : List (String × String)) (what : String) :
    List (List (String × String)) :=
  (q.tu.nodes.toList.filter fun (l, _) => textOf q.toks l == what).map fun (l, _) =>
    match q.origins.pieces q.toks l.first l.last with
    | some ps => ps.toList.map fun p =>
      (match p.kind with
       | .spelled => "file"
       | .invocation m _ => m
       | .embed => "embed", pieceText q.src files p)
    | none => [("none", "")]

/-- The reconstruction test on a source: none if it passes (and re-parses
at least `minReparsed` nodes). -/
def recon (src : String) (files : List (String × String) := []) (minReparsed := 1)
    (d := Dialect.default) : Option String :=
  match ppParsed src files d with
  | none => some "no provenance"
  | some q =>
    if q.diags.any (·.severity == .error) then some s!"the source is rejected: {q.diags.map (·.render)}"
    else
      let r := Reconstruct.checkBuiltin d q.tu q.toks q.log q.origins
      if r.failures > 0 then some s!"{r.errors}"
      else if r.stats.reparsed < minReparsed then some s!"only {r.stats.reparsed} nodes re-parsed"
      else none

def fidelitySource : String :=
  "#define ONE 1\n#define CAT(a, b) a ## b\n#define STR(x) # x\n#define ID(x) x\n" ++
  "#define F G\n#define G(x) (x + 1)\n" ++
  "int CAT(fo, o) = 3;\nconst char *s = STR(hi);\nint l = __LINE__;\n" ++
  "int arr[] = {\n#include \"inc.h\"\n};\n" ++
  "int g(int y) { return ONE + 2; }\nint h(int y) { return ID(42) + F(y); }\n"

def incFiles : List (String × String) := [("inc.h", "1, 2,\n3\n")]

def pieceTests : List TestCase :=
  match ppParsed fidelitySource incFiles with
  | none => [check "the source preprocesses" false]
  | some q =>
    let ps := piecesOf q incFiles
    [checkEq "a pasted token's node is the invocation (the declarator and its direct declarator)"
       (ps "foo") [[("CAT", "CAT(fo, o)")], [("CAT", "CAT(fo, o)")]],
     checkEq "a stringised token's node is the invocation" (ps "\"hi\"") [[("STR", "STR(hi)")]],
     checkEq "a direct __LINE__ has an invocation of its own" (ps "9") [[("__LINE__", "__LINE__")]],
     checkEq "macro and file pieces: return ONE + 2;" (ps "return 1 + 2 ;")
       [[("file", "return"), ("ONE", "ONE"), ("file", "+ 2;")]],
     check "... and that statement is not exact"
       ((q.tu.nodes.toList.find? fun (l, _) => textOf q.toks l == "return 1 + 2 ;").all fun (l, _) =>
         (q.origins.exact? q.toks l.first l.last).isNone),
     checkEq "an #include inside an initialiser: pieces from both files"
       (ps "{ 1 , 2 , 3 }") [[("file", "{"), ("file", "1, 2,\n3"), ("file", "}")]],
     check "... which are of two files"
       ((q.tu.nodes.toList.find? fun (l, _) => textOf q.toks l == "{ 1 , 2 , 3 }").any fun (l, _) =>
         match q.origins.pieces q.toks l.first l.last with
         | some ps => ps.size == 3 && ps[0]!.file == "main.c" && ps[1]!.file == "inc.h"
         | none => false),
     checkEq "an invocation's range runs through its ')'" (ps "42") [[("ID", "ID(42)")]],
     checkEq "arguments past the end of the outermost invocation extend it (F, then G(y))"
       (ps "( y + 1 )") [[("F", "F(y)")]],
     checkEq "... also for the argument token" (ps "y").getLast? (some [("F", "F(y)")]),
     checkEq "the chain of invocations, innermost first, with their ranges"
       ((q.toks.find? (·.kind == .punct .plus)).map fun t => ((q.origins.invocations t).map (·.macro)).toList)
       (some []),
     checkEq "the chain through F and G"
       (((q.toks.filter (Print.tokKind ·.kind == "1")).back?.map fun t =>
          (q.origins.invocations t).toList.map fun i => (i.macro, slice q.src i.start i.stop)))
       (some [("G", "G"), ("F", "F(y)")])]

def pragmaTests : List TestCase :=
  let src := "#pragma pack(push, 1)\nstruct S { char c; int i; };\n#define P _Pragma(\"pack(pop)\")\n" ++
    "_Pragma(\"pack(push, 2)\") struct T { char c; };\nP\n"
  match ppParsed src with
  | none => [check "the source preprocesses" false]
  | some q =>
    let prags := q.toks.filter (·.kind matches .pragma _)
    let view := prags.toList.map fun t =>
      match q.origins.spelling? t with
      | some r => (slice src r.start r.stop, r.origin.name,
                   (q.origins.outermost? t).map (fun i => (i.macro, slice src i.start i.stop)))
      | none => ("-", "-", none)
    [checkEq "pragma tokens: the directive, the _Pragma invocation, and one from a macro" view
       [("#pragma pack(push, 1)", "spelled", none),
        ("_Pragma(\"pack(push, 2)\")", "pragma", some ("_Pragma", "_Pragma(\"pack(push, 2)\")")),
        ("_Pragma(\"pack(pop)\")", "pragma", some ("P", "P"))],
     checkEq "a pragma's expansion record does not give diagnostics notes"
       (prags.toList.map fun t => q.origins.byPos.get.contains (t.pos.file, t.pos.offset)) [false, false, false],
     checkEq "the reconstruction test passes with pragmas" (recon src) none]

/-- A direct `__LINE__` has a record that diagnostics do not see. -/
def lineDiagnostics : List TestCase :=
  match ppParsed "int x = __LINE__ __LINE__;\n" with
  | none => [check "the source preprocesses" false]
  | some q =>
    [checkEq "an error at a direct __LINE__ has no expansion note"
       ((q.diags.filter (·.severity == .error)).toList.map fun d => (d.notes.length, d.expansion.length))
       [(0, 0)],
     check "... and its token has an invocation"
       ((q.toks.filter (·.kind matches .int ..)).all fun t => (q.origins.outermost? t).isSome)]

/-- A lexer diagnostic about a token produced by macro replacement has the
token's column and its expansion chain, as a parser diagnostic there has
(#583), whether or not the lexer made a token of it (a stray character is
dropped). -/
def lexDiagnostics : List TestCase :=
  let view (src : String) : List (String × Nat × Nat × List String × List String) :=
    match ppParsed src with
    | none => [("does not preprocess", 0, 0, [], [])]
    | some q => (q.diags.filter (·.severity == .error)).toList.map fun d =>
      (d.id, (d.range.map (·.start.line)).getD 0, (d.range.map (·.start.col)).getD 0,
       d.expansion.map (·.macro), d.notes.map (·.message))
  [checkEq "a bad number from a macro, alone, with its chain"
     (view "#define BAD 08\nint n = BAD;\n")
     [("lex.bad-number", 2, 9, ["BAD"], ["in expansion of macro 'BAD'"])],
   checkEq "at the macro's column, not the expanded text's"
     (view "#define BAD   08\nint n =    BAD;\n")
     [("lex.bad-number", 2, 12, ["BAD"], ["in expansion of macro 'BAD'"])],
   checkEq "through two macros"
     (view "#define N 1abc\n#define M N\nint n = M;\n")
     [("lex.bad-suffix", 3, 9, ["N", "M"], ["in expansion of macro 'N'", "in expansion of macro 'M'"])],
   checkEq "a stray character from a macro, which makes no token"
     (view "#define AT @\nint n AT;\n")
     [("lex.stray-character", 2, 7, ["AT"], ["in expansion of macro 'AT'"])],
   checkEq "an empty character constant from a macro"
     (view "#define E ''\nint c = E;\n")
     [("lex.empty-char", 2, 9, ["E"], ["in expansion of macro 'E'"])],
   checkEq "a bad escape from a macro"
     (view "#define Q '\\q'\nint c = Q;\n")
     [("lex.bad-escape", 2, 9, ["Q"], ["in expansion of macro 'Q'"])],
   -- In a string literal, at the token after it and the literals
   -- concatenated with it, where GCC 14 reports it (#625): with that
   -- token's place, its chain (none for a source token after a literal
   -- from a macro) and its line (after a splice in the literal, where the
   -- text has that token on the literal's line).
   checkEq "a bad escape in a literal, at the token after it"
     (view "const char *s =   \"ab\\q\" \"\\x\";\n#define S \"cd\\q\"\nconst char *t = S;\n")
     [("lex.bad-escape", 1, 30, [], []), ("lex.bad-escape", 1, 30, [], []),
      ("lex.bad-escape", 3, 18, [], [])],
   checkEq "a bad escape after a splice in a literal"
     (view "const char *s = \"a\\\n\\q\";\n")
     [("lex.bad-escape", 2, 4, [], [])],
   checkEq "a bad escape in a literal from a macro, before a token from a macro"
     (view "#define S \"cd\\q\"\n#define SEMI ;\nconst char *t = S SEMI\n")
     [("lex.bad-escape", 3, 19, ["SEMI"], ["in expansion of macro 'SEMI'"])],
   checkEq "a universal character name inside a macro's pp-number"
     (((view "#define BAD 1\\u00e9\nint n = BAD;\n").filter (·.1.startsWith "lex.")).map
       fun (i, l, c, e, _) => (i, l, c, e))
     [("lex.bad-suffix", 2, 9, ["BAD"])],
   checkEq "a bad number in a macro's argument"
     ((view "#define F(x) x\nint n = F(08);\n").map fun (i, l, _, e, _) => (i, l, e))
     [("lex.bad-number", 2, ["F"])],
   checkEq "a bad number written directly has no chain"
     (view "int n = 08;\n") [("lex.bad-number", 1, 9, [], [])]]

/-- The escape diagnostics of #625's programs through the entry points for
preprocessed text: `Syntax.parseTextFullWithProvenance` with the built-in
preprocessor's provenance gives GCC 14's places, as the frontend's own run
does; without it, which is `Syntax.parseTextFull`, the places are those of
the text (the token after the literal, in it). -/
def entryPoints : List TestCase :=
  let pre (src : String) : InternalCpp.Result :=
    InternalCpp.runPure { Env.x86_64LinuxGlibc #[] with dialect := Dialect.default } "main.c" src.toUTF8
      (track := true)
  let shown (ds : Array Diagnostic) : List (String × Nat × Nat × List String) :=
    (ds.filter (·.severity == .error)).toList.map fun d =>
      (d.id, (d.range.map (·.start.line)).getD 0, (d.range.map (·.start.col)).getD 0, d.notes.map (·.message))
  let run (src : String) (prov : Bool) :=
    let r := pre src
    shown (Syntax.parseTextFullWithProvenance Dialect.default "main.c" r.text
      (if prov then r.provenance else none)).2.1
  let full (src : String) := shown (Syntax.parseTextFull Dialect.default "main.c" (pre src).text).2.1
  let fromMacro := "#define S \"ab\\q\"\nint main(void) { return S[0]; }\n"
  let spliced := "int main(void) { const char *s = \"aaaa\\\nbbbb\\x\"; return 0; }\n"
  let beforeMacro := "#define SEMI ;\nconst char *s = \"\\q\" SEMI\n"
  let inArg := "#define ID(x) x\nint c = ID('\\q');\n"
  let multiLine := "#define ID(x) x\n#define FIRST(x) x[0]\nint c = ID(\n  FIRST(\"\\q\")\n  ) ;\n"
  let beforePragma := "#define ID(x) x\nchar a[] = ID(\"\\q\")\n#pragma pack(1)\n;\n"
  [checkEq "a literal from a macro, with the provenance: GCC 14's 2:26"
     (run fromMacro true) [("lex.bad-escape", 2, 26, [])],
   checkEq "a literal from a macro, without the provenance: in the text"
     (run fromMacro false, full fromMacro) ([("lex.bad-escape", 2, 31, [])], [("lex.bad-escape", 2, 31, [])]),
   checkEq "a spliced literal, with the provenance: GCC 14's 2:8"
     (run spliced true) [("lex.bad-escape", 2, 8, [])],
   -- The token after it is written on its own line, so that the text
   -- gives it (#628).
   checkEq "a spliced literal, without the provenance: GCC 14's 2:8 too"
     (run spliced false, full spliced) ([("lex.bad-escape", 2, 8, [])], [("lex.bad-escape", 2, 8, [])]),
   checkEq "before a token from a macro, with the provenance: its notes"
     (run beforeMacro true) [("lex.bad-escape", 2, 22, ["in expansion of macro 'SEMI'"])],
   -- From a function-like macro's invocation: at its closing `)`, with the
   -- macros' notes, as GCC 14 reports it (#634).
   checkEq "a character constant in a macro's argument, with the provenance: GCC 14's 2:16"
     (run inArg true) [("lex.bad-escape", 2, 16, ["in an argument of macro 'ID'"])],
   checkEq "a character constant in a macro's argument, without the provenance: in the text"
     (run inArg false) [("lex.bad-escape", 2, 9, [])],
   checkEq "before a token of a macro's replacement, over lines: GCC 14's 5:3"
     ((run multiLine true).map fun (i, l, c, _) => (i, l, c)) [("lex.bad-escape", 5, 3)],
   -- A `#pragma` line after the literal has no invocation's end (Codex
   -- review of #634): the diagnostic is at the pragma, on its line, as in
   -- GCC 14 (whose column is that of `pack`).
   checkEq "before a #pragma line after a macro's invocation: at the pragma's line"
     ((run beforePragma true).filterMap fun (i, l, _, _) =>
       if i == "lex.bad-escape" then some (i, l) else none) [("lex.bad-escape", 3)],
   -- Source text that needs no preprocessing (no line splice, macro or
   -- trigraph): GCC 14's places through `Syntax.parseTextFull`.
   checkEq "source text through parseTextFull: GCC 14's places"
     (shown (Syntax.parseTextFull Dialect.default "t.c"
       "const char *s = \"ab\\q\";\nint c = 'x\\q';\nconst char *t = \"\\x\"\n  \"y\"\n;\n").2.1)
     [("lex.bad-escape", 1, 23, []), ("lex.bad-escape", 2, 9, []), ("lex.bad-escape", 5, 1, [])]]

/-- A node whose one range has a directive inside it is not exact. -/
def directiveInside : List TestCase :=
  let src := "int f(void) { return 1 +\n#define Y 2\n 3; }\n"
  match ppParsed src with
  | none => [check "the source preprocesses" false]
  | some q =>
    let node := q.tu.nodes.toList.find? fun (l, _) => textOf q.toks l == "1 + 3"
    [checkEq "its text is one piece" ((node.bind fun (l, _) => q.origins.pieces q.toks l.first l.last).map (·.size))
       (some 1),
     check "it is not exact" (node.all fun (l, _) => (q.origins.exact? q.toks l.first l.last).isNone),
     check "the operands are" (q.tu.nodes.toList.any fun (l, _) =>
       textOf q.toks l == "3" && (q.origins.exact? q.toks l.first l.last).isSome)]

def reconTests : List TestCase :=
  [checkEq "the reconstruction test passes: pastes, stringising, __LINE__, an #include in an initialiser"
     (recon fidelitySource incFiles) none,
   checkEq "a statement re-parses with the names bound at it (T shadowed by an object)"
     (recon "typedef int T;\nint f(void) { int T = 2; T * 2; { typedef int T; T * p; } return T; }\n" (minReparsed := 10)) none,
   checkEq "a node re-parses with the typedef names in scope at it"
     (recon "typedef int T;\nint f(void) { T * p = 0; return sizeof(T) + (T)1; }\n" (minReparsed := 8)) none,
   checkEq "a header read twice: its second pieces lie inside its first"
     (recon "#include \"dup.h\"\n#define a a2\n#define b b2\n#include \"dup.h\"\nint main(void) { return 0; }\n"
       [("dup.h", "int a; int b;\n")]) none,
   checkEq "an X-macro header read twice in one declaration: two inclusions, each in order"
     (recon "struct s {\n#define E(n) int f##n;\n#include \"x.h\"\n#undef E\n} v = {\n#define E(n) n,\n#include \"x.h\"\n#undef E\n};\n"
       [("x.h", "E(1)\nE(2)\n")] (minReparsed := 0)) none,
   checkEq "pieces going back in one inclusion are out of order"
     (let ps : Array SourcePiece := #[{ file := "a.c", fileId := 3, start := 4, stop := 5, kind := .spelled },
        { file := "h.h", fileId := 4, start := 0, stop := 2, kind := .spelled },
        { file := "a.c", fileId := 3, start := 0, stop := 3, kind := .spelled }]
      (Reconstruct.checkOrder {} default (.other "test") ps).failures) 1,
   checkEq "a node re-parses with the macros defined as at it"
     (recon "int X = 1;\nint g(void) { return X; }\n#define X 5\nint h(void) { return X; }\n") none,
   checkEq "under __extension__, in a strict dialect"
     (recon "int f(void) { return __extension__ ({ 1; }); }\n" (d := { std := .c17, gnu := false })) none,
   checkEq "a line splice inside a node"
     (recon "int f(int a) { return a + \\\n 1; }\n") none,
   checkEq "a #embed in an initialiser" (recon "const unsigned char b[] = {\n#embed \"e.bin\"\n};\n" [("e.bin", "ab")] (minReparsed := 0)
     (d := { std := .c23, gnu := true })) none]

/-! ## The Codex review of the second slice -/

/-- The macro names of the invocations of each token printed `what`
(`TokenOrigins.invocations`). -/
def invocationsOf (q : Parsed) (what : String) : List (List String) :=
  (q.toks.toList.filter fun t => Print.tokKind t.kind == what).map fun t =>
    (q.origins.invocations t).toList.map (·.macro)

def c17strict : Dialect := { std := .c17, gnu := false }
def c23gnu : Dialect := { std := .c23, gnu := true }

/-- A chain of `n` object-like macros, the last invoked. -/
def macroChain (n : Nat) : String :=
  let defs := (List.range n).map fun i =>
    if i == 0 then "#define M0 7\n" else s!"#define M{i} M{i - 1}\n"
  String.join defs ++ s!"int big = M{n - 1};\n"

def reviewTests : List TestCase :=
  [-- P1: the diagnostics of the test, by identifier.
   checkEq "a failure of the test is internal.reconstruct"
     ((Reconstruct.Report.fail {} "x").diagnostics.toList.map (·.id)) ["internal.reconstruct"],
   checkEq "a text that goes on after the node is parse.reparse"
     (let (ts, _) := lex Dialect.default "t.c" "1 2"
      match reparse Dialect.default ts .expr {} 1 false with
      | .error dg => dg.id
      | .ok _ => "parsed") "parse.reparse",
   -- Inclusions, not files: two adjacent readings of a header.
   checkEq "a header read twice in a row in one initialiser: two readings"
     (recon "int x[] = {\n#include \"a.h\"\n#include \"a.h\"\n};\n" [("a.h", "1, 2,\n")] (minReparsed := 0)) none,
   checkEq "two readings of a header, the second going on after the first: two pieces"
     (recon "int x[] = {\n#include \"b.h\"\n#include \"b.h\"\n};\n"
       [("b.h", "#ifndef SECOND\n1,\n#define SECOND\n#else\n2,\n#endif\n")] (minReparsed := 0)) none,
   checkEq "each reading of a header has its own number"
     ((ppParsed "int x[] = {\n#include \"a.h\"\n#include \"a.h\"\n};\n" [("a.h", "1, 2,\n")]).map fun q =>
       (q.toks.toList.filterMap fun t => if Print.tokKind t.kind == "1" then
         (q.origins.unit? t).map (·.inclusion) else none).eraseDups.length) (some 2),
   -- A `#pragma` between the arguments of an invocation.
   checkEq "a #pragma between a macro's arguments is in its invocation's piece"
     (recon "#define F(x) x\nint y = F(\n#pragma test test\n42);\n" (minReparsed := 0)) none,
   -- `#embed` with `prefix` and `suffix`.
   checkEq "#embed with prefix and suffix: one piece for the directive"
     (recon "const unsigned char b[] = {\n#embed \"blob\" prefix(1,) suffix(,2)\n};\n" [("blob", "ab")]
       (minReparsed := 0) (d := c23gnu)) none,
   -- The macros as when the expansion was decided.
   checkEq "a definition read while looking for ( after a name comes after it"
     (recon "#define F(x) 1\nint g(void) { return F\n#undef F\n#define F 3\n; }\n") none,
   -- Block items re-parse as block items.
   checkEq "an attributed label statement re-parses as a block item"
     -- (C23 attributes: GNU ones there begin a declaration, as in GCC 14; #389.)
     (recon "void f(void) { [[gnu::unused]] label: ; }\n" (d := c23gnu)) none,
   -- Pragmas lifted out of attribute specifiers.
   checkEq "a _Pragma inside an attribute's arguments or its specifier"
     (recon "int __attribute__((aligned _Pragma(\"foo\") (8))) v;\nint __attribute__( _Pragma(\"foo\") (aligned(8))) w;\n"
       (minReparsed := 0)) none,
   checkEq "the spans of an attribute with a pragma inside"
     ((ppParsed "int __attribute__((aligned _Pragma(\"foo\") (8))) v;\n").map fun q =>
       (q.tu.nodes.toList.filterMap fun (_, n) => match n with
         | .attribute a => some ((a.args? q.toks).map (textOf q.toks), (a.wrapper? q.toks).isSome)
         | _ => none)) (some [(some "( 8 )", true)]),
   -- Builtins with operands, and computed tokens in invocations.
   checkEq "the piece of __has_builtin(...) is through its )"
     ((ppParsed "int h = __has_builtin(__builtin_trap);\n").map fun q => piecesOf q [] "1")
     (some [[("__has_builtin", "__has_builtin(__builtin_trap)")]]),
   checkEq "a __LINE__ in an argument, and in a replacement list: its computation is an invocation"
     ((ppParsed "#define ID(x) x\nint l = ID(__LINE__);\n#define L __LINE__\nint m = L;\n").map fun q =>
       invocationsOf q "2" ++ invocationsOf q "4") (some [["__LINE__", "ID"], ["__LINE__", "L"]]),
   -- An invocation's range, checked on its own.
   checkEq "an invocation's range cut short at its name fails the test"
     ((ppParsed "#define F(x) 1\nint q = F(42);\n").map fun q =>
       let rs := q.origins.prov.records
       let rs := rs.mapIdx fun i r => if i > 0 && r.name == "F" then { r with oend := r.obeg + 1 } else r
       let o := { q.origins with prov := { q.origins.prov with records := rs } }
       decide ((Reconstruct.checkBuiltin Dialect.default q.tu q.toks q.log o).failures > 0)) (some true),
   checkEq "a pasted macro name invoked with the arguments after: the range is through them"
     (recon "#define CAT(a, b) a ## b\n#define AB(x) x\nint q = CAT(A,B)(7);\n" (minReparsed := 0)) none,
   checkEq "a chain of 4098 macros: its piece is the invocation"
     (recon (macroChain 4098) (minReparsed := 0)) none,
   checkEq "a _Pragma closed by a macro: its range is through that macro"
     (recon "#define R )\n_Pragma(\"GCC diagnostic push\" R\nint z;\n") none,
   checkEq "a macro name split by ??/ and a new line, in strict C17"
     (recon "#define F??/\nOO 1\nint t = F??/\nOO;\n" (minReparsed := 0) (d := c17strict)) none,
   -- A literal's escapes are read with the rules of the place of its
   -- diagnostics, which the node's text alone may not contain (#654).
   checkEq "a program's literal before a system header's first token re-lexes as the header's"
     (recon "const char *s = \"\\q\"\n#include \"sys.h\"\n"
       [("sys.h", "#pragma GCC system_header\n;\n")] (d := c17strict)) none,
   checkEq "a system header's \\é re-lexes as the header's"
     (recon "#include \"sys.h\"\n" [("sys.h", "#pragma GCC system_header\nconst char s[] = \"\\é\";\n")]
       (d := c17strict)) none,
   checkEq "from the text: a program's literal before a system header's first token"
     (let text := "# 1 \"main.c\"\nconst char *s = \"\\q\"\n# 1 \"sys.h\" 1 3\n;\n"
      let (toks, lds) := Syntax.lex c17strict "main.c" text
      let (tu, _, toks, log) := parseLogged c17strict toks
      let r := Reconstruct.checkExternal c17strict tu toks log text
      (lds.size, r.failures, decide (r.stats.reparsed > 0))) (0, 0, true),
   checkEq "from the text: a system header's \\é"
     (let text := "# 1 \"main.c\"\n# 1 \"sys.h\" 1 3\nconst char s[] = \"\\é\";\n"
      let (toks, lds) := Syntax.lex c17strict "main.c" text
      let (tu, _, toks, log) := parseLogged c17strict toks
      let r := Reconstruct.checkExternal c17strict tu toks log text
      (lds.size, r.failures, decide (r.stats.reparsed > 0))) (0, 0, true),
   checkEq "the end of a text in a system header: a literal at the end is read as there"
     ((Syntax.lex c17strict "f" "\"\\q\"" (endSys := some true)).2.size,
      (Syntax.lex c17strict "f" "\"\\q\"").2.size) (0, 1),
   -- Every node with a span, and every specifier.
   checkEq "initializer items and declarators are nodes"
     (((parsed "int a[2] = { [0] = 1 }, *p;").1.nodes.toList.filterMap fun (_, n) => match n with
         | .other k => if k == "initializer item" || k == "declarator" then some k else none
         | _ => none)) ["declarator", "initializer item", "declarator"],
   checkEq "empty specifiers are checked"
     ((ppParsed "[[]] int e1;\n__attribute__(()) int e2;\n" (d := c23gnu)).map fun q =>
       ((Reconstruct.nodesWithParts {} q.tu q.toks q.log).2.toList.filter fun (_, n) =>
         n.kind == "attribute specifier").length) (some 2),
   checkEq "a specifier of several attributes is checked once"
     ((ppParsed "int __attribute__((unused, unused, unused)) a;\n").map fun q =>
       ((Reconstruct.nodesWithParts {} q.tu q.toks q.log).2.toList.filter fun (_, n) =>
         n.kind == "attribute specifier").length) (some 1),
   -- The built-in preprocessor's evidence is required.
   checkEq "--cpp=internal without provenance fails"
     ((ppParsed "int x;\n").map fun q =>
       (Reconstruct.check Dialect.default true q.tu q.toks q.log none "").failures) (some 1),
   checkEq "without the history, the test fails"
     ((ppParsed "int x;\n").map fun q =>
       let o := { q.origins with prov := { q.origins.prov with history := none } }
       (Reconstruct.checkBuiltin Dialect.default q.tu q.toks q.log o).failures) (some 1)]

def suites : List (String × List TestCase) :=
  [("fidelity: token ranges",
     textRanges ++ ppRanges ++ argRanges ++ pasteRanges ++ joinRanges ++ noSpellingFromText),
   ("fidelity: node spans",
     spans ++ nestedSpans ++ attrSpans ++ pragmaSpans ++ extensionSpans ++ eofSpan ++ suffixSpans),
   ("fidelity: invocations, pragmas and source pieces",
     pieceTests ++ pragmaTests ++ lineDiagnostics ++ lexDiagnostics ++ entryPoints ++ directiveInside ++ reconTests ++ reviewTests),
   ("fidelity: round trip", roundTrip),
   ("fidelity: the elaborator ignores paren", elabIgnoresParen)]

end LeanCFrontendTests.FidelityTests
