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
  let spelled := (toks.filter (·.kind != .eof)).toList.map fun t => slice src t.pos.offset t.stop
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

/-- Where the lexer reads the text differently from the preprocessor, the
tokens concerned have no range, and no other token gets a wrong one. The
lexer drops `08` (no constant) and splits `1\u00e9` (one pp-number) in
two, so the numbers of tokens agree. -/
def joinRanges : List TestCase :=
  let both := ppViewOf "int a = 08; int b = 1\\u00e9;\n"
  let first := ppViewOf "int a = 08; int c;\n"
  [checkEq "every token's range is its own spelling, or there is none"
     (both.map fun (t, r, _) => (t, r))
     [("int", "int"), ("a", "a"), ("=", "="), (";", ";"), ("int", "int"), ("b", "b"), ("=", "="),
      ("1", "-"), ("é", "-"), (";", ";")],
   checkEq "a dropped constant leaves the other tokens their ranges"
     (first.map fun (t, r, _) => (t, r))
     [("int", "int"), ("a", "a"), ("=", "="), (";", ";"), ("int", "int"), ("c", "c"), (";", ";")]]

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

def suites : List (String × List TestCase) :=
  [("fidelity: token ranges",
     textRanges ++ ppRanges ++ argRanges ++ pasteRanges ++ joinRanges ++ noSpellingFromText),
   ("fidelity: node spans",
     spans ++ nestedSpans ++ pragmaSpans ++ extensionSpans ++ eofSpan ++ suffixSpans),
   ("fidelity: round trip", roundTrip),
   ("fidelity: the elaborator ignores paren", elabIgnoresParen)]

end LeanCFrontendTests.FidelityTests
