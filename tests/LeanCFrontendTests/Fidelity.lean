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

/-- The built-in preprocessor's tokens, through the frontend's handoff. -/
def ppTokens : Array Token × Option TokenOrigins :=
  let env := Env.x86_64LinuxGlibc #[]
  let r := InternalCpp.runPure env "main.c" ppSource.toUTF8 (track := true)
  let (toks, _, o) := lexPreprocessed Dialect.default "main.c" r.text r.provenance
  (toks.filter (·.kind != .eof), o)

/-- Each token: its spelling range's text in the source (when the range is
in `main.c`), its origin, and whether a macro produced it. -/
def ppView : List (String × SpellKind × Bool) :=
  let (toks, o?) := ppTokens
  toks.toList.map fun t =>
    match o? with
    | some o => match o.spelling? t with
      | some r =>
        ((if r.file == "main.c" then slice ppSource r.start r.stop else "-"), r.origin, o.exp t != 0)
      | none => ("-", .spelled, false)
    | none => ("-", .spelled, false)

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
   check "the arguments of a macro keep their spelling at the invocation"
     (has ("fo", .spelled, true) || v.any (·.2.1 == .pasted)) (reprStr v)]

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

def nestedSpans : List TestCase :=
  let (tu, _) := parsed "int g(int); int h(int *p, int n) { return n ? -(p[1]) + g((n, 2)) : (int)sizeof (p->x), *p = (n = 3); }"
  let es := (bodyOf tu).filterMap fun | .return _ (some e) => some e | _ => none
  [check "operand spans lie within their operators'" (es.size == 1 && es.all fun e => nested e.loc e)]

/-! ## The structural round trip -/

def roundTrip : List TestCase :=
  let rt (src : String) := checkRoundTrip Dialect.default (parseText Dialect.default "t.c" src).1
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
  [("fidelity: token ranges", textRanges ++ ppRanges ++ noSpellingFromText),
   ("fidelity: node spans", spans ++ nestedSpans),
   ("fidelity: round trip", roundTrip),
   ("fidelity: the elaborator ignores paren", elabIgnoresParen)]

end LeanCFrontendTests.FidelityTests
