/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Must-fail tests for the diagnostics that no program in `tests/elab/fail`
can produce (PLAN.md, Testing 2; `scripts/diag-coverage.py`):

* the elaborator's own checks of syntax trees that the parser never
  builds (it rejects the program itself, or accepts it only in another
  dialect): each test parses a valid program, changes its tree as only a
  library client could, and elaborates the result;
* implementation limits and choices that GCC does not share, so that GCC
  accepts the program (`tests/elab/run.sh` requires GCC to reject the
  programs of `tests/elab/fail`).

Each test checks that the diagnostics are exactly the one error expected.
-/

namespace LeanCFrontendTests.DiagnosticTests

open LeanCFrontend LeanCFrontend.Syntax

def c17 : Dialect := ⟨.c17, false⟩
def c23 : Dialect := ⟨.c23, false⟩

/-- The diagnostics of parsing `src` (as `t.c`) in dialect `d`, with the tree
changed by `edit`, then elaborating it with `opts`, must be exactly one
error, `id`. -/
def treeFails (name src id : String) (edit : TranslationUnit → Option TranslationUnit := some)
    (d : Dialect := Dialect.default) (opts : Options := {}) : TestCase :=
  { name, run := pure <|
      let (tu, pds) := parseText d "t.c" src
      if !pds.isEmpty then some s!"parse diagnostics: {pds.toList.map (·.id)}"
      else match edit tu with
        | none => some "the tree does not have the expected shape"
        | some tu =>
          let ds := (Elab.elaborate opts {} tu).2.toList.map fun d => (d.id, d.severity)
          if ds == [(id, .error)] then none else some s!"expected the error [{id}], got {repr ds}" }

/-- The tree of a function definition with `decl` and `specs` in place of
its own. -/
def withDeclarator (fd : FunctionDef) (specs : Array DeclSpec) (decl : Declarator) : ExternalDecl :=
  .func { fd with specs, decl }

/-- The only declarator of a declaration `T x;`, with its specifiers. -/
def plainDecl? : ExternalDecl → Option (Array DeclSpec × Declarator)
  | .decl (.mk _ specs #[.mk _ _ d _ _ none]) => some (specs, d)
  | _ => none

def syntaxOnly : List TestCase := [
  -- `F f { ... }` for a typedef `F` of function type: the parser takes a
  -- function definition only after a parameter list.
  treeFails "function definition through a typedef"
    "typedef int F(void); F f; int g(void) { return 0; }" "decl.function-typedef"
    fun tu => do
      let (specs, d) ← plainDecl? tu.decls[1]!
      let .func fd := tu.decls[2]! | none
      some { tu with decls := #[tu.decls[0]!, withDeclarator fd specs d] },
  -- `int x { ... }`.
  treeFails "function definition of an object" "int x; int g(void) { return 0; }"
    "decl.not-function"
    fun tu => do
      let (specs, d) ← plainDecl? tu.decls[0]!
      let .func fd := tu.decls[1]! | none
      some { tu with decls := #[withDeclarator fd specs d] },
  -- `sizeof (static int)`: the parser takes no storage class in a type name.
  treeFails "storage class in a type name" "unsigned long x = sizeof(int);"
    "decl.typename-storage"
    fun tu => match tu.decls[0]! with
      | .decl (.mk l specs #[.mk l2 lead d asm attrs (some (.expr (.sizeofType l3 (.mk l4 s4 d4))))]) =>
        let init := Initializer.expr (.sizeofType l3 (.mk l4 (s4.push (.storage l4 .static)) d4))
        some { tu with decls := #[.decl (.mk l specs #[.mk l2 lead d asm attrs (some init)])] }
      | _ => none,
  -- A declaration whose declarator has no name: `int (*);`.
  treeFails "declarator without a name" "int x;" "decl.no-name"
    fun tu => do
      let (specs, _) ← plainDecl? tu.decls[0]!
      let l := match tu.decls[0]! with | .decl (.mk l _ _) => l | _ => default
      some { tu with decls := #[.decl (.mk l specs #[.mk l #[] (.mk #[] .abstract) none #[] none])] },
  -- `x &&= 1`: no such operator.
  treeFails "compound assignment with a logical operator" "void f(int x) { x += 1; }"
    "expr.assign"
    fun tu => match tu.decls[0]! with
      | .func fd => match fd.body with
        | .compound l #[.stmt (.expr l2 ats (some (.assign l3 (some .add) a b)))] =>
          let body := Stmt.compound l #[.stmt (.expr l2 ats (some (.assign l3 (some .logAnd) a b)))]
          some { tu with decls := #[.func { fd with body }] }
        | _ => none
      | _ => none,
  -- `({ ... })` whose body is not a compound statement.
  treeFails "statement expression without braces" "int f(void) { return ({ 1; }); }"
    "expr.stmt-expr"
    fun tu => match tu.decls[0]! with
      | .func fd => match fd.body with
        | .compound l #[.stmt (.return l2 (some (.stmtExpr l3 _)))] =>
          let body := Stmt.compound l #[.stmt (.return l2 (some (.stmtExpr l3 (.expr l3 #[] none))))]
          some { tu with decls := #[.func { fd with body }] }
        | _ => none
      | _ => none,
  -- `return T;` for a typedef name `T`: the parser rejects a type name there.
  treeFails "typedef name as an expression"
    "typedef int T; int T2; int f(void) { return T2; }" "expr.typedef"
    fun tu => match tu.decls[2]! with
      | .func fd => match fd.body with
        | .compound l #[.stmt (.return l2 (some (.ident l3 "T2")))] =>
          let body := Stmt.compound l #[.stmt (.return l2 (some (.ident l3 "T")))]
          some { tu with decls := #[tu.decls[0]!, .func { fd with body }] }
        | _ => none
      | _ => none,
  -- C23 syntax that the parser rejects in C17, elaborated as C17.
  treeFails "unnamed parameter in a C17 definition" "void f(int) {}" "decl.param-name"
    (d := c23) (opts := { dialect := c17 }),
  treeFails "empty initializer braces in C17" "int x = {};" "init.empty"
    (d := c23) (opts := { dialect := c17 }),
  treeFails "nullptr in C17" "void *p = nullptr;" "expr.nullptr"
    (d := c23) (opts := { dialect := c17 })]

/-- `n` dimensions `[1]`. -/
def dims (n : Nat) : String := String.join (List.replicate n "[1]")

def limits : List TestCase := [
  -- Brace elision through more than 4096 levels of arrays (GCC has no such
  -- limit). Each typedef adds 512, as the declarator's nesting is bounded.
  treeFails "initializer nested more than 4096 levels"
    (String.join ((List.range 9).map fun k =>
        s!"typedef {if k == 0 then "int" else s!"T{k - 1}"} T{k}{dims 512};\n") ++ "T8 v = { 1 };")
    "unsupported.init-depth",
  -- C23 6.4.4.5p2, a constraint: a UTF-16 or UTF-32 character constant is
  -- one code unit (GCC only warns; before C23, a warning here too,
  -- tests/elab/warn/char16-too-long.c).
  treeFails "a multi-character UTF-16 character constant in C23"
    "int a = u'ab';" "const.char-too-long" (d := c23) (opts := { dialect := c23 }),
  treeFails "a UTF-16 character constant of two code units in C23"
    "int c = u'😀';" "const.char-too-long" (d := c23) (opts := { dialect := c23 }),
  treeFails "a multi-character UTF-32 character constant in C23"
    "int b = U'ab';" "const.char-too-long" (d := c23) (opts := { dialect := c23 }),
  -- An object named as the generic libatomic function that a large atomic
  -- load calls (GCC emits the call regardless).
  treeFails "libatomic name taken by an object"
    "struct big { char c[32]; };\nint x __asm__(\"__atomic_load\") = 0;\n_Atomic struct big a;\nstruct big f(void) { return a; }"
    "unsupported.libatomic-name",
  -- On aarch64-linux `va_list` is a structure, so a function can return
  -- one; such a value is not supported outside a function, even where it
  -- is not evaluated.
  treeFails "va_list value outside a function"
    "__builtin_va_list g(void);\nunsigned long n = sizeof(__builtin_va_arg(g(), int));"
    "unsupported.va-list-rvalue" (opts := { target := Target.aarch64_linux })]

def suites : List (String × List TestCase) :=
  [("diagnostics of syntax trees the parser does not build", syntaxOnly),
   ("diagnostics of implementation limits", limits)]

end LeanCFrontendTests.DiagnosticTests
