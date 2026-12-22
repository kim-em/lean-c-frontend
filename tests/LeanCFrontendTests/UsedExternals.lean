/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
# Unit tests of the used external identifiers (#335, decision 78)

`Program.usedExternals` lists every external symbol a unit uses in the
sense of C11 6.9p5 (C23 6.9.1p5), whether or not the AST keeps the
reference, and the link check (`Link.checkUses`, run by `Link.link` and by
`--run`) rejects a use that nothing defines when the AST keeps no
reference to it.

Each case is checked in every dialect: c11, c17, gnu11 and gnu17 follow
C11's rule (only an operand of `sizeof`, `_Alignof` or `__alignof__` whose
result is an integer constant is exempt), c23 and gnu23 add C23's
exemptions (an operand of a `typeof` whose result is not variably
modified, a generic selection's controlling expression and its other
associations), and GNU `__typeof__` has the `typeof` exemption in every
dialect. GCC 14 links every one of these programs (its output keeps no
reference to `missing`); the link check is deliberately stricter.
-/

namespace LeanCFrontendTests.UsedExternalTests

open LeanCFrontend LeanCFrontend.Ast

/-- The dialects of C11's rule. -/
def c11Dialects : List (String × Dialect) :=
  [("c11", ⟨.c11, false⟩), ("c17", ⟨.c17, false⟩), ("gnu11", ⟨.c11, true⟩), ("gnu17", ⟨.c17, true⟩)]

/-- The dialects of C23's rule. -/
def c23Dialects : List (String × Dialect) := [("c23", ⟨.c23, false⟩), ("gnu23", ⟨.c23, true⟩)]

def allDialects : List (String × Dialect) := c11Dialects ++ c23Dialects

/-- Elaborate `src` in dialect `d`. -/
def elabIn (d : Dialect) (src : String) : Except (Array Diagnostic) Program :=
  elaborateOpts { dialect := d } src

/-- A case: its name, the source, and the uses expected with C11's rule
and with C23's. -/
structure UseCase where
  name : String
  src : String
  c11 : Array String
  c23 : Array String
  /-- Whether the case is checked in the dialects of C11's rule (a C23
  keyword such as `typeof_unqual` is not one there). -/
  inC11 : Bool := true
  /-- Whether the gnu11 and gnu17 dialects only (GNU `typeof`). -/
  gnuOnly : Bool := false
  /-- Whether the AST keeps the reference to `missing` (an evaluated
  operand), which the link check leaves to the linker. -/
  kept : Bool := false

/-- The program `missing` is undefined in, with the other definitions a
case may need. -/
def pre : String := "extern int missing;\n"

def useCases : List UseCase := [
  -- Static initialisers whose folding drops the reference.
  { name := "0 && &missing", src := pre ++ "int x = 0 && &missing;\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "1 ? 7 : !&missing", src := pre ++ "int x = 1 ? 7 : !&missing;\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "1 || &missing", src := pre ++ "int x = 1 || &missing;\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "0 ? missing : 0", src := pre ++ "int x = 0 ? missing : 0;\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "a pointer: 0 ? &missing : 0", src := pre ++ "int *p = 0 ? &missing : 0;\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "a member: { 0 && &missing }", src := pre ++ "struct { int x; } s = { 0 && &missing };\n",
    c11 := #["missing"], c23 := #["missing"] },
  { name := "a block-scope static", src := pre ++ "int f(void) { static int y = 0 && &missing; return y; }\n",
    c11 := #["missing"], c23 := #["missing"] },
  -- _Generic: the controlling expression and the other associations.
  { name := "_Generic's controlling expression", src := pre ++ "int x = _Generic(&missing, int *: 1, default: 2);\n",
    c11 := #["missing"], c23 := #[] },
  -- (Codex review of #335: a use in the controlling expression, or in an
  -- association not selected, does not hide the same use where it counts.)
  { name := "_Generic's selected association uses what the controlling expression does",
    src := pre ++ "int x = _Generic(missing, int: 0 && &missing);\n", c11 := #["missing"], c23 := #["missing"] },
  { name := "_Generic's selected association uses what another association does",
    src := pre ++ "int f(void) { return _Generic(1, long: missing, int: 0 && &missing); }\n",
    c11 := #["missing"], c23 := #["missing"], kept := true },
  { name := "_Generic's type name uses what the controlling expression does",
    src := pre ++ "int x = _Generic(missing, int: 0, char[__builtin_constant_p(missing) + 1]: 1);\n",
    c11 := #["missing"], c23 := #["missing"] },
  { name := "_Generic's controlling expression in a body",
    src := pre ++ "int f(void) { return _Generic(missing, int: 1); }\n", c11 := #["missing"], c23 := #[] },
  { name := "_Generic's other association",
    src := pre ++ "extern int sel;\nint f(void) { return _Generic(1, int: sel, default: missing); }\n",
    c11 := #["missing", "sel"], c23 := #["sel"] },
  { name := "_Generic's selected association, the default after a type",
    src := pre ++ "extern int other;\nint f(void) { return _Generic(1.0, default: missing, int: other); }\n",
    c11 := #["missing", "other"], c23 := #["missing"], kept := true },
  -- typeof.
  { name := "__typeof__ at file scope", src := pre ++ "__typeof__(missing) y;\n", c11 := #[], c23 := #[] },
  { name := "__typeof__ in a body",
    src := pre ++ "int f(void) { __typeof__(&missing) p = 0; return sizeof(__typeof__(missing + 1)) + (p == 0); }\n",
    c11 := #[], c23 := #[] },
  { name := "__typeof__ of a variably modified type",
    src := "extern int *missingp;\nint f(int n) { __typeof__((int (*)[n])missingp) q = 0; return q == 0; }\n",
    c11 := #["missingp"], c23 := #["missingp"] },
  { name := "__typeof__ of a variable length array type name",
    src := pre ++ "int f(int n) { __typeof__(int[n + missing]) a; return sizeof a; }\n",
    c11 := #["missing"], c23 := #["missing"], kept := true },
  { name := "GNU typeof", src := pre ++ "typeof(missing) y;\n", c11 := #[], c23 := #[], gnuOnly := true },
  { name := "C23 typeof and typeof_unqual", src := pre ++ "typeof(missing) y; typeof_unqual(&missing) z;\n",
    c11 := #[], c23 := #[], inC11 := false },
  -- __builtin_types_compatible_p.
  { name := "__builtin_types_compatible_p's bounds",
    src := pre ++ "int f(void) { return __builtin_types_compatible_p(int[missing], int[]); }\n",
    c11 := #["missing"], c23 := #["missing"] },
  { name := "__builtin_types_compatible_p of __typeof__",
    src := pre ++ "int x = __builtin_types_compatible_p(__typeof__(missing), int);\n", c11 := #[], c23 := #[] },
  -- __builtin_constant_p.
  { name := "__builtin_constant_p at file scope", src := pre ++ "int x = __builtin_constant_p(missing);\n",
    c11 := #["missing"], c23 := #["missing"] },
  { name := "__builtin_constant_p in a body",
    src := pre ++ "int f(void) { return __builtin_constant_p(&missing); }\n", c11 := #["missing"], c23 := #["missing"] },
  -- sizeof and _Alignof.
  { name := "sizeof, _Alignof and __alignof__ with constant results",
    src := pre ++ "int x = sizeof missing + _Alignof(int[sizeof(&missing)]) + __alignof__(missing);\n",
    c11 := #[], c23 := #[] },
  { name := "sizeof of a variable length array",
    src := pre ++ "int f(int n) { return sizeof(int[n + missing]); }\n", c11 := #["missing"], c23 := #["missing"],
    kept := true },
  { name := "a constant expression elsewhere: an enumerator",
    src := pre ++ "enum { E = _Generic(missing, int: 1) + __builtin_constant_p(missing) };\n",
    c11 := #["missing"], c23 := #["missing"] },
  -- Linkage, names and kinds.
  { name := "internal linkage is not listed", src := "static int s;\nint x = 0 && &s;\n", c11 := #[], c23 := #[] },
  { name := "a block-scope extern", src := "int f(void) { extern int bx; return 0 && &bx; }\n",
    c11 := #["bx"], c23 := #["bx"] },
  { name := "an assembler name", src := "extern int missing __asm__(\"real\");\nint x = 0 && &missing;\n",
    c11 := #["real"], c23 := #["real"] },
  { name := "a function", src := "extern int mf(void);\nint x = 0 && mf;\n", c11 := #["mf"], c23 := #["mf"] },
  { name := "uses the AST keeps are listed too, sorted",
    src := "extern int zz, aa;\nint f(void) { return zz + aa; }\n", c11 := #["aa", "zz"],
    c23 := #["aa", "zz"] } ]

/-- Every case in every dialect it applies to. -/
def useTests : List TestCase :=
  useCases.flatMap fun c =>
    let ds := (if c.gnuOnly then c11Dialects.filter (·.2.gnu) else if c.inC11 then c11Dialects else []).map
        (fun d => (d, c.c11)) ++
      (if c.gnuOnly then [] else c23Dialects.map (fun d => (d, c.c23)))
    ds.map fun ((dn, d), want) =>
      { name := s!"{c.name} ({dn})", run := pure <|
          match elabIn d c.src with
          | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
          | .ok p => if p.usedExternals == want then none else some s!"usedExternals {p.usedExternals}, expected {want}" }

/-- The link check: each case whose use of `missing` the AST does not
keep, in each dialect, is rejected alone, and accepted with a unit that
defines `missing`, the linked program then listing the use; one whose use
C23 exempts links alone in C23, and so does one whose reference the AST
keeps. -/
def linkTests : List TestCase :=
  let erased := useCases.filter fun c => c.src.startsWith pre
  let defn : Program := match elabIn Dialect.default "int missing = 1;\n" with
    | .ok p => p
    | .error _ => default
  erased.flatMap fun c =>
    let ds := (if c.gnuOnly then c11Dialects.filter (·.2.gnu) else if c.inC11 then c11Dialects else []).map
        (fun d => (d, c.c11)) ++
      (if c.gnuOnly then [] else c23Dialects.map (fun d => (d, c.c23)))
    ds.map fun ((dn, d), want) =>
      { name := s!"link check: {c.name} ({dn})", run := pure <|
          match elabIn d c.src with
          | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
          | .ok p =>
            -- (A reference the AST keeps is the linker's to resolve.)
            let used := want.contains "missing" && !c.kept
            -- (In C11, `other` of the kept case is a use the AST drops.)
            let p := if c.kept then { p with usedExternals := p.usedExternals.filter (· == "missing") } else p
            match Link.checkUses #[p], used with
            | .ok (), true => some "the use of the undefined 'missing' links"
            | .error e, true =>
              if !(e.startsWith "undefined reference to 'missing'") then some s!"error {e}"
              else match Link.link #[p, defn], Link.link #[defn, p] with
                | .ok q, .ok r =>
                  if q.usedExternals.contains "missing" && r.usedExternals.contains "missing" then none
                  else some s!"the linked program's uses {q.usedExternals}"
                | .error e, _ | _, .error e => some s!"with a definition: {e}"
            | .error e, false => some s!"rejected although not a use: {e}"
            | .ok (), false => none }

/-- A pure environment for x86-64 with the given system header. -/
def envWith (files : List (String × String)) : Env :=
  files.foldl (fun e (p, t) => e.addTextFile p t) (Env.x86_64LinuxGlibc #["/sys"])

def linkCases : List TestCase := [
  { name := "Link.link rejects a unit whose only use of an undefined extern the AST does not keep", run := pure <|
      match elabIn Dialect.default (pre ++ "int x = 0 && &missing;\nint main(void) { return x; }\n") with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.link #[p] with
        | .ok _ => some "linked"
        | .error e => if e.startsWith "undefined reference to 'missing'" then none else some e },
  { name := "a use the AST keeps is left to the linker", run := pure <|
      match elabIn Dialect.default (pre ++ "int f(void) { return missing; }\nint x = 0 && &missing;\n") with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => if p.usedExternals == #["missing"] then none else some s!"{p.usedExternals}"
        | .error e => some e },
  { name := "a use the AST keeps in another unit is left to the linker", run := pure <|
      match elabIn Dialect.default (pre ++ "int x = 0 && &missing;\n"),
            elabIn Dialect.default (pre ++ "int *f(void) { return &missing; }\n") with
      | .ok a, .ok b => match Link.checkUses #[a, b] with
        | .ok () => none
        | .error e => some e
      | _, _ => some "diagnostics" },
  { name := "a weak declaration may stay undefined", run := pure <|
      match elabIn Dialect.default "extern int missing __attribute__((weak));\nint x = 0 && &missing;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => none
        | .error e => some e },
  { name := "an inline definition is not an external definition", run := pure <|
      match elabIn Dialect.default "inline int g(void) { return 1; }\nint x = 0 && g;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => some "linked"
        | .error e => if e.startsWith "undefined reference to 'g'" then none else some e },
  { name := "a declaration in a system header is the C library's", run := pure <|
      match elaborate (envWith [("/sys/lib.h", "extern int libobj;\n")])
          "#include <lib.h>\nint x = 0 && &libobj;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok e => match Link.checkUses #[e.program] with
        | .ok () => if e.program.usedExternals == #["libobj"] then none else some s!"{e.program.usedExternals}"
        | .error m => some m },
  { name := "the same declaration in the program's own file is not", run := pure <|
      match elaborate (envWith []) "extern int libobj;\nint x = 0 && &libobj;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok e => match Link.checkUses #[e.program] with
        | .ok () => some "linked"
        | .error m => if m.startsWith "undefined reference to 'libobj'" then none else some m },
  -- (Codex review of #335.)
  { name := "a discarded block-scope declaration is the entity its name has linkage to", run := pure <|
      match elabIn Dialect.default "int f(void) { return __builtin_constant_p(({ extern int v; &v; })); }\n\
          extern int v __asm__(\"real\");\nint v;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => if p.usedExternals == #["real"] then none else some s!"{p.usedExternals}"
        | .error e => some e },
  { name := "a discarded weak block-scope declaration may stay undefined", run := pure <|
      match elabIn Dialect.default
          "int f(void) { return __builtin_constant_p(({ extern int w __attribute__((weak)); &w; })); }\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => none
        | .error e => some e },
  { name := "the call that declares a function implicitly is a use", run := pure <|
      match elaborateOpts { permissive := true } "int f(void) { return __builtin_constant_p(missing()); }\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => if p.usedExternals != #["missing"] then some s!"{p.usedExternals}" else
        match Link.checkUses #[p] with
        | .ok () => some "linked"
        | .error e => if e.startsWith "undefined reference to 'missing'" then none else some e },
  { name := "another unit's static of the name does not define the use", run := pure <|
      match elabIn Dialect.default (pre ++ "int x = 0 && &missing;\n"),
            elabIn Dialect.default "static int missing;\nint *g(void) { return &missing; }\n" with
      | .ok a, .ok b => match Link.checkUses #[a, b], Link.link #[b, a] with
        | .error e, .error e' =>
          if e.startsWith "undefined reference to 'missing'" && e'.startsWith "undefined reference to 'missing'" then none
          else some s!"{e}; {e'}"
        | _, _ => some "linked"
      | _, _ => some "diagnostics" },
  { name := "an overridden weak definition's reference does not remain", run := pure <|
      match elabIn Dialect.default (pre ++ "int x = 0 && &missing;\n\
              __attribute__((weak)) int *h(void) { return &missing; }\n"),
            elabIn Dialect.default "int *h(void) { return 0; }\n" with
      | .ok a, .ok b => match Link.checkUses #[a], Link.checkUses #[a, b] with
        | .ok (), .error e => if e.startsWith "undefined reference to 'missing'" then none else some e
        | .error e, _ => some s!"alone: {e}"
        | .ok (), .ok () => some "linked with the overriding definition"
      | _, _ => some "diagnostics" },
  { name := "a use through an assembler name of the unit's static", run := pure <|
      match elabIn Dialect.default "static int actual;\nextern int v __asm__(\"actual\");\nint x = 0 && &v;\n\
          int *g(void) { return &actual; }\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => none
        | .error e => some e },
  { name := "a weak spelling of the symbol not used does not make the use weak", run := pure <|
      -- (GCC 14: `ld` reports the undefined `s` of the like program that
      -- keeps the reference.)
      match elabIn Dialect.default "extern int a __asm__(\"s\") __attribute__((weak));\n\
          extern int b __asm__(\"s\");\nint x = 0 && &b;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => some s!"linked: {p.usedExternals}"
        | .error e => if e.startsWith "undefined reference to 's'" then none else some e },
  { name := "a weak spelling of the symbol used makes the use weak", run := pure <|
      match elabIn Dialect.default "extern int a __asm__(\"s\");\n\
          extern int b __asm__(\"s\") __attribute__((weak));\nint x = 0 && &b;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => none
        | .error e => some e },
  { name := "a standard library function declared without its header", run := pure <|
      match elabIn Dialect.default "extern int puts(const char *);\nint x = 0 && puts;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.checkUses #[p] with
        | .ok () => if p.usedExternals == #["puts"] then none else some s!"{p.usedExternals}"
        | .error e => some e },
  { name := "a defined use links", run := pure <|
      match elabIn Dialect.default "int here;\nint x = 0 && &here;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p => match Link.link #[p] with
        | .ok q => if q.usedExternals == #["here"] then none else some s!"{q.usedExternals}"
        | .error e => some e } ]

def jsonCases : List TestCase := [
  { name := "usedExternals survives the JSON round trip", run := pure <|
      match elabIn Dialect.default (pre ++ "int x = 0 && &missing;\n") with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p =>
        let s := JsonCodec.encodeString p
        if !(s.contains '"') || !((s.splitOn "\"usedExternals\":[\"missing\"]").length == 2) then
          some "no usedExternals member"
        else if !((s.splitOn "\"used-externals\"").length == 2) then some "no used-externals capability"
        else match JsonCodec.decodeString s with
          | .ok q => if q.usedExternals == #["missing"] && q == p then none else some s!"{q.usedExternals}"
          | .error e => some s!"{e.msg}" },
  { name := "the decoder refuses usedExternals out of order", run := pure <|
      match elabIn Dialect.default "extern int a, b;\nint x = 0 && &a && &b;\n" with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok p =>
        let s := JsonCodec.encodeString p
        let bad := s.replace "\"usedExternals\":[\"a\",\"b\"]" "\"usedExternals\":[\"b\",\"a\"]"
        let dup := s.replace "\"usedExternals\":[\"a\",\"b\"]" "\"usedExternals\":[\"a\",\"a\"]"
        if bad == s then some "no member to change" else
        match JsonCodec.decodeString bad, JsonCodec.decodeString dup with
        | .error _, .error _ => none
        | _, _ => some "decoded" },
  { name := "the typed source tree has usedExternals too", run := pure <|
      match typeSource (Env.ofOptions {}) (pre ++ "int x = 0 && &missing;\n") with
      | .error es => some s!"diagnostics: {es.toList.map (·.render)}"
      | .ok t =>
        if t.program.usedExternals != #["missing"] then some s!"{t.program.usedExternals}" else
        match TypedSource.JsonCodec.roundTrip t.program with
        | .ok s => if (s.splitOn "\"usedExternals\":[\"missing\"]").length == 2 then none else some "no member"
        | .error e => some e } ]

def suites : List (String × List TestCase) :=
  [("used externals", useTests), ("used externals: link check", linkTests ++ linkCases),
   ("used externals: JSON", jsonCases)]

end LeanCFrontendTests.UsedExternalTests
