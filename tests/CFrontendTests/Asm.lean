/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontendTests.Harness
import CFrontend

/-! Unit tests for inline assembly: constraint parsing and printing,
template operand references, and the checker on mutated `asm` statements. -/

namespace CFrontendTests.AsmTests

open CFrontend CFrontend.Ast CFrontend.Check

def okOut (s : String) : Option (AsmOutputMode × AsmConstraint) :=
  match AsmConstraint.parseOutput s with | .ok r => some r | .error _ => none
def okIn (s : String) : Option AsmConstraint :=
  match AsmConstraint.parseInput s with | .ok r => some r | .error _ => none
def kindOut (s : String) : String :=
  match AsmConstraint.parseOutput s with
  | .ok _ => "ok" | .error (.invalid _) => "invalid" | .error (.unsupported _) => "unsupported"
def kindIn (s : String) : String :=
  match AsmConstraint.parseInput s with
  | .ok _ => "ok" | .error (.invalid _) => "invalid" | .error (.unsupported _) => "unsupported"

def parsing : List TestCase :=
  [checkEq "=r" (okOut "=r") (some (.write, { places := [.reg .r] })),
   checkEq "+&rm" (okOut "+&rm") (some (.readWrite, { places := [.reg .r, .mem], earlyClobber := true })),
   checkEq "=a" (okOut "=a") (some (.write, { places := [.reg .a] })),
   checkEq "input 0" (okIn "0") (some { places := [.matching 0] }),
   checkEq "input rmi" (okIn "rmi") (some { places := [.reg .r, .mem, .imm] }),
   checkEq "input n" (okIn "n") (some { places := [.immNum] }),
   checkEq "input SDx" (okIn "SDx") (some { places := [.reg .S, .reg .D, .reg .x] }),
   checkEq "output without = is invalid" (kindOut "r") "invalid",
   checkEq "output =0 is invalid" (kindOut "=0") "invalid",
   checkEq "input & is invalid" (kindIn "&r") "invalid",
   checkEq "input = is invalid" (kindIn "=r") "invalid",
   checkEq "g is unsupported" (kindOut "=g") "unsupported",
   checkEq "r= is unsupported" (kindOut "r=") "unsupported",
   checkEq "alternatives are unsupported" (kindIn "r,m") "unsupported",
   checkEq "two-digit matching is unsupported" (kindIn "10") "unsupported",
   checkEq "matching with places is unsupported" (kindIn "0r") "unsupported",
   checkEq "empty is unsupported" (kindIn "") "unsupported",
   checkEq "render =&r" (AsmConstraint.renderOutput .write { places := [.reg .r], earlyClobber := true }) "=&r",
   checkEq "render +rm" (AsmConstraint.renderOutput .readWrite { places := [.reg .r, .mem] }) "+rm",
   check "inputs print back" (["0", "r", "rm", "mi", "n", "abcdSDqx"].all fun s =>
     (okIn s).map AsmConstraint.renderInput == some s),
   check "outputs print back" (["=r", "+m", "=&rm", "+&x"].all fun s =>
     (okOut s).map (fun (m, c) => c.renderOutput m) == some s)]

def refs : List TestCase :=
  [checkEq "references" (asmTemplateRefs "mov %1, %0; %%2 %= %[a] %w3 %k[b] %c12 %{%|%}")
     [.num 1, .num 0, .name "a", .num 3, .name "b", .num 12],
   checkEq "a trailing number" (asmTemplateRefs "add %0") [.num 0],
   checkEq "no references" (asmTemplateRefs "nop %% %=") []]

def elabC (src : String) (tg : Target := Target.x86_64_linux) : Program :=
  let opts : Options := { target := tg }
  let (tu, _, sys) := Syntax.parseTextFull opts.dialect "t.c" src
  (Elab.elaborate opts sys tu).1

/-- Apply `f` to every `asm` statement of every function body. -/
partial def mapAsm (f : AsmInfo → Array Expr → Array Expr → Stmt) : Stmt → Stmt
  | .asm a o i => f a o i
  | .block ls body => .block ls (body.map (mapAsm f))
  | s => s

def mutate (p : Program) (f : AsmInfo → Array Expr → Array Expr → Stmt) : Program :=
  { p with functions := p.functions.map fun fd =>
      { fd with body := fd.body.map fun b => { b with body := mapAsm f b.body } } }

def src : String :=
  "int g; int f(int x) { int y; __asm__(\"mov %1, %0\" : \"=r\"(y) : \"r\"(x) : \"cc\"); " ++
  "__asm__ volatile(\"\" : : \"m\"(g)); return y; }"

def passes (name : String) (p : Program) (tg : Target := Target.x86_64_linux) : TestCase :=
  check name (checkWellTyped tg p).isOk "the checker rejects it"
def fails (name : String) (p : Program) (tg : Target := Target.x86_64_linux) : TestCase :=
  check s!"{name} (must fail)" (!(checkWellTyped tg p).isOk) "the checker accepts it"

def setOut (c : AsmConstraint) : AsmInfo → Array Expr → Array Expr → Stmt := fun a o i =>
  .asm { a with outputs := a.outputs.map ({ · with constraint := c }) } o i

def earlyClobbered (x : AsmInput) : AsmInput :=
  { x with constraint := { x.constraint with earlyClobber := true } }

def clobberEax (a : AsmInfo) : AsmInfo :=
  { a with clobbers := a.clobbers.push "eax", inputs := a.inputs.map fun x => { x with constraint := { places := [.reg .a] } } }

def checker : List TestCase :=
  let p := elabC src
  let pa := elabC src Target.aarch64_linux
  [passes "the elaborated program" p,
   passes "the elaborated program (aarch64)" pa Target.aarch64_linux,
   fails "a register class the target lacks" (mutate pa (setOut { places := [.reg .a] })) Target.aarch64_linux,
   passes "the same class on x86-64" (mutate p (setOut { places := [.reg .a] })),
   fails "an immediate output" (mutate p (setOut { places := [.imm] })),
   fails "no places" (mutate p (setOut { places := [] })),
   fails "an operand missing" (mutate p fun a o i => .asm a o (i.extract 0 0)),
   fails "an rvalue output" (mutate p fun a o i => .asm a (o.map fun x => .mk (.conv .lvalue x) x.ty.unqual .rvalue x.loc) i),
   fails "not volatile without outputs" (mutate p fun a o i => .asm { a with volatile := false } o i),
   fails "an unknown clobber" (mutate p fun a o i => .asm { a with clobbers := a.clobbers.push "foo" } o i),
   fails "a clobber of an operand's register"
     (mutate p fun a o i => .asm (clobberEax a) o i),
   fails "a reference out of range" (mutate p fun a o i => .asm { a with template := a.template ++ " %5" } o i),
   fails "an undefined name" (mutate p fun a o i => .asm { a with template := a.template ++ " %[q]" } o i),
   fails "a matching constraint to a missing output"
     (mutate p fun a o i => .asm { a with inputs := a.inputs.map ({ · with constraint := { places := [.matching 3] } }) } o i),
   fails "an early-clobbered input"
     (mutate p fun a o i => .asm { a with inputs := a.inputs.map earlyClobbered } o i),
   fails "a basic asm with clobbers"
     (mutate p fun a o i => .asm { a with basic := true } o i)]

def suites : List (String × List TestCase) :=
  [("asm: constraints", parsing), ("asm: template references", refs), ("asm: checker", checker)]

end CFrontendTests.AsmTests
