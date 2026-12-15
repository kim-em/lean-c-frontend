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
   checkEq "no references" (asmTemplateRefs "nop %% %=") [],
   checkEq "an unterminated name" (asmTemplateRefs "# %[a")
     [.bad "an operand name without its closing ']'"],
   checkEq "a modifier without an operand" (asmTemplateRefs "%c x %w")
     [.bad "an operand modifier without an operand", .bad "an operand modifier without an operand"],
   checkEq "a trailing %" (asmTemplateRefs "# %") [.bad "a '%' at the end of the template"],
   checkEq "% before a space" (asmTemplateRefs "% x") [.bad "a '%' before whitespace"],
   checkEq "punctuation" (asmTemplateRefs "%; %0") [.punct ';', .num 0],
   checkEq "renaming names" (asmRenameRefs (· ++ "_") "%[asm] %w[a] %%[b] %0 [c] %[d")
     "%[asm_] %w[a_] %%[b] %0 [c] %[d"]

def elabC (src : String) (tg : Target := Target.x86_64_linux) : Program :=
  let opts : Options := { target := tg }
  let (tu, _, sys) := Syntax.parseTextFull opts.dialect "t.c" src
  (Elab.elaborate opts sys tu).1

/-- Apply `f` to the `asm` statement number `k` (in the order of the
blocks), leaving the others. -/
partial def mapAsm (k : Nat) (f : AsmInfo → Array Expr → Array Expr → Stmt) : Stmt → StateM Nat Stmt
  | .asm a o i => do
    let n ← modifyGet fun n => (n, n + 1)
    return if n == k then f a o i else .asm a o i
  | .block ls body => return .block ls (← body.mapM (mapAsm k f))
  | s => pure s

/-- Mutate asm statement `k` (the first by default) of the program. -/
def mutate (p : Program) (f : AsmInfo → Array Expr → Array Expr → Stmt) (k : Nat := 0) : Program :=
  let (fs, _) := (p.functions.mapM fun fd => do
      match fd.body with
      | some b => return { fd with body := some { b with body := ← mapAsm k f b.body } }
      | none => return fd : StateM Nat _).run 0
  { p with functions := fs }

def src : String :=
  "int g; int f(int x) { int y; __asm__(\"mov %1, %0\" : \"=r\"(y) : \"r\"(x) : \"cc\"); " ++
  "__asm__ volatile(\"\" : : \"m\"(g)); return y; }"

def passes (name : String) (p : Program) (tg : Target := Target.x86_64_linux) : TestCase :=
  check name (checkWellTyped tg p).isOk "the checker rejects it"
def fails (name : String) (p : Program) (tg : Target := Target.x86_64_linux) : TestCase :=
  check s!"{name} (must fail)" (!(checkWellTyped tg p).isOk) "the checker accepts it"
/-- `p` passes, and fails after the mutation. -/
def onlyFails (name : String) (p : Program) (f : AsmInfo → Array Expr → Array Expr → Stmt)
    (tg : Target := Target.x86_64_linux) : List TestCase :=
  [passes s!"{name}: the unmutated program" p tg, fails name (mutate p f) tg]

def setOut (c : AsmConstraint) : AsmInfo → Array Expr → Array Expr → Stmt := fun a o i =>
  .asm { a with outputs := a.outputs.map ({ · with constraint := c }) } o i

def setIn (k : Nat) (c : AsmConstraint) : AsmInfo → Array Expr → Array Expr → Stmt := fun a o i =>
  .asm { a with inputs := a.inputs.modify k ({ · with constraint := c }) } o i

def readWrite (o : AsmOutput) : AsmOutput := { o with mode := .readWrite }

def raIn (x : AsmInput) : AsmInput := { x with constraint := { places := [.reg .r, .reg .a] } }

def clobberEaxRA (a : AsmInfo) : AsmInfo :=
  { a with clobbers := a.clobbers.push "eax", inputs := a.inputs.map raIn }

/-- Make the outputs read-write and reference operand `n`. -/
def rwRef (n : Nat) (a : AsmInfo) : AsmInfo :=
  { a with template := a.template ++ s!" %{n}", outputs := a.outputs.map readWrite }

def earlyClobbered (x : AsmInput) : AsmInput :=
  { x with constraint := { x.constraint with earlyClobber := true } }

def clobberEax (a : AsmInfo) : AsmInfo :=
  { a with clobbers := a.clobbers.push "eax", inputs := a.inputs.map fun x => { x with constraint := { places := [.reg .a] } } }

/-- Eleven register outputs and an input matching the first. -/
def srcEleven : String :=
  "int f(int x) { int a,b,c,d,e,g,h,i,j,k,l; __asm__(\"\" : \"=r\"(a), \"=r\"(b), \"=r\"(c), " ++
  "\"=r\"(d), \"=r\"(e), \"=r\"(g), \"=r\"(h), \"=r\"(i), \"=r\"(j), \"=r\"(k), \"=r\"(l) : \"0\"(x)); " ++
  "return a+b+c+d+e+g+h+i+j+k+l; }"

def checker : List TestCase :=
  let p := elabC src
  let pa := elabC src Target.aarch64_linux
  let basic := elabC "void f(void) { __asm__(\"nop\"); }"
  let two := elabC "int f(int x, int y) { int o; __asm__(\"\" : \"=r\"(o) : \"0\"(x), \"r\"(y)); return o; }"
  let eleven := elabC srcEleven
  let sym := elabC "int g; int *gp; void f(void) { __asm__ volatile(\"# %c0\" : : \"i\"(&g)); }"
  let symLong := elabC "int g; void f(void) { __asm__ volatile(\"# %c0\" : : \"i\"((long)&g)); }"
  let agg := elabC "struct S { long a, b, c; }; void f(struct S *s) { __asm__(\"# %0\" : \"=rm\"(*s)); }"
  let clobImm := elabC "void f(void) { __asm__ volatile(\"# %0\" : : \"ai\"(3 + 4) : \"eax\"); }"
  -- An address in a register, on aarch64 and x86-64: made an `i`
  -- immediate by mutation.
  let regA := elabC "int g; void f(void) { __asm__ volatile(\"# %0\" : : \"r\"(&g)); }" Target.aarch64_linux
  let regX := elabC "int g; void f(void) { __asm__ volatile(\"# %0\" : : \"r\"(&g)); }"
  let cvLoad := elabC "int g; int *const volatile p = &g; void f(void) { __asm__ volatile(\"# %0\" : : \"r\"(p)); }"
  let weakC := elabC ("extern int w __attribute__((weak)); int a, b; " ++
    "void f(void) { __asm__ volatile(\"# %0\" : : \"r\"(&w ? &a : &b)); }")
  let weakD := elabC ("int w __attribute__((weak)) = 1; int a, b; " ++
    "void f(void) { __asm__ volatile(\"# %0\" : : \"r\"(&w ? &a : &b)); }")
  let clobSym := elabC "int g; void f(void) { __asm__ volatile(\"# %c0\" : : \"ai\"(&g) : \"eax\"); }"
  let aiArith := elabC "int h[4]; void f(void) { __asm__ volatile(\"# %c0\" : : \"ai\"(&h[1])); }"
  let asImm : AsmInfo → Array Expr → Array Expr → Stmt := setIn 0 { places := [.imm] }
  [passes "the elaborated program" p,
   passes "the elaborated program (aarch64)" pa Target.aarch64_linux,
   fails "a register class the target lacks" (mutate pa (setOut { places := [.reg .a] })) Target.aarch64_linux,
   passes "the same class on x86-64" (mutate p (setOut { places := [.reg .a] })),
   fails "an immediate output" (mutate p (setOut { places := [.imm] })),
   fails "no places" (mutate p (setOut { places := [] })),
   fails "an operand missing" (mutate p fun a o i => .asm a o (i.extract 0 0)),
   fails "an rvalue output" (mutate p fun a o i => .asm a (o.map fun x => .mk (.conv .lvalue x false) x.ty.unqual .rvalue x.loc) i),
   fails "not volatile without outputs" (mutate p (fun a o i => .asm { a with volatile := false } o i) 1),
   fails "an unknown clobber" (mutate p fun a o i => .asm { a with clobbers := a.clobbers.push "foo" } o i),
   fails "a clobber of an operand's register"
     (mutate p fun a o i => .asm (clobberEax a) o i),
   passes "a clobber of one of an operand's registers"
     (mutate p fun a o i => .asm (clobberEaxRA a) o i),
   fails "a reference out of range" (mutate p fun a o i => .asm { a with template := a.template ++ " %5" } o i),
   fails "an undefined name" (mutate p fun a o i => .asm { a with template := a.template ++ " %[q]" } o i),
   fails "an unterminated name" (mutate p fun a o i => .asm { a with template := a.template ++ " # %[a" } o i),
   fails "a modifier without an operand" (mutate p fun a o i => .asm { a with template := a.template ++ " %c" } o i),
   passes "the implicit input of a '+' output"
     (mutate p fun a o i => .asm (rwRef 2 a) o i),
   fails "beyond the implicit inputs"
     (mutate p fun a o i => .asm (rwRef 3 a) o i),
   fails "a matching constraint to a missing output" (mutate p (setIn 0 { places := [.matching 3] })),
   fails "an early-clobbered input"
     (mutate p fun a o i => .asm { a with inputs := a.inputs.map earlyClobbered } o i)] ++
  onlyFails "a basic asm with clobbers" basic (fun a o i => .asm { a with clobbers := #["cc"] } o i) ++
  onlyFails "two inputs matching one output" two (setIn 1 { places := [.matching 0] }) ++
  [passes "matching output 9" (mutate eleven (setIn 0 { places := [.matching 9] }))] ++
  onlyFails "matching output 10" eleven (setIn 0 { places := [.matching 10] }) ++
  -- Milestone 13 forms.
  [passes "x86-64 punctuation operands" (mutate p fun a o i => .asm { a with template := a.template ++ " %; %* %~" } o i),
   fails "punctuation on aarch64" (mutate pa (fun a o i => .asm { a with template := a.template ++ " %;" } o i))
     Target.aarch64_linux,
   fails "other punctuation" (mutate p fun a o i => .asm { a with template := a.template ++ " %@" } o i),
   passes "template bytes" (mutate p fun a o i => .asm { a with template := "\uFFFD", bytes := some #[0xff] } o i),
   fails "template bytes that are UTF-8" (mutate p fun a o i => .asm { a with template := "a", bytes := some #[0x61] } o i),
   fails "template bytes that are not the template" (mutate p fun a o i => .asm { a with template := "a", bytes := some #[0xff] } o i),
   passes "a symbolic immediate" sym,
   passes "a symbolic immediate converted to long" symLong,
   fails "a symbolic immediate on aarch64" sym Target.aarch64_linux,
   passes "an address in a register on aarch64" regA Target.aarch64_linux,
   fails "an address as an immediate on aarch64" (mutate regA asImm) Target.aarch64_linux,
   passes "an address as an immediate on x86-64" (mutate regX asImm),
   passes "a const volatile pointer in a register" cvLoad,
   fails "a const volatile pointer as an immediate" (mutate cvLoad asImm),
   passes "a condition on a weak symbol's address in a register" weakC,
   fails "a condition on an undefined weak symbol's address as an immediate" (mutate weakC asImm),
   passes "a condition on a defined weak symbol's address as an immediate" (mutate weakD asImm),
   passes "a clobbered input that is a symbolic immediate" clobSym,
   passes "an address with arithmetic that may be in a register" aiArith,
   fails "a clobbered input that is an address with arithmetic"
     (mutate aiArith fun a o i => .asm { a with clobbers := a.clobbers.push "eax" } o i),
   fails "an immediate that is a pointer variable"
     (mutate sym fun a o i => .asm a o (i.map fun x => match x.node with
       | .addrOf y => .mk (.conv .lvalue (.mk (.var (.global "gp")) x.ty .lvalue x.loc) false) x.ty .rvalue x.loc
       | _ => x)),
   passes "a write-only aggregate in memory" agg,
   fails "a read-write aggregate in memory" (mutate agg fun a o i => .asm { a with outputs := a.outputs.map readWrite } o i),
   passes "a clobbered input that is an immediate" clobImm,
   fails "a clobbered input that is not an immediate"
     (mutate clobImm fun a o i => .asm { a with inputs := a.inputs.map fun x => { x with constraint := { places := [.reg .a] } } } o i)]

def suites : List (String × List TestCase) :=
  [("asm: constraints", parsing), ("asm: template references", refs), ("asm: checker", checker)]

end CFrontendTests.AsmTests
