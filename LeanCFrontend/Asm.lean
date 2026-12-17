/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Inline assembly: constraints, clobbers and templates

The structured form of GNU `asm` operand constraints, for the documented
subset (PLAN.md, *Statements*, *Inline assembly*), with its textual syntax;
the per-target facts about them (which register classes a target has, and
which register names a clobber may list), which `Target` records; and the
operand references of an extended `asm` template.

The textual syntax is that of the GCC manual (*Extended Asm*, *Simple
Constraints*, *Modifiers* and *Machine Constraints*), restricted to the
subset:

* an output constraint is `=` (write-only) or `+` (read-write), then an
  optional `&` (early clobber), then one or more places, not all
  immediates (an immediate among them is dropped: GCC never uses it);
* an input constraint is one or more places, or a single matching digit;
* a place is a register class (`r`, `q`, `a`, `b`, `c`, `d`, `S`, `D`, `x`),
  memory (`m`), an immediate (`i`: an integer constant, or on x86-64 an
  address constant) or an immediate integer known at compile time (`n`).

Anything else (other letters, `g`, `X`, `p`, `o`, `V`, `<`, `>`, `E`, `F`,
`s`, the modifiers `%`, `#`, `*`, `?`, `!`, several comma-separated
alternatives, multi-digit matching constraints, whitespace) is outside the
subset and is rejected with a diagnostic.
-/

namespace LeanCFrontend

/-- A register class of a constraint. Its meaning is the target's:
* x86-64: `r` and `q` any general register; `a`, `b`, `c`, `d`, `S` and `D`
  the registers `rax`, `rbx`, `rcx`, `rdx`, `rsi` and `rdi`; `x` an SSE
  register;
* AArch64: `r` a general register (`x0`–`x30`), `x` a floating-point or SIMD
  register `v0`–`v15`. The other classes do not exist there. -/
inductive AsmReg where
  | r | q | a | b | c | d | S | D | x
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A place a constraint allows the operand in. -/
inductive AsmPlace where
  /-- A register of the class. -/
  | reg (cls : AsmReg)
  /-- Memory (`m`): the operand is the object itself. -/
  | mem
  /-- An immediate (`i`): an integer, or where the target allows it
  (`AsmTarget.symbolicImm`) an address constant. -/
  | imm
  /-- An immediate integer with a known value (`n`). -/
  | immNum
  /-- The same place as output operand `n` (`0`–`9`): an input only. -/
  | matching (n : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A constraint: the places it allows, in the order written, and the
early-clobber flag (`&`, outputs only: the output may be written before the
inputs are read, so it does not share a register with an input). -/
structure AsmConstraint where
  places : List AsmPlace
  earlyClobber : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- How an output operand is accessed: `=` writes it, `+` reads and writes
it. -/
inductive AsmOutputMode where
  | write
  | readWrite
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace AsmReg
def letter : AsmReg → Char
  | .r => 'r' | .q => 'q' | .a => 'a' | .b => 'b' | .c => 'c' | .d => 'd'
  | .S => 'S' | .D => 'D' | .x => 'x'

def ofLetter? : Char → Option AsmReg
  | 'r' => some .r | 'q' => some .q | 'a' => some .a | 'b' => some .b | 'c' => some .c
  | 'd' => some .d | 'S' => some .S | 'D' => some .D | 'x' => some .x
  | _ => none

def all : List AsmReg := [.r, .q, .a, .b, .c, .d, .S, .D, .x]
end AsmReg

namespace AsmPlace
def render : AsmPlace → String
  | .reg cls => cls.letter.toString
  | .mem => "m"
  | .imm => "i"
  | .immNum => "n"
  | .matching n => toString n

def isReg : AsmPlace → Bool
  | .reg _ => true
  | _ => false

def isImm : AsmPlace → Bool
  | .imm | .immNum => true
  | _ => false

def isMatching : AsmPlace → Bool
  | .matching _ => true
  | _ => false
end AsmPlace

namespace AsmConstraint
/-- Whether some place is a register. -/
def hasReg (c : AsmConstraint) : Bool := c.places.any AsmPlace.isReg
def hasMem (c : AsmConstraint) : Bool := c.places.contains .mem
def hasImm (c : AsmConstraint) : Bool := c.places.any AsmPlace.isImm

/-- The output operand a matching constraint refers to. -/
def matching? (c : AsmConstraint) : Option Nat :=
  match c.places with
  | [.matching n] => some n
  | _ => none

/-- The text of the constraint after any `=`/`+`: `&`, then the places. -/
def renderBody (c : AsmConstraint) : String :=
  (if c.earlyClobber then "&" else "") ++ String.join (c.places.map AsmPlace.render)

def renderInput (c : AsmConstraint) : String := c.renderBody

def renderOutput (m : AsmOutputMode) (c : AsmConstraint) : String :=
  (match m with | .write => "=" | .readWrite => "+") ++ c.renderBody

/-- Why a constraint is refused: it is `invalid` (GCC rejects it too) or
outside the supported subset (`unsupported`, which GCC may accept). -/
inductive ParseError where
  | invalid (msg : String)
  | unsupported (msg : String)
  deriving Repr, Inhabited, BEq

/-- The places of a constraint body (after any `=`, `+` and `&`). -/
def parsePlaces (cs : List Char) : Except ParseError (List AsmPlace) := do
  if cs.isEmpty then throw (.unsupported "an empty constraint")
  if cs.all Char.isDigit then
    if cs.length == 1 then return [.matching (cs[0]!.toNat - '0'.toNat)]
    throw (.unsupported "a matching constraint of more than one digit")
  let mut out := #[]
  for ch in cs do
    match ch with
    | 'm' => out := out.push .mem
    | 'i' => out := out.push .imm
    | 'n' => out := out.push .immNum
    | _ =>
      match AsmReg.ofLetter? ch with
      | some cls => out := out.push (.reg cls)
      | none =>
        if ch.isDigit then throw (.unsupported "a matching constraint combined with other places")
        if ch == ',' then throw (.unsupported "several constraint alternatives")
        throw (.unsupported s!"the constraint letter '{ch}'")
  return out.toList

/-- Parse an output constraint. -/
def parseOutput (s : String) : Except ParseError (AsmOutputMode × AsmConstraint) := do
  let cs := s.toList
  let (mode, rest) ← match cs with
    | '=' :: r => pure (AsmOutputMode.write, r)
    | '+' :: r => pure (.readWrite, r)
    | _ =>
      if cs.contains '=' || cs.contains '+' then
        throw (.unsupported "'=' or '+' not at the start of an output constraint")
      throw (.invalid "an output constraint without '=' or '+'")
  let (ec, rest) := match rest with
    | '&' :: r => (true, r)
    | r => (false, r)
  if rest.all Char.isDigit && rest.length == 1 then
    throw (.invalid "a matching constraint on an output")
  let places ← parsePlaces rest
  -- An output is written, so it is never an immediate: GCC rejects an
  -- output that can only be one, and never uses an immediate among other
  -- places (`"=ri"` is `"=r"`), so such a place is dropped.
  if places.all AsmPlace.isImm then throw (.invalid "an output constraint that only allows an immediate")
  return (mode, { places := places.filter (!·.isImm), earlyClobber := ec })

/-- Parse an input constraint. -/
def parseInput (s : String) : Except ParseError AsmConstraint := do
  let cs := s.toList
  if cs.contains '=' || cs.contains '+' then throw (.invalid "'=' or '+' in an input constraint")
  if cs.contains '&' then throw (.invalid "'&' in an input constraint")
  return { places := ← parsePlaces cs }
/-- x86-64's `N` (`AsmTarget.byteImm`) in a constraint resolved for an
operand: `n` when the operand is an integer constant that `N` accepts
(`fits`) and `n` is not already among the places, and otherwise nothing.
The other characters are kept. -/
def resolveByteImm (text : String) (fits : Bool) : String := Id.run do
  let mut out : List Char := []
  let mut haveN := text.toList.contains 'n'
  for ch in text.toList do
    if ch == 'N' then
      if fits && !haveN then out := out ++ ['n']; haveN := true
    else out := out ++ [ch]
  return String.ofList out

/-- The values `N` accepts: an integer of `width` bits whose value as a
signed integer of that width is from 0 to 255 (GCC compares the constant
in the operand's mode, so `(unsigned char)200` is not one). -/
def byteImmFits (width : Nat) (v : Int) : Bool :=
  let m : Int := 2 ^ width
  let r := v % m
  let s := if width > 0 && r ≥ m / 2 then r - m else r
  0 ≤ s && s ≤ 255
end AsmConstraint

/-- The inline-assembly facts of a target. Registers are named by a
canonical name (`rax`, `x0`, `v0`, ...). -/
structure AsmTarget where
  /-- The register classes the target has, each with the registers it
  allows (other than the stack and frame pointers). -/
  regClasses : List (AsmReg × List String)
  /-- The register names a clobber list may name (a leading `%` is
  dropped), each with the register it denotes. The stack and frame pointers
  are not among them. -/
  clobberRegs : List (String × String)
  /-- Register names GCC accepts in a clobber list (or warns about), which
  are not supported: the stack and frame pointers and the vector registers
  of extensions beyond the baseline. -/
  unsupportedClobbers : List String := []
  /-- The largest operand, in bytes, a register holds. -/
  regOperandSize : Nat := 8
  /-- The punctuation characters `c` for which `%c` in an extended
  template is an operand of the target's own (GCC's *x86 Operand
  Modifiers*: `%*`, `%+`, `%;`, `%~`, `%^`, `%!`), printed by GCC as the
  target defines; none on AArch64, where GCC rejects them all. -/
  punctuation : List Char := []
  /-- Punctuation operands GCC accepts only in cases outside the subset
  (x86-64's `%&`, the local-dynamic TLS base name, which it accepts only
  with local-dynamic TLS references). -/
  unsupportedPunctuation : List Char := []
  /-- Whether an `i` operand may be a symbolic address constant (`&g`, a
  string literal, `g + 4`): GCC accepts them on x86-64, and rejects them
  on AArch64 ("impossible constraint"). -/
  symbolicImm : Bool := false
  /-- Whether the target has GCC's `N` constraint, an unsigned 8-bit
  immediate (x86-64, for the port numbers of `in` and `out`): an integer
  constant whose value, as a signed integer of the operand's width, is
  from 0 to 255. The elaborator resolves it (`docs/AST.md`, *Inline
  assembly*), so it is not an `AsmPlace`. AArch64's `N` means something
  else, which is not supported. -/
  byteImm : Bool := false
  deriving Inhabited, BEq, DecidableEq

namespace AsmTarget

/-- Whether the target has the register class. -/
def hasClass (t : AsmTarget) (cls : AsmReg) : Bool := t.regClasses.any (·.1 == cls)

/-- The registers a constraint allows the operand in. -/
def constraintRegs (t : AsmTarget) (c : AsmConstraint) : List String :=
  c.places.flatMap fun
    | .reg cls => (t.regClasses.lookup cls).getD []
    | _ => []

/-- The registers a clobber list names. -/
def clobbered (t : AsmTarget) (clobbers : List String) : List String :=
  clobbers.filterMap fun n => t.clobberRegs.lookup n

/-- Whether the clobbers take every register a constraint allows (and it
allows some): the operand has no register left. -/
def regsClobbered (t : AsmTarget) (clobbers : List String) (c : AsmConstraint) : Bool :=
  let rs := t.constraintRegs c
  !rs.isEmpty && rs.all (t.clobbered clobbers).contains

/-- x86-64: the classes of the subset, and the general registers (other
than `rsp` and `rbp`) by every name GCC accepts, `xmm0`–`xmm15`, the x87
stack, `mm0`–`mm7`, `fpsr` and `flags`. -/
def x86_64 : AsmTarget where
  regClasses :=
    let gp := ["rax", "rbx", "rcx", "rdx", "rsi", "rdi"] ++ (List.range 8).map (s!"r{· + 8}")
    [(.r, gp), (.q, gp), (.a, ["rax"]), (.b, ["rbx"]), (.c, ["rcx"]), (.d, ["rdx"]),
     (.S, ["rsi"]), (.D, ["rdi"]), (.x, (List.range 16).map (s!"xmm{·}"))]
  clobberRegs :=
    let named (r : String) (ns : List String) := ns.map (·, r)
    let self (ns : List String) := ns.map fun n => (n, n)
    named "rax" ["rax", "eax", "ax", "al", "ah"] ++ named "rbx" ["rbx", "ebx", "bx", "bl", "bh"] ++
    named "rcx" ["rcx", "ecx", "cx", "cl", "ch"] ++ named "rdx" ["rdx", "edx", "dx", "dl", "dh"] ++
    named "rsi" ["rsi", "esi", "si", "sil"] ++ named "rdi" ["rdi", "edi", "di", "dil"] ++
    self ((List.range 8).map (s!"r{· + 8}")) ++ self ((List.range 16).map (s!"xmm{·}")) ++
    self ["st"] ++ self ((List.range 7).map (s!"st({· + 1})")) ++
    self ((List.range 8).map (s!"mm{·}")) ++ self ["fpsr", "flags"]
  unsupportedClobbers :=
    ["rsp", "esp", "sp", "spl", "rbp", "ebp", "bp", "bpl"] ++
    ((List.range 16).map fun i => s!"xmm{i + 16}") ++ ((List.range 32).map fun i => s!"ymm{i}") ++
    ((List.range 32).map fun i => s!"zmm{i}") ++ ((List.range 8).map fun i => s!"k{i}")
  punctuation := ['*', '+', ';', '~', '^', '!']
  unsupportedPunctuation := ['&']
  symbolicImm := true
  byteImm := true

/-- AArch64: the classes `r` (`x0`–`x28` and `x30`, not the frame pointer
`x29` or the stack pointer) and `x` (`v0`–`v15`), and the registers
`x0`–`x28` and `x30` by their `x` and `w` names and the SIMD and
floating-point registers `v0`–`v31` by their `v`, `q`, `d`, `s`, `h` and
`b` names. GCC also accepts the general registers as `r0`–`r30`, which are
not supported. -/
def aarch64 : AsmTarget where
  regClasses :=
    [(.r, ((List.range 31).filter (· != 29)).map (s!"x{·}")), (.x, (List.range 16).map (s!"v{·}"))]
  clobberRegs :=
    let gp := (List.range 31).filter (· != 29)
    (gp.map fun i => (s!"x{i}", s!"x{i}")) ++ (gp.map fun i => (s!"w{i}", s!"x{i}")) ++
    (["v", "q", "d", "s", "h", "b"].flatMap fun p => (List.range 32).map fun i => (s!"{p}{i}", s!"v{i}"))
  unsupportedClobbers :=
    ["sp", "wsp", "x29", "w29"] ++ ((List.range 31).map fun i => s!"r{i}") ++
    ((List.range 32).map fun i => s!"z{i}") ++ ((List.range 16).map fun i => s!"p{i}")

end AsmTarget

/-- The name a clobber denotes: a leading `%` is dropped (GCC accepts it). -/
def asmClobberName (s : String) : String :=
  if s.startsWith "%" then (s.drop 1).toString else s

/-! ## Explicit register variables

A GCC local explicit register variable (GCC manual, *Local Register
Variables*), `register long r10 __asm__("r10") = x;`, names a register of
one of the target's classes. When the variable itself is an operand of an
extended `asm` and the constraint allows its register, the operand is in that
register. -/

/-- What the name in a register variable's `asm` label denotes. -/
inductive AsmRegVarName where
  /-- A register of one of the target's register classes, by its canonical
  name. -/
  | reg (canonical : String)
  /-- A register name GCC accepts that is outside the subset: the stack and
  frame pointers, registers of no class of the subset (the x87 stack, MMX,
  the vector registers of extensions), and registers by number. -/
  | unsupported
  /-- Not a register name of the target (GCC: "invalid register name"). -/
  | invalid
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AsmTarget

/-- The registers of the target's classes. -/
def classRegs (t : AsmTarget) : List String := t.regClasses.flatMap (·.2)

/-- The registers of a class (none if the target does not have it). -/
def regsOf (t : AsmTarget) (cls : AsmReg) : List String := (t.regClasses.lookup cls).getD []

/-- Classify the name of a register variable's `asm` label: the names a
clobber may list (a leading `%` dropped), when they denote a register of one
of the target's classes. -/
def regVarName (t : AsmTarget) (raw : String) : AsmRegVarName :=
  let n := asmClobberName raw
  match t.clobberRegs.lookup n with
  | some r => if t.classRegs.contains r then .reg r else .unsupported
  | none =>
    if t.unsupportedClobbers.contains n || (!n.isEmpty && n.all Char.isDigit) then .unsupported
    else .invalid

/-- A register a register variable may name, for a variable of an integer
or pointer type (`float = false`: a general register, class `r`) or of a
floating type (`float = true`: class `x`, the SSE or SIMD and floating-point
registers). -/
def regVarOK (t : AsmTarget) (float : Bool) (r : String) : Bool :=
  (t.regsOf (if float then .x else .r)).contains r

/-- The register a constraint confines its operand to, when it allows
exactly one register and nothing else (`"=a"`, `"D"`). -/
def singleReg (t : AsmTarget) (c : AsmConstraint) : Option String :=
  if c.places.all AsmPlace.isReg then
    match (t.constraintRegs c).eraseDups with
    | [r] => some r
    | _ => none
  else none

end AsmTarget

/-- An operand of an `asm` statement, for the rules of explicit register
variables: its constraint; when the operand is itself a register variable
(`AsmTarget.regVarName`), the variable's name and register (`var`); and
whether it is an expression other than a register variable that names one
(`mentions`), which is not supported: GCC treats some of these as the
variable, with its register (`"r"((long)r10)`, `"r"(r10 + 0)`, `"r"(!r10)`),
and others as other values (`"r"(r10 + 1)`). -/
structure AsmPinOperand where
  constraint : AsmConstraint
  var : Option (String × String) := none
  mentions : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Why the register variables among an `asm` statement's operands are
refused. Operands are numbered as in the template (outputs, then inputs; the
implicit input of a `+` output has the output's number). -/
inductive AsmPinProblem where
  /-- Operand `k` is a register variable whose register the clobbers name
  (GCC: "'asm' specifier for variable conflicts with 'asm' clobber
  list"). -/
  | clobbered (k : Nat) (reg : String)
  /-- Operand `k` is a register variable whose register its constraint does
  not allow, or a matching input in `reg` whose output its own constraint or
  register variable does not confine to `reg`: GCC may then put the value
  elsewhere, which is not supported. -/
  | notAllowed (k : Nat) (reg : String)
  /-- Operand `k` names a register variable without being one: not
  supported. -/
  | mentions (k : Nat)
  /-- Two operands GCC requires in different registers are both in `reg`
  (GCC: "invalid hard register usage", "impossible constraints"). -/
  | conflict (k l : Nat) (reg : String)
  /-- Operand `l` may have no register but `reg` left, which the register
  variable `k` takes, or two inputs with different values would share
  `reg`; GCC accepts some of these and rejects others, depending on its
  register allocation: not supported. -/
  | shared (k l : Nat) (reg : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An operand as `AsmTarget.pinProblem` compares them: its number, the
register variable it is (its name and register), the registers it may be
in, and whether its constraint allows registers only (so that it has no
other place to go). -/
structure AsmPinSlot where
  k : Nat
  var : Option (String × String)
  regs : List String
  regOnly : Bool
  deriving Inhabited

namespace AsmTarget

/-- The first problem with the register variables among the operands of an
`asm` statement, with `outs` its outputs (with their modes), `ins` its
inputs and `clobbers` its clobbers (the names as `asmClobberName` gives
them), or `none`:

* no operand names a register variable without being one;
* no register variable operand has its register clobbered;
* each one's constraint allows its register; a matching input that is a
  register variable matches an output that is a register variable in the
  same register, or whose constraint allows only that register;
* no two outputs that are register variables are in one register, and no
  other output has only registers that output register variables take;
* two inputs (the implicit input of each `+` output included) in one
  register are the same register variable, and no other input has only
  registers that input register variables take (a matching input's
  registers are its output's);
* no early-clobbered output is in the register of an input, or has only
  registers that input register variables take, and no input that is not a
  register variable has only the register of an early-clobbered register
  variable output.

Two outputs, or an early-clobbered output and an input, that are register
variables in one register, and a register variable paired with an operand
that allows only registers and is not a matching input, are a `conflict`
(GCC rejects them); other pairs, two different input register variables in
one register among them (which GCC accepts), are `shared` (unsupported). -/
def pinProblem (t : AsmTarget) (outs : List (AsmOutputMode × AsmPinOperand)) (ins : List AsmPinOperand)
    (clobbers : List String) : Option AsmPinProblem := Id.run do
  let nOut := outs.length
  let ops : List AsmPinOperand := outs.map (·.2) ++ ins
  let clob := t.clobbered clobbers
  for (op, k) in ops.zipIdx do
    if op.mentions then return some (.mentions k)
  for (op, k) in ops.zipIdx do
    if let some (_, r) := op.var then
      if clob.contains r then return some (.clobbered k r)
  for (op, k) in ops.zipIdx do
    if let some (_, r) := op.var then
      match op.constraint.matching? with
      | some m =>
        match (outs[m]?).map (·.2) with
        | some o =>
          match o.var with
          | some (_, r') => if r' != r then return some (.conflict m k r)
          | none => if t.singleReg o.constraint != some r then return some (.notAllowed k r)
        | none => pure ()
      | none => if !(t.constraintRegs op.constraint).contains r then return some (.notAllowed k r)
  let regOnly (c : AsmConstraint) : Bool := c.places.all AsmPlace.isReg
  let slot (k : Nat) (o : AsmPinOperand) : AsmPinSlot :=
    match o.var with
    | some (v, r) => { k, var := some (v, r), regs := [r], regOnly := true }
    | none => { k, var := none, regs := (t.constraintRegs o.constraint).eraseDups, regOnly := regOnly o.constraint }
  -- A pair of slots with a register variable `p` and another slot `q`.
  let check (p q : AsmPinSlot) (qMatching : Bool) : Option AsmPinProblem :=
    match p.var, q.var with
    | some (v, r), some (w, r') =>
      if r == r' && v != w then some (.shared (min p.k q.k) (max p.k q.k) r) else none
    | some (_, r), none =>
      if !q.regs.isEmpty && q.regs.all (· == r) then
        some (if q.regOnly && !qMatching then .conflict (min p.k q.k) (max p.k q.k) r
          else .shared (min p.k q.k) (max p.k q.k) r)
      else none
    | _, _ => none
  -- Outputs.
  let outSlots := outs.zipIdx.map fun ((_, o), m) => slot m o
  for p in outSlots do
    for q in outSlots do
      if p.k != q.k && p.var.isSome then
        -- Two output register variables in one register conflict even when
        -- they are the same variable.
        match p.var, q.var with
        | some (_, r), some (_, r') => if r == r' && p.k < q.k then return some (.conflict p.k q.k r)
        | _, _ => if let some pr := check p q false then return some pr
  -- Inputs, then the implicit inputs of the `+` outputs. A matching input
  -- that is not a register variable may be in its output's registers.
  let inSlots : List (AsmPinSlot × Bool) :=
    ins.zipIdx.map (fun (i, k) =>
      match i.var, i.constraint.matching? with
      | none, some m =>
        match outSlots[m]? with
        | some o => ({ o with k := nOut + k, var := none }, true)
        | none => (slot (nOut + k) i, true)
      | _, _ => (slot (nOut + k) i, false)) ++
    (outs.zipIdx.filter (·.1.1 == .readWrite)).map fun ((_, o), m) => (slot m o, false)
  for (p, _) in inSlots do
    for (q, qm) in inSlots do
      if p.k != q.k && p.var.isSome then
        if let some pr := check p q qm then return some pr
  -- Early-clobbered outputs against the inputs other than their own (the
  -- implicit input, and inputs matching it).
  for ((o, m), os) in outs.zipIdx.zip outSlots do
    if o.2.constraint.earlyClobber then
      for (is, qm) in inSlots do
        let own := is.k == m ||
          (is.k ≥ nOut && ((ins[is.k - nOut]?).bind (·.constraint.matching?)) == some m)
        if !own then
          match os.var, is.var with
          | some (_, r), some (_, r') => if r == r' then return some (.conflict m is.k r)
          | some _, none => if let some pr := check os is qm then return some pr
          | none, some _ => if let some pr := check is os false then return some pr
          | none, none => pure ()
  return none

end AsmTarget

/-- An operand reference in an extended `asm` template, or a `%` sequence
that is not one. -/
inductive AsmRef where
  | num (n : Nat)
  | name (s : String)
  /-- `%` and a punctuation character that is not one of `%=`, `%%`, `%{`,
  `%|` and `%}`: some targets give it a meaning (x86-64 has `%;`, `%~`,
  ..., `AsmTarget.punctuation`); GCC rejects the others. -/
  | punct (c : Char)
  /-- A malformed reference, which GCC rejects: `%` at the end or before
  whitespace, modifier letters without an operand, an unterminated
  `%[name`. -/
  | bad (msg : String)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The scanner state of `asmTemplateRefs`. -/
inductive AsmScan where
  | text
  /-- After a `%`. -/
  | pct
  /-- After a `%` and operand-modifier letters. -/
  | mods
  | num (n : Nat)
  | name (acc : List Char)

/-- The operand references of an extended `asm` template: each `%`, then
any letters (operand modifiers such as `%w0` and `%k[x]`), then a decimal
operand number or a bracketed operand name. `%%`, `%=`, `%{`, `%|` and `%}`
are not references; any other `%` sequence is a `punct` or `bad` entry. -/
def asmTemplateRefs (s : String) : List AsmRef :=
  go s.toList .text []
where
  go : List Char → AsmScan → List AsmRef → List AsmRef
    | [], .num n, acc => (AsmRef.num n :: acc).reverse
    | [], .text, acc => acc.reverse
    | [], .pct, acc => (AsmRef.bad "a '%' at the end of the template" :: acc).reverse
    | [], .mods, acc => (AsmRef.bad "an operand modifier without an operand" :: acc).reverse
    | [], .name _, acc => (AsmRef.bad "an operand name without its closing ']'" :: acc).reverse
    | c :: rest, .text, acc => go rest (if c == '%' then .pct else .text) acc
    | c :: rest, .pct, acc =>
      if c == '%' || c == '=' || c == '{' || c == '|' || c == '}' then go rest .text acc
      else if c.isAlpha then go rest .mods acc
      else if c.isDigit then go rest (.num (c.toNat - '0'.toNat)) acc
      else if c == '[' then go rest (.name []) acc
      else if c.isWhitespace then go rest .text (.bad "a '%' before whitespace" :: acc)
      else go rest .text (.punct c :: acc)
    | c :: rest, .mods, acc =>
      if c.isAlpha then go rest .mods acc
      else if c.isDigit then go rest (.num (c.toNat - '0'.toNat)) acc
      else if c == '[' then go rest (.name []) acc
      else go rest (if c == '%' then .pct else .text) (.bad "an operand modifier without an operand" :: acc)
    | c :: rest, .num n, acc =>
      if c.isDigit then go rest (.num (10 * n + (c.toNat - '0'.toNat))) acc
      else go rest (if c == '%' then .pct else .text) (.num n :: acc)
    | c :: rest, .name nm, acc =>
      if c == ']' then go rest .text (.name (String.ofList nm.reverse) :: acc)
      else go rest (.name (c :: nm)) acc

/-- The template with every operand name `n` in a reference (`%[n]`,
`%w[n]`) replaced by `f n`; the rest is unchanged. -/
def asmRenameRefs (f : String → String) (s : String) : String :=
  String.ofList (go s.toList .text [])
where
  go : List Char → AsmScan → List Char → List Char
    | [], .name nm, acc => acc.reverse ++ '[' :: nm.reverse
    | [], _, acc => acc.reverse
    | c :: rest, .text, acc => go rest (if c == '%' then .pct else .text) (c :: acc)
    | c :: rest, .pct, acc =>
      if c == '%' || c == '=' || c == '{' || c == '|' || c == '}' then go rest .text (c :: acc)
      else if c.isAlpha then go rest .mods (c :: acc)
      else if c == '[' then go rest (.name []) acc
      else go rest .text (c :: acc)
    | c :: rest, .mods, acc =>
      if c.isAlpha then go rest .mods (c :: acc)
      else if c == '[' then go rest (.name []) acc
      else go rest (if c == '%' then .pct else .text) (c :: acc)
    | c :: rest, .num _, acc => go rest .text (c :: acc)
    | c :: rest, .name nm, acc =>
      if c == ']' then go rest .text (']' :: ((f (String.ofList nm.reverse)).toList.reverse ++ '[' :: acc))
      else go rest (.name (c :: nm)) acc

end LeanCFrontend

namespace LeanCFrontend

/-- `asmRenameRefs` on a template's bytes (`AsmInfo.bytes`), each byte read
as the character of that code (so the bytes that are not ASCII, which are
never part of a reference's syntax, are kept); `f` must map ASCII names
to ASCII names. -/
def asmRenameRefsBytes (f : String → String) (bs : Array UInt8) : Array UInt8 :=
  ((asmRenameRefs f (String.ofList (bs.toList.map fun b => Char.ofNat b.toNat))).toList.map
    fun c => c.toNat.toUInt8).toArray

end LeanCFrontend
