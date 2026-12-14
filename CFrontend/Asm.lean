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

namespace CFrontend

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

/-- AArch64: the classes `r` (`x0`–`x28` and `x30`, not the frame pointer
`x29` or the stack pointer) and `x` (`v0`–`v15`), and the registers
`x0`–`x28` and `x30` by their `x` and `w` names and the SIMD and
floating-point registers `v0`–`v31` by their `v`, `q`, `d`, `s`, `h` and
`b` names. -/
def aarch64 : AsmTarget where
  regClasses :=
    [(.r, ((List.range 31).filter (· != 29)).map (s!"x{·}")), (.x, (List.range 16).map (s!"v{·}"))]
  clobberRegs :=
    let gp := (List.range 31).filter (· != 29)
    (gp.map fun i => (s!"x{i}", s!"x{i}")) ++ (gp.map fun i => (s!"w{i}", s!"x{i}")) ++
    (["v", "q", "d", "s", "h", "b"].flatMap fun p => (List.range 32).map fun i => (s!"{p}{i}", s!"v{i}"))
  unsupportedClobbers :=
    ["sp", "x29", "w29"] ++ ((List.range 32).map fun i => s!"z{i}") ++ ((List.range 16).map fun i => s!"p{i}")

end AsmTarget

/-- The name a clobber denotes: a leading `%` is dropped (GCC accepts it). -/
def asmClobberName (s : String) : String :=
  if s.startsWith "%" then (s.drop 1).toString else s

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

end CFrontend

namespace CFrontend

/-- `asmRenameRefs` on a template's bytes (`AsmInfo.bytes`), each byte read
as the character of that code (so the bytes that are not ASCII, which are
never part of a reference's syntax, are kept); `f` must map ASCII names
to ASCII names. -/
def asmRenameRefsBytes (f : String → String) (bs : Array UInt8) : Array UInt8 :=
  ((asmRenameRefs f (String.ofList (bs.toList.map fun b => Char.ofNat b.toNat))).toList.map
    fun c => c.toNat.toUInt8).toArray

end CFrontend
