/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Preprocess.Internal.Token
import LeanCFrontend.Elab.Literals

/-!
# `#if` expressions

The controlling expression of `#if` and `#elif` (C11 6.10.1), after macro
replacement and the evaluation of `defined` and the `__has_*` operators.
Evaluation is in the target's `intmax_t` and `uintmax_t` (C11 6.10.1p4):

* an identifier that remains is 0, except `true` and `false` in C23 (C23
  6.10.2p4), which are 1 and 0;
* integer constants have the type `intmax_t` unless they have a `u` suffix
  or do not fit it (then `uintmax_t`, with a warning for a decimal constant,
  as GCC does);
* character constants have the values the elaborator gives them
  (`LeanCFrontend/Elab/Literals.lean`); `u8`, `u` and `U` constants have
  unsigned types, and act as `uintmax_t`;
* the usual arithmetic conversions apply between signed and unsigned
  operands; signed overflow wraps with a warning, as in GCC;
* `/` and `%` by zero are errors when evaluated; the unevaluated operands of
  `&&`, `||` and `?:` are only type-checked;
* a shift by a negative count shifts the other way, and a shift by the width
  or more gives 0 (or -1 for a negative signed value shifted right), as in
  GCC.
-/

namespace LeanCFrontend.InternalCpp

/-- A value: its mathematical value and whether its type is `uintmax_t`. -/
structure IfVal where
  v : Int
  u : Bool
  deriving Inhabited, Repr, BEq

/-- What the evaluator needs from the configuration. -/
structure IfCfg where
  dialect : Dialect
  target : Target
  /-- Width of `intmax_t`. -/
  width : Nat := 64
  /-- The directive is in a system header: its operand is read with a
  system header's rules, whatever file its tokens were spelled in (a
  macro's), as GCC 14 reads it (#626). -/
  sys : Bool := false

/-- A diagnostic of the evaluator: the index of its token, whether it is
about the token's value as a character constant (its escapes, its length:
GCC 14 reports one at the token's expansion site, the outermost macro name
for a token from a macro, #628, where it reports the others at the token's
spelling), its identifier and its message. -/
abbrev IfDiag := Nat × Bool × String × String

/-- The state of the evaluator: the tokens, the position, and the warnings. -/
structure IfSt where
  toks : Array Tok
  i : Nat := 0
  warnings : Array IfDiag := #[]

abbrev IfM := StateT IfSt (Except IfDiag)

namespace IfEval

variable (cfg : IfCfg)

def modulus (cfg : IfCfg) : Int := (2 ^ cfg.width : Nat)
def smax (cfg : IfCfg) : Int := (2 ^ (cfg.width - 1) : Nat) - 1

/-- Wrap to the type's range. -/
def norm (u : Bool) (v : Int) : IfVal :=
  let m := modulus cfg
  let r := v % m
  let r := if r < 0 then r + m else r
  if u then ⟨r, true⟩ else ⟨if r > smax cfg then r - m else r, false⟩

/-- Fail at the current token; with `value`, about its value as a
character constant (`IfDiag`). -/
def fail (msg : String) (id := "cpp.if-syntax") (value := false) : IfM α := do
  throw ((← get).i, value, id, msg)

def warn (msg : String) (id := "cpp.if-overflow") (value := false) : IfM Unit :=
  modify fun s => { s with warnings := s.warnings.push (s.i, value, id, msg) }

def peek? : IfM (Option Tok) := do
  let s ← get
  return s.toks[s.i]?

def advance : IfM Unit := modify fun s => { s with i := s.i + 1 }

def isOp (t : Tok) (o : String) : Bool := t.kind == .punct && t.text == o

/-- Signed arithmetic that wraps, with a warning when it overflows (if
evaluated). -/
def arith (ev : Bool) (u : Bool) (v : Int) : IfM IfVal := do
  let r := norm cfg u v
  if ev && !u && r.v != v then warn "integer overflow in preprocessor expression"
  return r

/-- The usual arithmetic conversions. -/
def conv (a b : IfVal) : IfVal × IfVal × Bool :=
  if a.u || b.u then (norm cfg true a.v, norm cfg true b.v, true) else (a, b, false)

/-- The value of an integer constant. -/
def number (t : Tok) : IfM IfVal := do
  -- Digit separators (C23) must be between digits, as the frontend's lexer
  -- checks (`0x'1` is invalid).
  if t.text.contains '\'' && !Syntax.digitSeparatorsValid t.text.toList then
    fail s!"invalid digit separator in '{t.text}'" "cpp.if-number"
  let s := if cfg.dialect.std == .c23 then String.ofList (t.text.toList.filter (· != '\'')) else t.text
  match Syntax.parsePPNumber cfg.dialect s with
  | .error (id, msg) => fail msg id
  | .ok (.float _) => fail s!"floating constant in preprocessor expression" "cpp.if-number"
  | .ok (.int lit) =>
    -- A binary constant before C23 is a GNU extension: an error in the ISO
    -- dialects outside system headers, as in the lexer (`Token.gnuOnly`)
    -- and as GCC 14's -pedantic-errors (#603).
    if lit.base == .binary && !cfg.dialect.gnu && cfg.dialect.std != .c23 && !cfg.sys then
      fail s!"binary constant '{t.text}' requires C23, a GNU dialect or '__extension__'" "lex.binary-constant"
    if lit.value ≥ (modulus cfg).toNat then
      fail s!"integer constant '{t.text}' is too large for its type" "cpp.if-number"
    if lit.unsigned then return ⟨lit.value, true⟩
    if lit.value > (smax cfg).toNat then
      if lit.base == .decimal then
        warn s!"integer constant '{t.text}' is so large that it is unsigned" "cpp.if-unsigned"
      return ⟨lit.value, true⟩
    return ⟨lit.value, false⟩
  | .ok _ => fail s!"invalid integer constant '{t.text}' in preprocessor expression" "cpp.if-number"

/-- The value of a character constant, as the elaborator computes it. -/
def charConst (t : Tok) : IfM IfVal := do
  -- In a directive in a system header, lexed with a system header's rules
  -- (an unknown escape is its character, #626).
  let (ts, ds) := Syntax.lex cfg.dialect "" t.text (sysHeader := cfg.sys)
  if let some d := ds[0]? then fail d.message d.id (value := true)
  -- A GNU escape (`'\e'`, `'\x{41}'`) in an ISO dialect, outside system
  -- headers: an error, as in a literal outside `#if` (`Token.gnuOnly`) and
  -- as GCC 14's -pedantic-errors (#626, #603).
  if let some (id, msg) := ts[0]?.bind (·.gnuOnly) then
    if !cfg.sys then fail msg id (value := true)
  match ts[0]?.map (·.kind) with
  | some (Syntax.TokKind.char lit) =>
    let tg := cfg.target
    let units := Elab.encodeElems lit.pfx lit.elems
    let ek := Elab.elemKind tg (cfg.dialect.std == .c23) lit.pfx
    -- An escape out of range for the code unit (C11 6.4.4.4p9): like GCC's
    -- preprocessor, a warning, in every mode (so that the external
    -- preprocessor, which reports GCC's warning, agrees); the unit keeps its
    -- low bits, as in the elaborator with `-fpermissive`.
    let limit := 2 ^ tg.intWidth (match lit.pfx with | .none | .utf8 => .char | _ => ek)
    let units ← if units.any (· ≥ limit) then do
        warn "escape sequence out of range for the character constant's type" "cpp.if-escape" (value := true)
        pure (units.map (· % limit))
      else pure units
    match lit.pfx with
    | .none =>
      if units.size == 1 then return ⟨Elab.wrapTo tg .char units[0]!, false⟩
      warn "multi-character character constant" "cpp.multichar" (value := true)
      let v := units.foldl (fun acc u => acc * 256 + (u % 256 : Nat)) (0 : Nat)
      return ⟨Elab.wrapTo tg .int v, false⟩
    | .utf8 =>
      if units.size != 1 then fail "character constant too long for its type" "cpp.if-char" (value := true)
      return ⟨Elab.wrapTo tg ek units[0]!, !tg.isSigned ek⟩
    | pfx =>
      -- C23 6.4.4.5p2: a UTF-16 or UTF-32 character constant is one code
      -- unit. Otherwise, as in the elaborator (and GCC): the value of the
      -- last code unit, with a warning.
      if units.size != 1 then
        if cfg.dialect.std == .c23 && (pfx == .utf16 || pfx == .utf32) then
          fail "character constant must be a single code unit" "cpp.if-char" (value := true)
        warn "character constant too long for its type" "cpp.if-char" (value := true)
      let v := Elab.wrapTo tg ek (units.back?.getD 0)
      return ⟨v, !tg.isSigned ek⟩
  | _ => fail s!"invalid character constant {t.text}" "cpp.if-char" (value := true)

def prec (t : Tok) : Nat :=
  if t.kind != .punct then 0 else
  match t.text with
  | "||" => 1 | "&&" => 2 | "|" => 3 | "^" => 4 | "&" => 5
  | "==" | "!=" => 6
  | "<" | ">" | "<=" | ">=" => 7
  | "<<" | ">>" => 8
  | "+" | "-" => 9
  | "*" | "/" | "%" => 10
  | _ => 0

/-- The two's-complement bits of a value. -/
def bits (a : IfVal) : Nat := (norm cfg true a.v).v.toNat

def apply (ev : Bool) (op : String) (a b : IfVal) : IfM IfVal := do
  let bool (p : Bool) : IfVal := ⟨if p then 1 else 0, false⟩
  if op == "<<" || op == ">>" then
    -- The type is that of the left operand.
    let n := b.v
    let left := (op == "<<") == (n ≥ 0)
    let k := n.natAbs
    if left then
      if k ≥ cfg.width then return norm cfg a.u 0
      return ← arith cfg ev a.u (a.v * (2 ^ k : Nat))
    if k ≥ cfg.width then return norm cfg a.u (if a.v < 0 then -1 else 0)
    return norm cfg a.u (a.v.fdiv (2 ^ k : Nat))
  let (x, y, u) := conv cfg a b
  match op with
  | "*" => arith cfg ev u (x.v * y.v)
  | "/" | "%" =>
    if y.v == 0 then
      if ev then fail "division by zero in #if" "cpp.if-division-by-zero"
      return norm cfg u 0
    if op == "/" then arith cfg ev u (x.v.tdiv y.v) else return norm cfg u (x.v.tmod y.v)
  | "+" => arith cfg ev u (x.v + y.v)
  | "-" => arith cfg ev u (x.v - y.v)
  | "<" => return bool (x.v < y.v)
  | ">" => return bool (x.v > y.v)
  | "<=" => return bool (x.v ≤ y.v)
  | ">=" => return bool (x.v ≥ y.v)
  | "==" => return bool (x.v == y.v)
  | "!=" => return bool (x.v != y.v)
  | "&" => return norm cfg u (Int.ofNat (bits cfg x &&& bits cfg y))
  | "^" => return norm cfg u (Int.ofNat (bits cfg x ^^^ bits cfg y))
  | "|" => return norm cfg u (Int.ofNat (bits cfg x ||| bits cfg y))
  | _ => fail s!"unknown operator '{op}'"


mutual

partial def primary (ev : Bool) (depth : Nat) : IfM IfVal := do
  if depth > 512 then fail "#if expression nested too deeply" "cpp.if-depth"
  let some t ← peek? | fail "#if expression ends unexpectedly"
  match t.kind with
  -- Evaluated before advancing, so that their diagnostics are the
  -- constant's (with its macro expansions).
  | .number => do let v ← number cfg t; advance; return v
  | .char => do let v ← charConst cfg t; advance; return v
  | .ident =>
    advance
    if cfg.dialect.std == .c23 && t.text == "true" then return ⟨1, false⟩
    return ⟨0, false⟩
  | .punct =>
    if isOp t "(" then
      advance
      let v ← comma ev (depth + 1)
      let some c ← peek? | fail "missing ')' in expression"
      if !isOp c ")" then fail s!"missing ')' in expression, found '{c.text}'"
      advance
      return v
    else if isOp t "-" || isOp t "+" || isOp t "~" || isOp t "!" then
      advance
      let a ← primary ev (depth + 1)
      if t.text == "-" then arith cfg ev a.u (-a.v)
      else if t.text == "+" then return a
      else if t.text == "~" then return norm cfg a.u (-a.v - 1)
      else return ⟨if a.v == 0 then 1 else 0, false⟩
    else fail s!"token '{t.text}' is not valid in preprocessor expressions"
  | _ => fail s!"token '{t.text}' is not valid in preprocessor expressions"

/-- Binary operators by precedence climbing; `minPrec` is the lowest
precedence accepted. -/
partial def binary (ev : Bool) (depth : Nat) (minPrec : Nat) : IfM IfVal := do
  let mut lhs ← primary ev depth
  repeat
    let some t ← peek? | break
    let p := prec t
    if p == 0 || p < minPrec then break
    advance
    if t.text == "&&" || t.text == "||" then
      -- The right operand is evaluated only when it decides the result.
      let isAnd := t.text == "&&"
      let decided := if isAnd then lhs.v == 0 else lhs.v != 0
      let rhs ← binary (ev && !decided) depth (p + 1)
      let r := if isAnd then lhs.v != 0 && rhs.v != 0 else lhs.v != 0 || rhs.v != 0
      lhs := ⟨if r then 1 else 0, false⟩
    else
      let rhs ← binary ev depth (p + 1)
      lhs ← apply cfg ev t.text lhs rhs
  return lhs

partial def cond (ev : Bool) (depth : Nat) : IfM IfVal := do
  let c ← binary ev depth 1
  let some t ← peek? | return c
  if !isOp t "?" then return c
  advance
  let a ← comma (ev && c.v != 0) (depth + 1)
  let some k ← peek? | fail "'?' without following ':'"
  if !isOp k ":" then fail "'?' without following ':'"
  advance
  let b ← cond (ev && c.v == 0) (depth + 1)
  let (a, b, _) := conv cfg a b
  return if c.v != 0 then a else b

partial def comma (ev : Bool) (depth : Nat) : IfM IfVal := do
  let mut v ← cond ev depth
  repeat
    let some t ← peek? | break
    if !isOp t "," then break
    advance
    v ← cond ev depth
  return v

end

end IfEval

/-- Evaluate a controlling expression. Returns the value or an error, and
the warnings. -/
def evalIf (cfg : IfCfg) (toks : Array Tok) : Except IfDiag (IfVal × Array IfDiag) := do
  if toks.isEmpty then throw (0, false, "cpp.if-syntax", "#if with no expression")
  let (v, s) ← (IfEval.comma cfg true 0).run { toks }
  if let some t := toks[s.i]? then
    throw (s.i, false, "cpp.if-syntax", s!"missing binary operator before token '{t.text}'")
  return (v, s.warnings)

end LeanCFrontend.InternalCpp
