/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# JSON values, a printer and a parser

A small JSON implementation (RFC 8259), so that the library does not
depend on the `Lean` package.

* `Json` is a JSON value. Numbers are exact decimals, `mantissa * 10 ^
  exponent`, so the parser never rounds. Object members keep their order.
* `Json.render` prints a value compactly (no whitespace), deterministically:
  the same value always gives the same bytes. Strings are escaped minimally
  (`"`, `\` and the control characters); other characters are written as
  UTF-8.
* `Json.parse` reads a value from UTF-8 bytes. It works with an explicit
  stack, so deeply nested input cannot exhaust the native stack; nesting
  deeper than `Limits.maxDepth` and numbers longer than
  `Limits.maxNumberDigits` digits are rejected with an error. Every error
  gives the line and column (in bytes, 1-based) where it was found.
-/

namespace LeanCFrontend

inductive Json where
  | null
  | bool (b : Bool)
  /-- The number `mantissa * 10 ^ exponent`. -/
  | num (mantissa : Int) (exponent : Int := 0)
  | str (s : String)
  | arr (elems : Array Json)
  /-- An object; members are kept in order, duplicates included. -/
  | obj (fields : Array (String × Json))
  deriving Repr, BEq, Inhabited

namespace Json

/-! ## Printing -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Whether the bytes of `s` from `i` on need no escaping: no `"`, `\` or
control character. -/
def plainFrom (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if b < 0x20 || b == 34 || b == 92 then false else plainFrom s (i + 1)
  else true
termination_by s.utf8ByteSize - i

/-- Append `s` as a JSON string literal. A string that needs escapes is
folded over as a list of characters (`String.toList`), which the kernel
reduces, unlike `String.foldl` (#463: a manifest's `-D` with a quote). -/
def renderString (out : String) (s : String) : String :=
  if plainFrom s 0 then out.push '"' ++ s |>.push '"'
  else
    let plain (c : Char) := c.toNat ≥ 0x20 && c != '"' && c != '\\'
    let o := s.toList.foldl (init := out.push '"') fun o c =>
      if plain c then o.push c
      else match c with
        | '"' => o ++ "\\\""
        | '\\' => o ++ "\\\\"
        | '\n' => o ++ "\\n"
        | '\t' => o ++ "\\t"
        | '\r' => o ++ "\\r"
        | '\x08' => o ++ "\\b"
        | '\x0c' => o ++ "\\f"
        | c => (o ++ "\\u00").push (hexDigit (c.toNat / 16)) |>.push (hexDigit (c.toNat % 16))
    o.push '"'

/-- Append the decimal digits of `n`. -/
def pushNat (out : String) (n : Nat) : String :=
  if n < 10 then out.push (Char.ofNat (48 + n))
  else (pushNat out (n / 10)).push (Char.ofNat (48 + n % 10))

/-- Append the decimal form of `v`. -/
def pushInt (out : String) (v : Int) : String :=
  if v < 0 then pushNat (out.push '-') v.natAbs else pushNat out v.natAbs

mutual
/-- Append the compact rendering of `j`. The recursion depth is the
nesting depth of `j`. It is structural (not `partial`), so that the
kernel computes it: a manifest's digest (`Pinned.Manifest.digest`) is the
SHA-256 of its rendering, and a consumer of `include_c` decides by kernel
reduction that the frozen manifest has the record's digest (#463). -/
def renderTo (out : String) : Json → String
  | .null => out ++ "null"
  | .bool b => out ++ (if b then "true" else "false")
  | .num m e => if e == 0 then pushInt out m else pushInt (pushInt out m |>.push 'e') e
  | .str s => renderString out s
  | .arr ⟨xs⟩ => (renderElems (out.push '[') true xs).push ']'
  | .obj ⟨fs⟩ => (renderMembers (out.push '{') true fs).push '}'
termination_by structural j => j

/-- Append the elements `xs` of an array, separated by commas (with a
comma before the first unless `first`). -/
def renderElems (out : String) (first : Bool) : List Json → String
  | [] => out
  | x :: xs => renderElems (renderTo (if first then out else out.push ',') x) false xs
termination_by structural xs => xs

/-- Append the members `fs` of an object, separated by commas (with a
comma before the first unless `first`). -/
def renderMembers (out : String) (first : Bool) : List (String × Json) → String
  | [] => out
  | (k, v) :: fs =>
    renderMembers (renderTo (renderString (if first then out else out.push ',') k |>.push ':') v) false fs
termination_by structural fs => fs
end

/-- The compact rendering of `j`. -/
def render (j : Json) : String := renderTo "" j

/-! ## Accessors -/

/-- The value of member `k` of an object (the first, if there are
several). -/
def get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj fs => (fs.find? (·.1 == k)).map (·.2)
  | _ => none

/-- The integer value of a number, if it is an integer (and, when its
exponent is positive, has at most 400 trailing zeros). -/
def int? : Json → Option Int
  | .num m e =>
    if e ≥ 0 then
      -- Bound the exponent so that `1e1000000000` is not expanded.
      if m == 0 then some 0 else if e ≤ 400 then some (m * 10 ^ e.toNat) else none
    else if m == 0 then some 0
    -- A nonzero value with fewer digits than `-e` is not an integer; this
    -- also bounds the power computed below.
    else if (-e).toNat > (toString m.natAbs).length then none
    else
      let d := 10 ^ (-e).toNat
      if m % d == 0 then some (m / d) else none
  | _ => none

/-! ## Parsing -/

/-- Resource limits of the parser. -/
structure Limits where
  /-- The deepest nesting of arrays and objects accepted. -/
  maxDepth : Nat := 10000
  /-- The most digits accepted in a number's integer and fraction parts
  together, and separately in its exponent. -/
  maxNumberDigits : Nat := 1000
  deriving Repr, Inhabited

private inductive Frame where
  | arr (acc : Array Json)
  | obj (acc : Array (String × Json)) (key : String)

/-- `line:column` of byte offset `i` (both 1-based; columns count bytes). -/
def lineCol (bs : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut start := 0
  for j in [0:min i bs.size] do
    if bs[j]! == 10 then line := line + 1; start := j + 1
  return (line, i - start + 1)

private def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
private def isDigit (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

private def hexVal (b : UInt8) : Option Nat :=
  if isDigit b then some (b - 48).toNat
  else if b ≥ 97 && b ≤ 102 then some (b - 87).toNat
  else if b ≥ 65 && b ≤ 70 then some (b - 55).toNat
  else none

private def utf8 (cp : Nat) (out : ByteArray) : ByteArray :=
  if cp < 0x80 then out.push cp.toUInt8
  else if cp < 0x800 then
    (out.push (0xC0 ||| (cp >>> 6)).toUInt8).push (0x80 ||| (cp &&& 0x3F)).toUInt8
  else if cp < 0x10000 then
    ((out.push (0xE0 ||| (cp >>> 12)).toUInt8).push (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8).push
      (0x80 ||| (cp &&& 0x3F)).toUInt8
  else
    (((out.push (0xF0 ||| (cp >>> 18)).toUInt8).push (0x80 ||| ((cp >>> 12) &&& 0x3F)).toUInt8).push
      (0x80 ||| ((cp >>> 6) &&& 0x3F)).toUInt8).push (0x80 ||| (cp &&& 0x3F)).toUInt8

/-- The value of a run of decimal digits. Long runs are split in halves, so
that the conversion is fast even for the longest numbers accepted. -/
private partial def digitsValue (bs : ByteArray) (i j : Nat) : Nat :=
  if j - i ≤ 18 then Id.run do
    let mut v := 0
    for k in [i:j] do v := v * 10 + (bs[k]! - 48).toNat
    return v
  else
    let m := (i + j) / 2
    digitsValue bs i m * 10 ^ (j - m) + digitsValue bs m j

/-- The parser, over the bytes of a document. -/
private structure P where
  bs : ByteArray
  lim : Limits

private abbrev PResult (α : Type) := Except (Nat × String) α

namespace P

def get (p : P) (i : Nat) : UInt8 := if h : i < p.bs.size then p.bs[i] else 0

def skipWs (p : P) (i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [i:p.bs.size] do
    if isWs (p.get j) then j := j + 1 else break
  return j

/-- Read 4 hex digits at `i`. -/
def hex4 (p : P) (i : Nat) : PResult Nat := do
  let mut v := 0
  for k in [0:4] do
    match hexVal (p.get (i + k)) with
    | some d => v := v * 16 + d
    | none => throw (i + k, "expected four hexadecimal digits after \\u")
  return v

/-- A string whose opening quote is at `i - 1`; returns it and the offset
after the closing quote. -/
def str (p : P) (i : Nat) : PResult (String × Nat) := do
  -- The common case: no escapes.
  let mut j := i
  let mut escaped := false
  for _ in [i:p.bs.size] do
    let b := p.get j
    if b == 34 then break
    if b == 92 then escaped := true; break
    if b < 0x20 then throw (j, "control character in a string (it must be escaped)")
    j := j + 1
  if j ≥ p.bs.size then throw (i - 1, "unterminated string")
  if !escaped then
    match String.fromUTF8? (p.bs.extract i j) with
    | some s => return (s, j + 1)
    | none => throw (i, "invalid UTF-8 in a string")
  let mut out := p.bs.extract i j
  let mut k := j
  let mut done := false
  for _ in [j:p.bs.size] do
    let b := p.get k
    if b == 34 then done := true; break
    if b < 0x20 then throw (k, "control character in a string (it must be escaped)")
    if b != 92 then out := out.push b; k := k + 1; continue
    let e := p.get (k + 1)
    match e with
    | 34 => out := out.push 34; k := k + 2
    | 92 => out := out.push 92; k := k + 2
    | 47 => out := out.push 47; k := k + 2
    | 98 => out := out.push 8; k := k + 2
    | 102 => out := out.push 12; k := k + 2
    | 110 => out := out.push 10; k := k + 2
    | 114 => out := out.push 13; k := k + 2
    | 116 => out := out.push 9; k := k + 2
    | 117 =>
      let u ← p.hex4 (k + 2)
      if u ≥ 0xD800 && u ≤ 0xDBFF then
        if p.get (k + 6) != 92 || p.get (k + 7) != 117 then
          throw (k, "a high surrogate escape must be followed by a low surrogate escape")
        let l ← p.hex4 (k + 8)
        if l < 0xDC00 || l > 0xDFFF then
          throw (k + 6, "a high surrogate escape must be followed by a low surrogate escape")
        out := utf8 (0x10000 + ((u - 0xD800) <<< 10) + (l - 0xDC00)) out; k := k + 12
      else if u ≥ 0xDC00 && u ≤ 0xDFFF then
        throw (k, "a low surrogate escape without a high surrogate")
      else out := utf8 u out; k := k + 6
    | _ => throw (k, "invalid escape sequence")
  if !done then throw (i - 1, "unterminated string")
  match String.fromUTF8? out with
  | some s => return (s, k + 1)
  | none => throw (i, "invalid UTF-8 in a string")

/-- A number starting at `i`. -/
def number (p : P) (i : Nat) : PResult (Json × Nat) := do
  let neg := p.get i == 45
  let s := if neg then i + 1 else i
  let digitsFrom (k : Nat) : Nat := Id.run do
    let mut e := k
    for _ in [k:p.bs.size] do
      if isDigit (p.get e) then e := e + 1 else break
    return e
  if !isDigit (p.get s) then throw (s, "expected a digit")
  let intEnd := digitsFrom s
  if p.get s == 48 && intEnd > s + 1 then throw (s, "leading zeros are not allowed in a number")
  let mut j := intEnd
  let mut fracStart := j
  let mut fracEnd := j
  if p.get j == 46 then
    fracStart := j + 1
    fracEnd := digitsFrom fracStart
    if fracEnd == fracStart then throw (fracStart, "expected a digit after the decimal point")
    j := fracEnd
  if (intEnd - s) + (fracEnd - fracStart) > p.lim.maxNumberDigits then
    throw (i, s!"number too long (more than {p.lim.maxNumberDigits} digits)")
  let mut exp : Int := 0
  if p.get j == 101 || p.get j == 69 then
    let mut k := j + 1
    let eneg := p.get k == 45
    if p.get k == 45 || p.get k == 43 then k := k + 1
    let e := digitsFrom k
    if e == k then throw (k, "expected a digit in the exponent")
    if e - k > p.lim.maxNumberDigits then
      throw (k, s!"exponent too long (more than {p.lim.maxNumberDigits} digits)")
    let v : Int := digitsValue p.bs k e
    exp := if eneg then -v else v
    j := e
  let mant : Nat := digitsValue p.bs s intEnd * 10 ^ (fracEnd - fracStart) +
    digitsValue p.bs fracStart fracEnd
  let m : Int := if neg then -mant else mant
  return (.num m (exp - (fracEnd - fracStart : Nat)), j)

def literal (p : P) (i : Nat) (word : String) (v : Json) : PResult (Json × Nat) := do
  let w := word.toUTF8
  for k in [0:w.size] do
    if p.get (i + k) != w[k]! then throw (i, s!"invalid literal (expected '{word}')")
  return (v, i + w.size)

/-- A scalar value (not an array or object) at `i`. -/
def scalar (p : P) (i : Nat) : PResult (Json × Nat) :=
  match p.get i with
  | 34 => do let (s, j) ← p.str (i + 1); return (.str s, j)
  | 116 => p.literal i "true" (.bool true)
  | 102 => p.literal i "false" (.bool false)
  | 110 => p.literal i "null" .null
  | b =>
    if b == 45 || isDigit b then p.number i
    else if i ≥ p.bs.size then throw (i, "unexpected end of input, expected a value")
    else throw (i, "unexpected character, expected a value")

/-- An object key and its colon, at `i` (after whitespace); returns the
key and the offset after the colon. -/
def key (p : P) (i : Nat) : PResult (String × Nat) := do
  if p.get i != 34 then throw (i, "expected a string (an object key)")
  let (k, j) ← p.str (i + 1)
  let j := p.skipWs j
  if p.get j != 58 then throw (j, "expected ':' after an object key")
  return (k, j + 1)

/-- The main loop. `value` is `some v` when a value has just been
completed (to be added to the innermost open array or object), `none` when
a value is expected at `i`. Every step either consumes input or closes a
frame, so the loop terminates; it is written as a tail-recursive function,
which the compiler turns into a loop. -/
partial def loop (p : P) (stack : Array Frame) (i : Nat) (value : Option Json) :
    PResult (Json × Nat) := do
  match value with
  | none =>
    let i := p.skipWs i
    match p.get i with
    | 91 | 123 =>
      if stack.size ≥ p.lim.maxDepth then
        throw (i, s!"too deeply nested (more than {p.lim.maxDepth} levels of arrays and objects)")
      let isArr := p.get i == 91
      let j := p.skipWs (i + 1)
      if isArr then
        if p.get j == 93 then loop p stack (j + 1) (some (.arr #[]))
        else loop p (stack.push (.arr #[])) j none
      else
        if p.get j == 125 then loop p stack (j + 1) (some (.obj #[]))
        else
          let (k, j) ← p.key j
          loop p (stack.push (.obj #[] k)) j none
    | _ =>
      if i < p.bs.size && (p.get i == 93 || p.get i == 125) then
        throw (i, "unexpected closing bracket, expected a value")
      let (v, j) ← p.scalar i
      loop p stack j (some v)
  | some v =>
    match stack.back? with
    | none => return (v, i)
    | some fr =>
      let stack := stack.pop
      let j := p.skipWs i
      match fr with
      | .arr acc =>
        let acc := acc.push v
        match p.get j with
        | 44 => loop p (stack.push (.arr acc)) (j + 1) none
        | 93 => loop p stack (j + 1) (some (.arr acc))
        | _ => throw (j, "expected ',' or ']' in an array")
      | .obj acc k =>
        let acc := acc.push (k, v)
        match p.get j with
        | 44 =>
          let (k', j') ← p.key (p.skipWs (j + 1))
          loop p (stack.push (.obj acc k')) j' none
        | 125 => loop p stack (j + 1) (some (.obj acc))
        | _ => throw (j, "expected ',' or '}' in an object")

end P

/-- Parse a JSON document (one value, with optional whitespace around
it). -/
def parseBytes (bs : ByteArray) (lim : Limits := {}) : Except String Json :=
  let p : P := { bs, lim }
  let r : PResult Json := do
    let (v, i) ← p.loop #[] 0 none
    let i := p.skipWs i
    if i < bs.size then throw (i, "unexpected characters after the JSON value")
    return v
  match r with
  | .ok v => .ok v
  | .error (i, msg) =>
    let (l, c) := lineCol bs i
    .error s!"JSON error at line {l}, column {c}: {msg}"

/-- Parse a JSON document from a string. -/
def parse (s : String) (lim : Limits := {}) : Except String Json := parseBytes s.toUTF8 lim

end Json

end LeanCFrontend
