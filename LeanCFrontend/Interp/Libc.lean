/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Basic

/-!
# The libc model

The functions PLAN.md lists: `printf`, `puts`, `putchar`, `malloc`,
`calloc`, `free`, `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`,
`strcmp`, `strcpy`, `abort` and `exit`. They are written from the
descriptions in C11 7.21–7.24 and 7.22.3, with glibc's documented choices
where C leaves one (`%p` prints `0x…` hexadecimal, and `(nil)` for a null
pointer). Any other external function is `unsupported`.
-/

namespace LeanCFrontend.Interp

open Ast

def emit (bs : ByteArray) : M Unit := modify fun s => { s with out := s.out ++ bs }
def emitStr (s : String) : M Unit := emit s.toUTF8

def asPtr (v : Value) (loc : SrcPos) : M Ptr := do
  match v with
  | .ptr p => return p
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected a pointer, got {repr v}"

/-- The numeric bytes at `[p, p + n)`, checking the access. Indeterminate
bytes are undefined here (C11 7.24.1: the functions compare and copy
values of type `unsigned char`). -/
def readNumBytes (p : Ptr) (n : Nat) (loc : SrcPos) (what : String) : M ByteArray := do
  if n == 0 then return .empty
  let (id, o) ← checkAccess p n 1 false loc
  let bs ← readBytes id o n
  let mut out := ByteArray.emptyWithCapacity n
  for b in bs do
    match ← byteValue b with
    | some v => out := out.push (UInt8.ofNat v)
    | none => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte"
  return out

/-- The length of the string at `p`, checking that it is terminated inside
its object. -/
def strLen (p : Ptr) (loc : SrcPos) (what : String) : M Nat := do
  match p with
  | .addr id o =>
    let a ← getAlloc id
    if !a.live then
      if a.kind == .heap then ub "use-after-free" loc s!"{what} reads freed memory"
      else ub "dead-object" loc s!"{what} reads '{a.name}' after the end of its lifetime"
    if o < 0 || o > a.size then ub "out-of-bounds" loc s!"{what} reads outside '{a.name}'"
    let mut i := o.toNat
    repeat
      if i ≥ a.size then ub "out-of-bounds" loc s!"{what} reads past the end of '{a.name}' without finding a null character"
      match a.bytes[i]! with
      | .lit 0 => break
      | .undef => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte of '{a.name}'"
      | _ => i := i + 1
    return i - o.toNat
  | _ => let _ ← checkAccess p 1 1 false loc; return 0

def cString (p : Ptr) (loc : SrcPos) (what : String) : M ByteArray := do
  let n ← strLen p loc what
  readNumBytes p n loc what

/-- Copy `n` bytes, keeping pointer fragments and indeterminate bytes, and
the effective types (C11 6.5p6). -/
def copyBytes (dst src : Ptr) (n : Nat) (loc : SrcPos) : M Unit := do
  if n == 0 then return
  let (sid, so) ← checkAccess src n 1 false loc
  let (did, doff) ← checkAccess dst n 1 true loc
  let d ← getAlloc did
  if d.readOnly then ub "modify-const" loc s!"write to the read-only object '{d.name}'"
  let declared := d.declared
  let bs ← readBytes sid so n
  let tags ← readTags sid so n
  writeBytes did doff bs
  if !declared then copyTags did doff tags

def overlap (a b : Ptr) (n : Nat) : Bool :=
  match a, b with
  | .addr x o, .addr y p => x == y && o < p + n && p < o + n
  | _, _ => false

/-! ## printf -/

structure Spec where
  left : Bool := false
  plus : Bool := false
  space : Bool := false
  alt : Bool := false
  zero : Bool := false
  width : Nat := 0
  prec : Option Nat := none
  length : String := ""

def pad (sp : Spec) (sign pfx body : String) (zeroOk : Bool := true) : String :=
  let len := sign.length + pfx.length + body.length
  if len ≥ sp.width then sign ++ pfx ++ body
  else
    let n := sp.width - len
    if sp.left then sign ++ pfx ++ body ++ "".pushn ' ' n
    else if sp.zero && zeroOk then sign ++ pfx ++ "".pushn '0' n ++ body
    else "".pushn ' ' n ++ sign ++ pfx ++ body

def digitsIn (base : Nat) (upper : Bool) (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits base n)
  if upper then s.toUpper else s

/-- The bytes `printf` writes for format `fmt` and the variadic arguments
`args` (C11 7.21.6.1). -/
def printfBytes (fmt : ByteArray) (args : Array (QualType × Value)) (loc : SrcPos) : M ByteArray := do
  let s0 ← get
  let p := s0.ctx.prog
  let t := s0.ctx.target
  let mut out : ByteArray := .empty
  let mut i := 0
  let mut ai := 0
  let n := fmt.size
  while i < n do
    let c := fmt[i]!
    if c != '%'.toUInt8 then
      out := out.push c; i := i + 1; continue
    i := i + 1
    let mut sp : Spec := {}
    -- Flags.
    repeat
      if i ≥ n then break
      let f := Char.ofNat fmt[i]!.toNat
      if f == '-' then sp := { sp with left := true }
      else if f == '+' then sp := { sp with plus := true }
      else if f == ' ' then sp := { sp with space := true }
      else if f == '#' then sp := { sp with alt := true }
      else if f == '0' then sp := { sp with zero := true }
      else break
      i := i + 1
    -- The next argument, checked against what the conversion expects.
    let next (want : String) (ok : QualType → Bool) (ai : Nat) : M (Value × Nat) := do
      match args[ai]? with
      | none => ub "printf-format" loc s!"printf: no argument for a conversion that expects {want}"
      | some (ty, v) =>
        if !ok ty then ub "printf-format" loc s!"printf: a conversion that expects {want} is given an argument of another type"
        return (v, ai + 1)
    let isIntOf (sz : Nat) (ty : QualType) : Bool :=
      match intKindOf? p ty.ty with
      | some k => (t.intLayout k).size == sz && k != .bool
      | none => false
    -- Width.
    if i < n && fmt[i]! == '*'.toUInt8 then
      i := i + 1
      let (v, ai') ← next "an int (the width)" (isIntOf 4) ai
      ai := ai'
      let w ← forceInt v none loc
      if w < 0 then sp := { sp with left := true, width := w.natAbs } else sp := { sp with width := w.toNat }
    else
      while i < n && fmt[i]! ≥ '0'.toUInt8 && fmt[i]! ≤ '9'.toUInt8 do
        sp := { sp with width := sp.width * 10 + (fmt[i]! - '0'.toUInt8).toNat }; i := i + 1
    -- Precision.
    if i < n && fmt[i]! == '.'.toUInt8 then
      i := i + 1
      if i < n && fmt[i]! == '*'.toUInt8 then
        i := i + 1
        let (v, ai') ← next "an int (the precision)" (isIntOf 4) ai
        ai := ai'
        let pr ← forceInt v none loc
        sp := { sp with prec := if pr < 0 then none else some pr.toNat }
      else
        let mut pr := 0
        while i < n && fmt[i]! ≥ '0'.toUInt8 && fmt[i]! ≤ '9'.toUInt8 do
          pr := pr * 10 + (fmt[i]! - '0'.toUInt8).toNat; i := i + 1
        sp := { sp with prec := some pr }
    -- Length modifier.
    let mut len := ""
    repeat
      if i ≥ n then break
      let f := Char.ofNat fmt[i]!.toNat
      if f == 'h' || f == 'l' || f == 'z' || f == 'j' || f == 't' || f == 'L' then
        len := len.push f; i := i + 1
      else break
    if i ≥ n then unsupported "printf-conversion" loc "printf: incomplete conversion specification"
    let conv := Char.ofNat fmt[i]!.toNat
    i := i + 1
    let intSize : Option Nat := match len with
      | "" | "h" | "hh" => some 4
      | "l" | "ll" | "z" | "j" | "t" => some 8
      | _ => none
    match conv with
    | '%' => out := out.push '%'.toUInt8
    | 'd' | 'i' | 'u' | 'x' | 'X' | 'o' =>
      let some sz := intSize | unsupported "printf-conversion" loc s!"printf: length modifier '{len}' is not supported"
      let (v, ai') ← next s!"an integer of {sz} bytes" (isIntOf sz) ai
      ai := ai'
      let x ← forceInt v none loc
      let signed := conv == 'd' || conv == 'i'
      let w := match len with | "hh" => 8 | "h" => 16 | _ => 8 * sz
      let bits := toBits w x
      let val : Int := if signed then ofBitsSigned w bits else bits
      let base := match conv with | 'x' | 'X' => 16 | 'o' => 8 | _ => 10
      let mut body := if val == 0 && sp.prec == some 0 then "" else digitsIn base (conv == 'X') val.natAbs
      if let some pr := sp.prec then
        if body.length < pr then body := "".pushn '0' (pr - body.length) ++ body
      if conv == 'o' && sp.alt && !body.startsWith "0" then body := "0" ++ body
      let sign := if !signed then "" else if val < 0 then "-" else if sp.plus then "+" else if sp.space then " " else ""
      let pfx := if sp.alt && val != 0 && (conv == 'x' || conv == 'X') then (if conv == 'x' then "0x" else "0X") else ""
      out := out ++ (pad sp sign pfx body (sp.prec.isNone)).toUTF8
    | 'c' =>
      let (v, ai') ← next "an int" (isIntOf 4) ai
      ai := ai'
      let x ← forceInt v none loc
      let body := ByteArray.empty.push (UInt8.ofNat (toBits 8 x))
      let padding := if sp.width > 1 then "".pushn ' ' (sp.width - 1) else ""
      out := if sp.left then out ++ body ++ padding.toUTF8 else out ++ padding.toUTF8 ++ body
    | 's' =>
      let (v, ai') ← next "a pointer to a string" (fun ty => ty.ty matches .pointer _) ai
      ai := ai'
      let q ← asPtr v loc
      if q == .null then ub "null-dereference" loc "printf: %s given a null pointer"
      let body ← match sp.prec with
        | none => cString q loc "printf %s"
        | some pr =>
          -- At most `pr` bytes; no null character is needed before them.
          match q with
          | .addr id o =>
            if pr > 0 then let _ ← checkAccess q 1 1 false loc
            let a ← getAlloc id
            let mut k := 0
            while k < pr && o + k < a.size && a.bytes[(o + k).toNat]! != .lit 0 do k := k + 1
            readNumBytes q k loc "printf %s"
          | _ => cString q loc "printf %s"
      let padding := if sp.width > body.size then "".pushn ' ' (sp.width - body.size) else ""
      out := if sp.left then out ++ body ++ padding.toUTF8 else out ++ padding.toUTF8 ++ body
    | 'p' =>
      let (v, ai') ← next "a pointer" (fun ty => ty.ty matches .pointer _) ai
      ai := ai'
      let q ← asPtr v loc
      let addr ← ptrAddress q
      let body := if q == .null then "(nil)" else "0x" ++ digitsIn 16 false addr
      out := out ++ (pad { sp with zero := false } "" "" body).toUTF8
    | 'f' | 'F' | 'e' | 'E' | 'g' | 'G' =>
      if len == "L" then unsupported "printf-conversion" loc "printf: long double conversions are not supported"
      let (v, ai') ← next "a double" (fun ty => ty.ty == .float .double) ai
      ai := ai'
      let .float bits := v | internal loc "printf: expected a double value"
      let fmtD := LeanCFrontend.Float.binary64
      let body := LeanCFrontend.Float.formatPrintf fmtD bits conv sp.prec sp.alt
      let nan := LeanCFrontend.Float.isNaN fmtD bits
      -- A NaN's sign is part of its unspecified payload: both are permitted.
      let neg ← if nan then pure ((← choose 2) == 1)
        else pure (LeanCFrontend.Float.isNegative fmtD bits)
      let sign := if neg then "-" else if sp.plus then "+" else if sp.space then " " else ""
      let finite := !nan && !LeanCFrontend.Float.isInf fmtD bits
      out := out ++ (pad sp sign "" body finite).toUTF8
    | c => unsupported "printf-conversion" loc s!"printf: the conversion '%{c}' is not supported"
  return out

/-! ## Dispatch -/

/-- Call the libc function `name`, or report it unsupported. `args` are the
arguments with their types. -/
def callLibc (name : String) (args : Array (QualType × Value)) (loc : SrcPos) : M Value := do
  let arg (i : Nat) : M Value := match args[i]? with
    | some (_, v) => pure v
    | none => ub "incompatible-call" loc s!"{name} called with too few arguments"
  let argPtr (i : Nat) : M Ptr := do asPtr (← arg i) loc
  let argInt (i : Nat) : M Int := do forceInt (← arg i) none loc
  let argSize (i : Nat) : M Nat := do return toBits 64 (← argInt i)
  match name with
  | "printf" =>
    let fmt ← cString (← argPtr 0) loc "printf"
    let bs ← printfBytes fmt (args.extract 1 args.size) loc
    emit bs
    return .int bs.size
  | "puts" =>
    let bs ← cString (← argPtr 0) loc "puts"
    emit (bs.push 10)
    return .int (bs.size + 1)
  | "putchar" =>
    let c := toBits 8 (← argInt 0)
    emit (ByteArray.empty.push (UInt8.ofNat c))
    return .int c
  | "malloc" | "calloc" =>
    let n ← if name == "malloc" then argSize 0 else do
      let a ← argSize 0
      let b ← argSize 1
      pure (a * b)
    if n ≥ 2 ^ 40 then return .ptr .null
    let fill := if name == "calloc" then MByte.lit 0 else .undef
    let id ← newAlloc name .heap n 16 (Array.replicate n fill) none
    return .ptr (.addr id 0)
  | "free" =>
    match ← argPtr 0 with
    | .null => return .void
    | .addr id 0 =>
      let a ← getAlloc id
      if a.kind != .heap then ub "invalid-free" loc s!"free of '{a.name}', which was not allocated by malloc"
      if !a.live then ub "double-free" loc "free of memory that was already freed"
      killAlloc id
      return .void
    | _ => ub "invalid-free" loc "free of a pointer that is not the start of an allocation"
  | "memcpy" | "memmove" =>
    let d ← argPtr 0
    let s ← argPtr 1
    let n ← argSize 2
    if name == "memcpy" && overlap d s n then
      ub "memcpy-overlap" loc "memcpy between overlapping objects"
    if n == 0 then
      if d == .null || s == .null then ub "null-dereference" loc s!"{name} with a null pointer"
    copyBytes d s n loc
    return .ptr d
  | "memset" =>
    let d ← argPtr 0
    let c := toBits 8 (← argInt 1)
    let n ← argSize 2
    if n > 0 then
      let (id, o) ← checkAccess d n 1 true loc
      let a ← getAlloc id
      if a.readOnly then ub "modify-const" loc s!"memset of the read-only object '{a.name}'"
      let declared := a.declared
      writeBytes id o (Array.replicate n (.lit (UInt8.ofNat c)))
      if !declared then setTags id o n Tag.none
    return .ptr d
  | "memcmp" =>
    let n ← argSize 2
    let a ← readNumBytes (← argPtr 0) n loc "memcmp"
    let b ← readNumBytes (← argPtr 1) n loc "memcmp"
    let mut r : Int := 0
    for k in [0:n] do
      if a[k]! != b[k]! then
        r := (a[k]!.toNat : Int) - b[k]!.toNat
        break
    return .int r
  | "strlen" => return .int (← strLen (← argPtr 0) loc "strlen")
  | "strcmp" =>
    let a ← cString (← argPtr 0) loc "strcmp"
    let b ← cString (← argPtr 1) loc "strcmp"
    let mut r : Int := 0
    for k in [0:max a.size b.size + 1] do
      let x := (a[k]?.getD 0).toNat
      let y := (b[k]?.getD 0).toNat
      if x != y then r := (x : Int) - y; break
      if x == 0 then break
    return .int r
  | "strcpy" =>
    let d ← argPtr 0
    let s ← argPtr 1
    let n := (← strLen s loc "strcpy") + 1
    if overlap d s n then ub "memcpy-overlap" loc "strcpy between overlapping objects"
    copyBytes d s n loc
    return .ptr d
  | "abort" => throw (.abort "abort() called")
  | "exit" => throw (.exit (toBits 8 (← argInt 0)))
  | _ => unsupported "external-call" loc s!"call to '{name}', which is neither defined in this translation unit nor modelled"

end LeanCFrontend.Interp
