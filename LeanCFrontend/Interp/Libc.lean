/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Basic
import LeanCFrontend.Interp.Printf

/-!
# The libc model

The functions PLAN.md lists: `printf`, `puts`, `putchar`, `malloc`,
`calloc`, `free`, `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`,
`strcmp`, `strcpy`, `abort` and `exit`; the other functions of the libc
string and memory builtins (`Ast.libcBuiltinNames`: `memchr`, `mempcpy`,
`strncpy`, `strcat`, `strchr`, ...; C11 7.24 and POSIX); and the ones the
test corpus needs besides: `fprintf`, `vprintf`, `vfprintf`, `fputs`, `fputc`, `putc`,
`fwrite` and `fflush` on the standard streams, the `<ctype.h>` functions
and glibc's tables behind its macros, `wcslen`, and (in `Eval`, since they
call back into the program) `qsort` and `bsearch`. They are written from
the descriptions in C11 7.4, 7.21–7.24, 7.22.3, 7.22.5 and 7.29.4.6.1,
with glibc's documented or observable choices where C leaves one (`%p`
prints `0x…` hexadecimal, and `(nil)` for a null pointer). Any other
external function is `unsupported`. See `docs/INTERP.md`.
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
    match ← byteValue b loc with
    | some v => out := out.push (UInt8.ofNat v)
    | none => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte"
  return out

/-- The end of the bytes a string function may read from `p`: its
object's end, or its subarray's (`Ptr.addr`'s bounds) when it has one. -/
def scanEnd (p : Ptr) (a : Alloc) : Nat :=
  match p with
  | .addr _ _ (some (_, hi)) => min a.size hi.toNat
  | _ => a.size

/-- The length of the string at `p`, checking that it is terminated inside
its object (or its subarray). The bytes are checked as ordinary loads are,
and a byte is a terminator when its value is zero (a pointer fragment can
be one). -/
def strLen (p : Ptr) (loc : SrcPos) (what : String) : M Nat := do
  let (id, o) ← checkAccess p 1 1 false loc
  let a ← getAlloc id
  let e := scanEnd p a
  let mut i := o
  repeat
    if i ≥ e then ub "out-of-bounds" loc s!"{what} reads past the end of '{a.name}' (or of its subarray) without finding a null character"
    match ← byteValue a.bytes[i]! loc with
    | some 0 => break
    | none => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte of '{a.name}'"
    | _ => i := i + 1
  return i - o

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
  | .addr x o .., .addr y p .. => x == y && o < p + n && p < o + n
  | _, _ => false

/-- Whether `[a, a + m)` and `[b, b + n)` overlap. -/
def overlap2 (a : Ptr) (m : Nat) (b : Ptr) (n : Nat) : Bool :=
  match a, b with
  | .addr x o .., .addr y p .. => x == y && m > 0 && n > 0 && o < p + n && p < o + m
  | _, _ => false

/-- `p + k`, for a pointer into an object that the caller has checked. -/
def ptrPlus (p : Ptr) (k : Nat) : Ptr :=
  match p with
  | .addr id o b => .addr id (o + k) b
  | .int n => .int (n + k)
  | .null => .null

/-- Check that `p` is a valid pointer argument of a library function
that accesses no bytes through it (a length of zero): C11 7.24.1p2 still
requires a pointer to an object, or one past its end, alive. -/
def validPtr (p : Ptr) (loc : SrcPos) (what : String) : M Unit := do
  match p with
  | .null => ub "null-dereference" loc s!"{what} with a null pointer"
  | .int n => ub "invalid-pointer" loc s!"{what} with the address 0x{String.ofList (Nat.toDigits 16 n)}, which has no provenance"
  | .addr id o _ =>
    let a ← getAlloc id
    if let .function _ := a.kind then ub "invalid-pointer" loc s!"{what} with a pointer to a function"
    if let .label _ l := a.kind then ub "invalid-pointer" loc s!"{what} with the address of the label '{l}'"
    if !a.live then
      if a.kind == .heap then ub "use-after-free" loc s!"{what} with a pointer to freed memory"
      else ub "dead-object" loc s!"{what} with a pointer to '{a.name}' after the end of its lifetime"
    if o < 0 || o > a.size then
      ub "out-of-bounds" loc s!"{what} with a pointer to offset {o} of '{a.name}' ({a.size} bytes)"

/-- The length of the string at `p`, or `max` when its first `max`
characters are not null: only those are read (C11 7.24, and POSIX
`strnlen`), inside the object or its subarray. -/
def strNLen (p : Ptr) (max : Nat) (loc : SrcPos) (what : String) : M Nat := do
  if max == 0 then
    validPtr p loc what
    return 0
  let (id, o) ← checkAccess p 1 1 false loc
  let a ← getAlloc id
  let e := scanEnd p a
  let mut i := o
  repeat
    if i - o ≥ max then break
    if i ≥ e then ub "out-of-bounds" loc s!"{what} reads past the end of '{a.name}' (or of its subarray) without finding a null character"
    match ← byteValue a.bytes[i]! loc with
    | some 0 => break
    | none => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte of '{a.name}'"
    | _ => i := i + 1
  return i - o

/-- The ASCII lower case of a byte, as `tolower` in the "C" locale. -/
def lowerByte (b : Nat) : Nat := if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- `strcmp`, `strncmp` (at most `n` characters) and their case-folding
versions: the characters are read in order, from both strings, up to the
first difference or terminator, as `unsigned char`, and no further (C11
7.24.4.2, 7.24.4.4). -/
def strCompareAt (pa pb : Ptr) (n : Option Nat) (fold : Bool) (loc : SrcPos) (what : String) : M Int := do
  if n == some 0 then
    validPtr pa loc what
    validPtr pb loc what
    return 0
  let f := fun (x : Nat) => if fold then lowerByte x else x
  let mut k := 0
  repeat
    if let some m := n then if k ≥ m then return 0
    let x := (← readNumBytes (ptrPlus pa k) 1 loc what)[0]!.toNat
    let y := (← readNumBytes (ptrPlus pb k) 1 loc what)[0]!.toNat
    if f x != f y then return (f x : Int) - f y
    if x == 0 then return 0
    k := k + 1
  return 0

/-- Store `n` bytes of value `c` at `d` (`memset`). -/
def fillBytes (d : Ptr) (c : Nat) (n : Nat) (loc : SrcPos) (what : String) : M Unit := do
  if n > 0 then
    let (id, o) ← checkAccess d n 1 true loc
    let a ← getAlloc id
    if a.readOnly then ub "modify-const" loc s!"{what} of the read-only object '{a.name}'"
    let declared := a.declared
    writeBytes id o (Array.replicate n (.lit (UInt8.ofNat c)))
    if !declared then setTags id o n Tag.none

/-- The first offset at which `needle` occurs in `hay`. -/
def findBytes (hay needle : ByteArray) : Option Nat := Id.run do
  if needle.size > hay.size then return none
  for i in [0:hay.size - needle.size + 1] do
    if (List.range needle.size).all fun k => hay[i + k]! == needle[k]! then return some i
  return none

/-- The handle stored in the bytes of a `va_list` object. -/
def vaHandleOf (bs : Array MByte) (loc : SrcPos) : M Nat := do
  let bs := bs.extract 0 8
  if bs.size < 8 then ub "va-arg" loc "use of a va_list that was not initialised by va_start or va_copy"
  let mut v := 0
  for h : i in [0:bs.size] do
    match bs[i] with
    | .lit b => v := v + b.toNat * 2 ^ (8 * i)
    | _ => ub "va-arg" loc "use of a va_list that was not initialised by va_start or va_copy"
  let st := (← get).vaLists
  if v == 0 || v > st.size then ub "va-arg" loc "use of a va_list that was not initialised by va_start or va_copy"
  if !st[v - 1]!.live then ub "va-arg" loc "use of a va_list after va_end or after its function returned"
  return v - 1

/-- The value of the variadic-argument handle stored in a `va_list` object. -/
def vaHandle (ap : Ptr) (write : Bool) (loc : SrcPos) : M Nat := do
  let (id, o) ← checkAccess ap 8 8 write loc
  vaHandleOf (← readBytes id o 8) loc

def vaSetHandle (ap : Ptr) (h : Nat) (loc : SrcPos) : M Unit := do
  let (id, o) ← checkAccess ap 8 8 true loc
  writeBytes id o (leBytes (h + 1) 8)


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

/-- `%a` and `%A` of the binary64 value `bits`, without the sign and
the `0x` prefix (C11 7.21.6.1p8, with glibc's choices where C leaves
one): a normal number has the leading digit 1 and an exponent from -1022
to 1023; a subnormal number has the leading digit 0 and the exponent
-1022; zero is `0p+0`. Without a precision, the 13 hexadecimal digits of
the fraction are printed without trailing zeros; with one, the
significand is rounded to that many digits, to nearest with ties to even,
and the leading digit may become 2. -/
def hexFloatBody (bits : Nat) (prec : Option Nat) (alt upper : Bool)
    (fb : Nat := 52) (eb : Nat := 11) : String :=
  let bias : Nat := 2 ^ (eb - 1) - 1
  let nd : Nat := fb / 4
  let e : Nat := bits / 2 ^ fb % 2 ^ eb
  let f : Nat := bits % 2 ^ fb
  if e == 2 ^ eb - 1 then
    let s := if f == 0 then "inf" else "nan"
    if upper then s.toUpper else s
  else
    let (lead, exp) : Nat × Int :=
      if e == 0 then (0, if f == 0 then 0 else 1 - (bias : Int)) else (1, (e : Int) - bias)
    let sig := lead * 2 ^ fb + f
    let hex (n width : Nat) : String :=
      let d := digitsIn 16 upper n
      "".pushn '0' (width - d.length) ++ d
    let (leadDigit, digits) : Nat × String := match prec with
      | none =>
        let ds := (hex f nd).toList.reverse.dropWhile (· == '0') |>.reverse
        (lead, String.ofList ds)
      | some p =>
        if p ≥ nd then (lead, hex f nd ++ "".pushn '0' (p - nd))
        else
          let drop := 2 ^ (4 * (nd - p))
          let q := sig / drop
          let r := sig % drop
          let q := if 2 * r > drop || (2 * r == drop && q % 2 == 1) then q + 1 else q
          (q / 16 ^ p, if p == 0 then "" else hex (q % 16 ^ p) p)
    let point := if digits.isEmpty && !alt then "" else "."
    let expStr := (if exp < 0 then "-" else "+") ++ toString exp.natAbs
    toString leadDigit ++ point ++ digits ++ (if upper then "P" else "p") ++ expStr

/-- The value glibc's `%Le`, `%Lf` and `%Lg` print of an x87 extended
pattern: a pseudo-denormal (biased exponent 0, integer bit set) is read
without its integer bit, as a denormal (which `%La` does not do), unless
its other 63 bits are zero: that one is read by its value, the least
normal number `2^-16382`. -/
def x87DecimalOperand : FloatBits → FloatBits
  | .x87Extended b =>
    if b.extractLsb' 64 15 == 0 && b.getLsbD 63 && b.extractLsb' 0 63 != 0 then
      .x87Extended (b &&& ~~~((1 : BitVec 80) <<< 63))
    else .x87Extended b
  | x => x

/-- `%La` and `%LA` of the x87 extended value `bits` (x86-64), without the
sign and the `0x` prefix, as glibc prints it (black-box tests,
`tests/interp/progs/x87_printf.c`): the leading hexadecimal digit holds
the top four bits of the 64-bit significand, the explicit integer bit
among them, and the 15 digits after the point the other 60, so that a
normal number has a leading digit from 8 to f and the exponent is that of
the leading digit's lowest bit; a subnormal number or a pseudo-denormal is
printed with the exponent of biased exponent 1 (`p-16385`), its leading
digit read from its bits; zero is `0p+0`. With a precision, the
significand is rounded to that many digits, to nearest with ties to even,
and a carry out of the leading digit gives the leading digit 1 with the
exponent raised by 4. NaNs (and the unsupported encodings, which glibc
prints as NaNs) and infinities are `nan` and `inf`. -/
def hexFloatBodyX87 (x : FloatBits) (prec : Option Nat) (alt upper : Bool) : String :=
  let up (s : String) : String := if upper then s.toUpper else s
  if x.isNaN then up "nan" else if x.isInf then up "inf" else
  let bits := x.toNat
  let e : Nat := bits / 2 ^ 64 % 2 ^ 15
  let m : Nat := bits % 2 ^ 64
  let exp : Int := if m == 0 then 0 else (if e == 0 then 1 else (e : Int)) - 16386
  let hex (n width : Nat) : String :=
    let d := digitsIn 16 upper n
    "".pushn '0' (width - d.length) ++ d
  let (leadDigit, digits, exp) : Nat × String × Int := match prec with
    | none =>
      let ds := (hex (m % 2 ^ 60) 15).toList.reverse.dropWhile (· == '0') |>.reverse
      (m / 2 ^ 60, String.ofList ds, exp)
    | some p =>
      if p ≥ 15 then (m / 2 ^ 60, hex (m % 2 ^ 60) 15 ++ "".pushn '0' (p - 15), exp)
      else
        let drop := 2 ^ (4 * (15 - p))
        let q := m / drop
        let r := m % drop
        let q := if 2 * r > drop || (2 * r == drop && q % 2 == 1) then q + 1 else q
        if q ≥ 16 ^ (p + 1) then (1, "".pushn '0' p, exp + 4)
        else (q / 16 ^ p, if p == 0 then "" else hex (q % 16 ^ p) p, exp)
  let point := if digits.isEmpty && !alt then "" else "."
  let expStr := (if exp < 0 then "-" else "+") ++ toString exp.natAbs
  digitsIn 16 upper leadDigit ++ point ++ digits ++ (if upper then "P" else "p") ++ expStr

/-- Whether `printf` prints the floating value `x` with a minus sign: its
sign bit, which glibc prints, also of a NaN; but of a NaN whose sign C
leaves open (`signFree`, `Value.float`: from an operation with a free
result, or an unspecified byte), both signs are explored (decision 73b),
and of every NaN once a free sign may have been lost
(`IState.signLost`). A number's sign is printed as computed. -/
def printfNeg (x : FloatBits) (signFree : Bool) : M Bool := do
  if x.isNaN && (signFree || (← get).signLost) then return (← choose 2) == 1
  return x.signbit

/-- The bytes `printf` writes for format `fmt` and the variadic arguments
`args` (C11 7.21.6.1), and the number of arguments it consumed. -/
def printfBytes (fmt : ByteArray) (args : Array (QualType × Value)) (loc : SrcPos) :
    M (ByteArray × Nat) := do
  let s0 ← get
  let p := s0.ctx.prog
  let t := s0.ctx.target
  let quadLD := t.floatFormat .longDouble == .binary128
  let x87LD := t.floatFormat .longDouble == .x87Extended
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
    if (conv == 'c' || conv == 's') && len != "" then
      if len == "l" then
        unsupported "printf-conversion" loc s!"printf: the wide conversion '%l{conv}' is not supported"
      ub "printf-format" loc s!"printf: the length modifier '{len}' with the conversion '%{conv}'"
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
        | some 0 => pure .empty
        | some pr =>
          -- At most `pr` bytes; no null character is needed before them,
          -- but the array must have them (C11 7.21.6.1p8).
          let (id, o) ← checkAccess q 1 1 false loc
          let a ← getAlloc id
          let mut k := 0
          repeat
            if k ≥ pr then break
            if o + k ≥ a.size then
              ub "out-of-bounds" loc s!"printf %.{pr}s reads past the end of '{a.name}' without finding a null character"
            match ← byteValue a.bytes[o + k]! loc with
            | some 0 => break
            | none => ub "indeterminate-read" loc s!"printf %s reads an indeterminate byte of '{a.name}'"
            | _ => k := k + 1
          readNumBytes q k loc "printf %s"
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
      -- `L`: a `long double`, when it is binary128 (glibc's printf on
      -- AArch64) or x87 extended (x86-64); its binary64 format
      -- (`-mlong-double-64`, which glibc's printf does not support) is not
      -- modelled.
      if len == "L" && !quadLD && !x87LD then unsupported "printf-conversion" loc "printf: long double conversions are not supported"
      let (v, ai') ← if len == "L" then next "a long double" (fun ty => ty.ty == .float .longDouble) ai
        else next "a double" (fun ty => ty.ty == .float .double) ai
      ai := ai'
      let (x, sf) ← asFloatF v loc
      let x := if len == "L" && x87LD then x87DecimalOperand x else x
      let body := formatPrintf x conv sp.prec sp.alt
      let neg ← printfNeg x sf
      let sign := if neg then "-" else if sp.plus then "+" else if sp.space then " " else ""
      let finite := x.isFinite
      out := out ++ (pad sp sign "" body finite).toUTF8
    | 'a' | 'A' =>
      if len == "L" && !quadLD && !x87LD then unsupported "printf-conversion" loc "printf: long double conversions are not supported"
      let (v, ai') ← if len == "L" then next "a long double" (fun ty => ty.ty == .float .longDouble) ai
        else next "a double" (fun ty => ty.ty == .float .double) ai
      ai := ai'
      let (x, sf) ← asFloatF v loc
      let neg ← printfNeg x sf
      let sign := if neg then "-" else if sp.plus then "+" else if sp.space then " " else ""
      let finite := x.isFinite
      let pfx := if !finite then "" else if conv == 'A' then "0X" else "0x"
      let body := if len == "L" && x87LD then hexFloatBodyX87 x sp.prec sp.alt (conv == 'A')
        else if len == "L" then hexFloatBody x.toNat sp.prec sp.alt (conv == 'A') 112 15
        else hexFloatBody x.toNat sp.prec sp.alt (conv == 'A')
      out := out ++ (pad sp sign pfx body finite).toUTF8
    | c => unsupported "printf-conversion" loc s!"printf: the conversion '%{c}' is not supported"
  return (out, ai)

/-! ## ctype and the standard streams -/

/-- A libc object, created the first time it is needed. -/
def libcObj (key : String) (make : M AllocId) : M AllocId := do
  if let some id := (← get).libcObjs[key]? then return id
  let id ← make
  modify fun s => { s with libcObjs := s.libcObjs.insert key id }
  return id

/-- The classes of the character `c` (0 to 255) in the "C" locale (C11
7.4.1, 7.4p2), as the bits of glibc's `<ctype.h>` table on a
little-endian target: class `i` (upper, lower, alpha, digit, xdigit,
space, print, graph, blank, cntrl, punct, alnum) is bit `i + 8` for
`i < 8` and bit `i - 8` otherwise. -/
def ctypeClass (c : Nat) : Nat :=
  let upper := 65 ≤ c && c ≤ 90
  let lower := 97 ≤ c && c ≤ 122
  let digit := 48 ≤ c && c ≤ 57
  let alpha := upper || lower
  let graph := 33 ≤ c && c ≤ 126
  let classes := [upper, lower, alpha, digit,
    digit || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70),
    c == 32 || (9 ≤ c && c ≤ 13), 32 ≤ c && c ≤ 126, graph,
    c == 32 || c == 9, c < 32 || c == 127, graph && !(alpha || digit), alpha || digit]
  (List.range 12).zip classes |>.foldl (fun acc (i, b) =>
    if b then acc + (if i < 8 then 2 ^ (i + 8) else 2 ^ (i - 8)) else acc) 0

def ctypeUpper (c : Int) : Int := if 97 ≤ c && c ≤ 122 then c - 32 else c
def ctypeLower (c : Int) : Int := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- What glibc's `__ctype_b_loc`, `__ctype_toupper_loc` and
`__ctype_tolower_loc` return: the address of a pointer to entry 0 of a
read-only table indexed from -128 to 255. Entries -128 to -2 are those of
128 to 254 (no class; the case mappings give `c + 256`); entry -1 is EOF's
(no class; the mappings give -1). -/
def ctypeLoc (which : String) : M Value := do
  let t ← tgt
  let (ek, entry) : IntKind × (Int → Int) := match which with
    | "b" => (.ushort, fun c => if c < 0 then 0 else ctypeClass c.toNat)
    | "toupper" => (.int, fun c => if c < -1 then c + 256 else ctypeUpper c)
    | _ => (.int, fun c => if c < -1 then c + 256 else ctypeLower c)
  let es := (t.intLayout ek).size
  let holder ← libcObj s!"ctype:{which}" do
    let mut bs : Array MByte := #[]
    for i in [0:384] do bs := bs ++ leBytes (toBits (8 * es) (entry ((i : Int) - 128))) es
    let elem : QualType := .mk (.int ek) { const := true } none
    let table ← newAlloc s!"the ctype table ({which})" .static bs.size es bs
      (some (.array elem (.fixed 384))) (readOnly := true)
    let ptrTy : CType := .pointer elem
    let pbs := (List.range 8).toArray.map (MByte.frag (.addr table (128 * es)))
    newAlloc s!"the ctype table pointer ({which})" .static 8 8 pbs (some ptrTy)
  return .ptr (.addr holder 0)

/-- The `FILE` object of a standard stream. It is opaque: reading or
writing it is `unsupported external-object`. -/
def streamPtr (name : String) : M Ptr := do
  let id ← libcObj s!"stream:{name}" (newAlloc s!"the {name} stream" .external 1 1 #[.lit 0] none)
  return .addr id 0

/-- Which standard stream `p` points to, if any. -/
def whichStream (p : Ptr) : M (Option String) := do
  let objs := (← get).libcObjs
  for n in ["stdin", "stdout", "stderr"] do
    if let some id := objs[s!"stream:{n}"]? then
      if p == .addr id 0 then return some n
  return none

/-- Write `bs` to the output stream `f`: stdout is observed, stderr is not. -/
def emitTo (f : Ptr) (bs : ByteArray) (fn : String) (loc : SrcPos) : M Unit := do
  match ← whichStream f with
  | some "stdout" => emit bs
  | some "stderr" => pure ()
  | some _ => unsupported "stream" loc s!"{fn} to stdin"
  | none =>
    if f == .null then ub "null-dereference" loc s!"{fn} with a null stream"
    unsupported "stream" loc s!"{fn} to a stream other than stdout and stderr"

/-- The stream the program's `stdout` points to now, to which `printf`,
`vprintf`, `puts` and `putchar` write (C11 7.21.6.3p2, 7.21.7.9p2: they
write to `stdout`; glibc's `stdout` is an object, so a program that declares
it can assign another stream to it). Without that declaration, or with a
`stdout` the program defines, which is not glibc's, it is the stdout
stream. -/
def curStdout (loc : SrcPos) : M Ptr := do
  let s ← get
  if let some id := s.libcObjs["var:stdout"]? then
    if s.symbols["stdout"]? == some id then
      return ← decodePtr ((← getAlloc id).bytes.extract 0 8) loc
  streamPtr "stdout"

/-- The length of the wide string at `p` (`wchar_t` is a 4-byte `int`). -/
def wcsLen (p : Ptr) (loc : SrcPos) (what : String) : M Nat := do
  let (id, o) ← checkAccess p 4 4 false loc
  let a ← getAlloc id
  let mut i := o
  repeat
    if i + 4 > a.size then ub "out-of-bounds" loc s!"{what} reads past the end of '{a.name}' without finding a null wide character"
    let mut zero := true
    for k in [0:4] do
      match ← byteValue a.bytes[i + k]! loc with
      | some 0 => pure ()
      | none => ub "indeterminate-read" loc s!"{what} reads an indeterminate byte of '{a.name}'"
      | _ => zero := false
    if zero then break
    i := i + 4
  return (i - o) / 4

/-! ## The floating-point environment (C11 7.6)

`fesetround`, `fegetround`, `feclearexcept`, `feraiseexcept` and
`fetestexcept`, on the run's `FenvState`, with glibc's values of the
`FE_*` macros on each target. As in glibc, the bits of an argument outside
`FE_ALL_EXCEPT` are ignored, and `fesetround` of a value that is no
rounding mode returns 1 and changes nothing. `fetestexcept` of a flag that
is unknown (`FenvState.unknown`) and not raised is unsupported: its value
depends on what the translator did with the operations outside the scope
of `#pragma STDC FENV_ACCESS ON`, or on what C leaves unspecified.
`feraiseexcept` raises the exceptions given, and on AArch64 inexact with
overflow or underflow, as glibc does there. -/

/-- The `FE_*` value of each exception of `Float.Fenv.Exc` (glibc's). -/
def feExcBits (a64 : Bool) : List (Float.Fenv.Exc × Nat) :=
  if a64 then [(1, 0x01), (2, 0x02), (4, 0x04), (8, 0x08), (16, 0x10)]
  else [(1, 0x01), (2, 0x04), (4, 0x08), (8, 0x10), (16, 0x20)]

def toFE (a64 : Bool) (e : Float.Fenv.Exc) : Nat :=
  (feExcBits a64).foldl (fun acc (i, m) => if e &&& i != 0 then acc ||| m else acc) 0

def ofFE (a64 : Bool) (m : Nat) : Float.Fenv.Exc :=
  (feExcBits a64).foldl (fun acc (i, fm) => if m &&& fm != 0 then acc ||| i else acc) 0

/-- The `FE_*` value of each rounding mode (glibc's). -/
def feRoundings (a64 : Bool) : List (IEEEFloat.RoundingMode × Int) :=
  if a64 then [(.nearestEven, 0), (.up, 0x400000), (.down, 0x800000), (.towardZero, 0xc00000)]
  else [(.nearestEven, 0), (.down, 0x400), (.up, 0x800), (.towardZero, 0xc00)]

/-- The names of the exceptions of a set, for a message. -/
def excNames (e : Float.Fenv.Exc) : String :=
  let names := [(1, "FE_INVALID"), (2, "FE_DIVBYZERO"), (4, "FE_OVERFLOW"), (8, "FE_UNDERFLOW"),
    (16, "FE_INEXACT")].filterMap fun (i, n) => if e &&& i != 0 then some n else none
  ", ".intercalate names

def fenvCall (name : String) (args : Array (QualType × Value)) (loc : SrcPos) : M Value := do
  let a64 := (← get).ctx.target.isAArch64
  let argInt : M Int := do
    match args[0]? with
    | some (_, v) => forceInt v none loc
    | none => ub "incompatible-call" loc s!"{name} called with too few arguments"
  let argExc : M Float.Fenv.Exc := do return ofFE a64 (toBits 32 (← argInt))
  let setFenv (f : FenvState → FenvState) : M Unit := modify fun s => { s with fenv := f s.fenv }
  match name with
  | "fegetround" =>
    let m := (← get).fenv.mode
    return .int (((feRoundings a64).find? (·.1 == m)).map (·.2) |>.getD 0)
  | "fesetround" =>
    let r ← argInt
    match (feRoundings a64).find? (·.2 == r) with
    | some (m, _) => setFenv ({ · with mode := m }); return .int 0
    | none => return .int 1
  | "feclearexcept" =>
    let e ← argExc
    setFenv fun f => { f with raised := f.raised &&& (Float.Fenv.all ^^^ e), unknown := f.unknown &&& (Float.Fenv.all ^^^ e) }
    return .int 0
  | "feraiseexcept" =>
    let e ← argExc
    -- glibc on AArch64 raises overflow and underflow with inexact, as the
    -- operations it performs to raise them do (a black-box observation).
    let e := if a64 && e &&& (Float.Fenv.overflow ||| Float.Fenv.underflow) != 0 then e ||| Float.Fenv.inexact else e
    setFenv fun f => { f with raised := f.raised ||| e }
    return .int 0
  | _ =>
    let e ← argExc
    let f := (← get).fenv
    let open_ := f.unknown &&& e &&& (Float.Fenv.all ^^^ f.raised)
    if open_ != 0 then
      unsupported "fenv-flags" loc s!"fetestexcept: whether {excNames open_} is raised depends on \
        floating-point operations outside the scope of #pragma STDC FENV_ACCESS ON, or that C leaves \
        unspecified"
    return .int (toFE a64 (f.raised &&& e))

/-- Floating output (`printf`'s conversions) rounds in the dynamic mode, as
glibc's does; only the default one is modelled. -/
def floatOutputMode (vs : Array (QualType × Value)) (loc : SrcPos) : M Unit := do
  if (← get).fenv.mode != .nearestEven && vs.any (fun (_, v) => v matches .float .. | .complex ..) then
    unsupported "fenv-printf" loc "formatted output of a floating value in a rounding mode other than \
      to nearest"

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
  -- The status of `exit`, `_Exit` and `quick_exit` (`void (int)`), modulo
  -- 256 as the host sees it. Without a prototype the call must pass one
  -- argument whose promoted type is `int`, or `unsigned int` with a value
  -- that fits `int` (C11 6.5.2.2p6).
  let exitStatus : M Nat := do
    if args.size != 1 then ub "incompatible-call" loc s!"{name} called with {args.size} arguments"
    -- (The type first: the value of an argument of another type, such as
    -- a `double`, is not an integer.)
    let k := intKindOf? (← prog) (args[0]!.1.ty)
    if !(k matches some .int | some .uint) then
      ub "incompatible-call" loc s!"{name} called with an argument whose type is not int"
    let v ← argInt 0
    if k == some .uint && v ≥ 2 ^ 31 then
      ub "incompatible-call" loc s!"{name} called with an unsigned int argument that int cannot represent"
    return toBits 8 v
  match name with
  | "fesetround" | "fegetround" | "feclearexcept" | "feraiseexcept" | "fetestexcept" =>
    fenvCall name args loc
  | "printf" =>
    floatOutputMode args loc
    let fmt ← cString (← argPtr 0) loc "printf"
    let (bs, _) ← printfBytes fmt (args.extract 1 args.size) loc
    emitTo (← curStdout loc) bs "printf" loc
    return .int bs.size
  | "fprintf" =>
    floatOutputMode args loc
    let f ← argPtr 0
    let fmt ← cString (← argPtr 1) loc "fprintf"
    let (bs, _) ← printfBytes fmt (args.extract 2 args.size) loc
    emitTo f bs "fprintf" loc
    return .int bs.size
  | "vprintf" | "vfprintf" =>
    let k := if name == "vprintf" then 0 else 1
    let fmt ← cString (← argPtr k) loc name
    -- A `va_list` argument is a pointer to the object where `va_list` is an
    -- array (x86-64), and the structure itself on AArch64.
    let h ← match ← arg (k + 1) with
      | .agg bs => vaHandleOf bs loc
      | _ => vaHandle (← argPtr (k + 1)) true loc
    let st := (← get).vaLists[h]!
    floatOutputMode (st.args.extract st.pos st.args.size) loc
    let (bs, used) ← printfBytes fmt (st.args.extract st.pos st.args.size) loc
    -- Like glibc, the va_list has consumed the arguments (C11 7.21.6.8p2
    -- makes its value indeterminate).
    modify fun s => { s with vaLists := s.vaLists.modify h fun st => { st with pos := st.pos + used } }
    emitTo (← if name == "vprintf" then curStdout loc else argPtr 0) bs name loc
    return .int bs.size
  | "fputs" =>
    let bs ← cString (← argPtr 0) loc "fputs"
    emitTo (← argPtr 1) bs "fputs" loc
    return .int 1
  | "fputc" | "putc" =>
    let c := toBits 8 (← argInt 0)
    emitTo (← argPtr 1) (ByteArray.empty.push (UInt8.ofNat c)) name loc
    return .int c
  | "fwrite" =>
    let size ← argSize 1
    let n ← argSize 2
    let bs ← readNumBytes (← argPtr 0) (size * n) loc "fwrite"
    emitTo (← argPtr 3) bs "fwrite" loc
    return .int (if size == 0 then 0 else n)
  | "fflush" =>
    let f ← argPtr 0
    let which ← whichStream f
    if f != .null && which.isNone then
      unsupported "stream" loc "fflush of a stream other than stdin, stdout and stderr"
    if f == .null || which == some "stdout" then
      modify fun s => { s with flushedOut := s.out.size }
    return .int 0
  | "__ctype_b_loc" => ctypeLoc "b"
  | "__ctype_toupper_loc" => ctypeLoc "toupper"
  | "__ctype_tolower_loc" => ctypeLoc "tolower"
  | "isalnum" | "isalpha" | "isblank" | "iscntrl" | "isdigit" | "isgraph" | "islower"
  | "isprint" | "ispunct" | "isspace" | "isupper" | "isxdigit" | "toupper" | "tolower" =>
    let c ← argInt 0
    -- C11 7.4p1: the argument is EOF or representable as unsigned char.
    if c < -1 || c > 255 then
      ub "ctype-domain" loc s!"{name} of {c}, which is neither EOF nor an unsigned char value"
    if name == "toupper" then return .int (ctypeUpper c)
    if name == "tolower" then return .int (ctypeLower c)
    let bit := match name with
      | "isupper" => 2 ^ 8 | "islower" => 2 ^ 9 | "isalpha" => 2 ^ 10 | "isdigit" => 2 ^ 11
      | "isxdigit" => 2 ^ 12 | "isspace" => 2 ^ 13 | "isprint" => 2 ^ 14 | "isgraph" => 2 ^ 15
      | "isblank" => 2 ^ 0 | "iscntrl" => 2 ^ 1 | "ispunct" => 2 ^ 2 | _ => 2 ^ 3
    -- glibc returns the class's bit of the table entry.
    return .int (if c < 0 then 0 else (ctypeClass c.toNat &&& bit : Nat))
  | "wcslen" => return .int (← wcsLen (← argPtr 0) loc "wcslen")
  | "puts" =>
    let bs ← cString (← argPtr 0) loc "puts"
    emitTo (← curStdout loc) (bs.push 10) "puts" loc
    return .int (bs.size + 1)
  | "putchar" =>
    let c := toBits 8 (← argInt 0)
    emitTo (← curStdout loc) (ByteArray.empty.push (UInt8.ofNat c)) "putchar" loc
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
    | .addr id 0 .. =>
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
    fillBytes d (toBits 8 (← argInt 1)) (← argSize 2) loc "memset"
    return .ptr d
  | "bzero" =>
    fillBytes (← argPtr 0) 0 (← argSize 1) loc "bzero"
    return .void
  | "mempcpy" =>
    let d ← argPtr 0
    let s ← argPtr 1
    let n ← argSize 2
    if overlap d s n then ub "memcpy-overlap" loc "mempcpy between overlapping objects"
    if n == 0 then
      if d == .null || s == .null then ub "null-dereference" loc "mempcpy with a null pointer"
    copyBytes d s n loc
    return .ptr (ptrPlus d n)
  | "bcopy" =>
    let s ← argPtr 0
    let d ← argPtr 1
    let n ← argSize 2
    if n == 0 then
      if d == .null || s == .null then ub "null-dereference" loc "bcopy with a null pointer"
    copyBytes d s n loc
    return .void
  | "memchr" =>
    -- C11 7.24.5.1: as if read in order, stopping at the first match.
    let p ← argPtr 0
    let c := toBits 8 (← argInt 1)
    let n ← argSize 2
    for k in [0:n] do
      let bs ← readNumBytes (ptrPlus p k) 1 loc "memchr"
      if bs[0]!.toNat == c then return .ptr (ptrPlus p k)
    if n == 0 then validPtr p loc "memchr"
    return .ptr .null
  | "memcmp" | "bcmp" =>
    let n ← argSize 2
    if n == 0 && name == "memcmp" then
      validPtr (← argPtr 0) loc name
      validPtr (← argPtr 1) loc name
    let a ← readNumBytes (← argPtr 0) n loc name
    let b ← readNumBytes (← argPtr 1) n loc name
    let mut r : Int := 0
    for k in [0:n] do
      if a[k]! != b[k]! then
        r := (a[k]!.toNat : Int) - b[k]!.toNat
        break
    return .int r
  | "strlen" => return .int (← strLen (← argPtr 0) loc "strlen")
  | "strcmp" | "strcasecmp" =>
    return .int (← strCompareAt (← argPtr 0) (← argPtr 1) none (name == "strcasecmp") loc name)
  | "strncmp" | "strncasecmp" =>
    let n ← argSize 2
    return .int (← strCompareAt (← argPtr 0) (← argPtr 1) (some n) (name == "strncasecmp") loc name)
  | "strnlen" => return .int (← strNLen (← argPtr 0) (← argSize 1) loc "strnlen")
  | "strcpy" | "stpcpy" =>
    let d ← argPtr 0
    let s ← argPtr 1
    let len ← strLen s loc name
    if overlap d s (len + 1) then ub "memcpy-overlap" loc s!"{name} between overlapping objects"
    copyBytes d s (len + 1) loc
    return .ptr (if name == "stpcpy" then ptrPlus d len else d)
  | "strncpy" | "stpncpy" =>
    -- C11 7.24.2.4: at most `n` characters, then null characters up to `n`.
    let d ← argPtr 0
    let s ← argPtr 1
    let n ← argSize 2
    if n == 0 then validPtr d loc name
    let len ← strNLen s n loc name
    let copied := if len < n then len + 1 else n
    if overlap2 d n s copied then ub "memcpy-overlap" loc s!"{name} between overlapping objects"
    copyBytes d s copied loc
    fillBytes (ptrPlus d copied) 0 (n - copied) loc name
    return .ptr (if name == "stpncpy" then ptrPlus d len else d)
  | "strcat" | "strncat" =>
    -- C11 7.24.3.1, 7.24.3.2: the characters (at most `n` of them for
    -- `strncat`), then a null character, after the end of `d`'s string.
    let d ← argPtr 0
    let s ← argPtr 1
    let dlen ← strLen d loc name
    let n ← if name == "strcat" then pure none else some <$> argSize 2
    let slen ← match n with
      | none => strLen s loc name
      | some n => strNLen s n loc name
    -- The source's terminator is read when it comes before the count.
    let read := match n with
      | some n => if slen < n then slen + 1 else slen
      | none => slen + 1
    if overlap2 d (dlen + slen + 1) s read then ub "memcpy-overlap" loc s!"{name} between overlapping objects"
    let e := ptrPlus d dlen
    copyBytes e s slen loc
    fillBytes (ptrPlus e slen) 0 1 loc name
    return .ptr d
  | "strchr" | "index" | "strrchr" | "rindex" =>
    -- C11 7.24.5.2, 7.24.5.5: the terminating null character is part of
    -- the string.
    let p ← argPtr 0
    let c := toBits 8 (← argInt 1)
    let bs := (← cString p loc name).push 0
    let found := if name == "strchr" || name == "index" then
        (List.range bs.size).find? (bs[·]!.toNat == c)
      else (List.range bs.size).reverse.find? (bs[·]!.toNat == c)
    return .ptr (match found with | some k => ptrPlus p k | none => .null)
  | "strstr" =>
    let p ← argPtr 0
    let hay ← cString p loc name
    let needle ← cString (← argPtr 1) loc name
    return .ptr (match findBytes hay needle with | some k => ptrPlus p k | none => .null)
  | "strpbrk" | "strspn" | "strcspn" =>
    let p ← argPtr 0
    let str ← cString p loc name
    let set ← cString (← argPtr 1) loc name
    let inSet (b : UInt8) : Bool := set.toList.contains b
    -- The length of the initial segment of characters in the set (`strspn`)
    -- or not in it (`strcspn`, `strpbrk`).
    let span := ((List.range str.size).find? fun k => inSet str[k]! != (name == "strspn")).getD str.size
    if name == "strpbrk" then return .ptr (if span < str.size then ptrPlus p span else .null)
    return .int span
  | "strdup" | "strndup" =>
    let s ← argPtr 0
    let len ← if name == "strdup" then strLen s loc name else strNLen s (← argSize 1) loc name
    let id ← newAlloc name .heap (len + 1) 16 (Array.replicate (len + 1) (.lit 0)) none
    copyBytes (.addr id 0) s len loc
    return .ptr (.addr id 0)
  -- The generic `libatomic` functions, which the elaborator calls for an
  -- object that is not lock-free: one thread runs, so each is an
  -- indivisible copy of bytes.
  | "__atomic_load" | "__atomic_store" =>
    let n ← argSize 0
    let (d, s) := if name == "__atomic_load" then (2, 1) else (1, 2)
    copyBytes (← argPtr d) (← argPtr s) n loc
    return .void
  | "__atomic_exchange" =>
    let n ← argSize 0
    let (oid, oo) ← checkAccess (← argPtr 1) n 1 false loc
    let old ← readBytes oid oo n
    copyBytes (← argPtr 1) (← argPtr 2) n loc
    let (rid, ro) ← checkAccess (← argPtr 3) n 1 true loc
    writeBytes rid ro old
    return .void
  | "__atomic_compare_exchange" =>
    let n ← argSize 0
    let cur ← readNumBytes (← argPtr 1) n loc name
    let expected ← readNumBytes (← argPtr 2) n loc name
    if cur == expected then
      copyBytes (← argPtr 1) (← argPtr 3) n loc
      return .int 1
    copyBytes (← argPtr 2) (← argPtr 1) n loc
    return .int 0
  | "__atomic_is_lock_free" =>
    let n ← argSize 0
    let p ← argPtr 1
    let addr ← ptrAddress p
    return .int (if (← tgt).isLockFree n && (n == 0 || addr % n == 0) then 1 else 0)
  -- `<complex.h>`'s exact functions (C11 7.3.9): parts and conjugate.
  | "creal" | "crealf" | "cimag" | "cimagf" | "conj" | "conjf" =>
    match ← arg 0 with
    | .complex re im fr fi =>
      if name.startsWith "creal" then return .float re fr
      if name.startsWith "cimag" then return .float im fi
      noteFloat loc true [im] [im.neg]
      return .complex re im.neg fr fi
    | _ => internal loc s!"{name} of a value that is not complex"
  | "abort" => throw (.abort "abort() called")
  | "exit" => throw (.exit (← exitStatus))
  -- C11 7.22.4.5 and 7.22.4.7: termination without the `atexit` handlers
  -- (which are not modelled), and for `quick_exit` after the `at_quick_exit`
  -- handlers (not modelled either, so there are none). Unlike `exit`, neither
  -- need flush the streams (glibc does not), and the interpreter writes stdout
  -- at once: output written since the last flush would be observed though a
  -- real run may lose it in its buffer.
  | "_Exit" | "quick_exit" =>
    let status ← exitStatus
    let s ← get
    if s.out.size > s.flushedOut then
      unsupported "exit-unflushed" loc s!"{name} with output written to stdout since its last \
        flush: {name} does not flush stdout, so whether that output appears depends on its buffering"
    throw (.exit status)
  | _ => unsupported "external-call" loc s!"call to '{name}', which is neither defined in this translation unit nor modelled"

/-- glibc's checking functions (`__memcpy_chk`, ...), which `_FORTIFY_SOURCE`
and the `__builtin___*_chk` builtins call: the base function, after a check
of the destination's size (the extra `destlen` argument) that aborts the
program, as glibc's `__chk_fail` does, when the write would not fit. The
checks are those glibc performs observably: `n > destlen` for the counted
functions, and the string's length with its terminator for the others. The
`printf` forms drop the flag argument. Anything else goes to `callLibc`. -/
def callLibcChecked (name : String) (args : Array (QualType × Value)) (loc : SrcPos) : M Value := do
  let argPtr (i : Nat) : M Ptr := do
    match args[i]? with
    | some (_, v) => asPtr v loc
    | none => ub "incompatible-call" loc s!"{name} called with too few arguments"
  let argSize (i : Nat) : M Nat := do
    match args[i]? with
    | some (_, v) => return toBits 64 (← forceInt v none loc)
    | none => ub "incompatible-call" loc s!"{name} called with too few arguments"
  let fail {α} : M α := throw (.abort "*** buffer overflow detected ***: terminated")
  let base := ((name.drop 2).dropEnd 4).toString
  let base3 := args.extract 0 3
  match name with
  | "__memcpy_chk" | "__memmove_chk" | "__mempcpy_chk" | "__memset_chk"
  | "__strncpy_chk" | "__stpncpy_chk" =>
    if args.size != 4 then ub "incompatible-call" loc s!"{name} called with {args.size} arguments"
    if (← argSize 2) > (← argSize 3) then fail
    callLibc base base3 loc
  | "__strcpy_chk" | "__stpcpy_chk" =>
    if args.size != 3 then ub "incompatible-call" loc s!"{name} called with {args.size} arguments"
    if (← strLen (← argPtr 1) loc name) + 1 > (← argSize 2) then fail
    callLibc base (args.extract 0 2) loc
  | "__strcat_chk" | "__strncat_chk" =>
    -- Like glibc, the scans stop at the destination's size: a destination
    -- without a terminator within it, or a source longer than the room left
    -- (at most `n` characters for `strncat`), is a check failure, not a
    -- read past either.
    let k := if name == "__strcat_chk" then 2 else 3
    if args.size != k + 1 then ub "incompatible-call" loc s!"{name} called with {args.size} arguments"
    let destlen ← argSize k
    let dlen ← strNLen (← argPtr 0) destlen loc name
    if dlen == destlen then fail
    let room := destlen - dlen
    let bound ← if k == 2 then pure room else do pure (min room (← argSize 2))
    if (← strNLen (← argPtr 1) bound loc name) == room then fail
    callLibc (if k == 2 then "strcat" else "strncat") (args.extract 0 k) loc
  | "__printf_chk" | "__vprintf_chk" =>
    callLibc base (args.extract 1 args.size) loc
  | "__fprintf_chk" | "__vfprintf_chk" =>
    callLibc base (args.extract 0 1 ++ args.extract 2 args.size) loc
  | _ => callLibc name args loc

end LeanCFrontend.Interp
