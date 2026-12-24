/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Float.CView
import LeanCFrontend.Float.Fenv
import LeanCFrontend.Ast.Fenv
import LeanCFrontend.Interp.Touch
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The interpreter: values, memory and the evaluation monad

The memory model (documented in `docs/INTERP.md`):

- Memory is a set of *allocations*, numbered in creation order. Each is a
  sequence of abstract bytes (`MByte`): an indeterminate byte, a literal
  byte, or one byte of the representation of a pointer, which keeps the
  pointer's provenance. Every allocation also has a numeric base address,
  used only when a pointer is converted to an integer.
- A pointer (`Ptr`) is null, an allocation with a byte offset, or a bare
  integer address without provenance.
- Each byte carries an effective-type tag (C11 6.5p6). A declared object's
  tags come from its declared type and never change; an allocated object's
  tags are set by stores of non-character type.
-/

namespace LeanCFrontend.Interp

open Ast

abbrev AllocId := Nat

/-- A pointer value. -/
inductive Ptr where
  | null
  /-- An address inside (or one past the end of) allocation `alloc`, with
  that allocation as its provenance. A pointer derived from an array that
  is a subobject (a row of a multidimensional array, or an array member
  that is not a structure's last) has that array's byte range `[lo, hi)` as
  its `bounds`: arithmetic and accesses must stay within it (C11 6.5.6p8). -/
  | addr (alloc : AllocId) (off : Int) (bounds : Option (Int × Int) := none)
  /-- An integer address without provenance. -/
  | int (address : Nat)
  deriving BEq, Repr, Inhabited

/-- An abstract byte of memory. -/
inductive MByte where
  /-- An indeterminate byte. -/
  | undef
  | lit (b : UInt8)
  /-- Byte `i` (little-endian) of the representation of pointer `p`. -/
  | frag (p : Ptr) (i : Nat)
  /-- A byte of which only the bits set in `mask` are determinate (with the
  values of `v`): a write to a bit-field leaves the other bits of its bytes
  as they were. Never `mask = 0` or `mask = 255`. -/
  | bits (v mask : UInt8)
  /-- A byte whose value C leaves unspecified, `b` being the one the
  interpreter chooses: one of the 6 bytes after the 10 of an x87 extended
  value, which a store of the value writes without its value determining
  them (GCC's `fstpt` leaves them as they were), or the byte holding the
  sign of a floating value whose sign is free (`Value.float`). Copying it
  observes nothing; reading its value (as an integer, a character's value
  or part of a floating value) is a free result (`noteFree`; docs/INTERP.md,
  *Free floating results*), and but as a floating value's, loses a sign
  (`IState.signLost`). -/
  | unspec (b : UInt8)
  deriving BEq, Repr, Inhabited

/-- A value. Scalars are decoded; aggregates are their bytes. -/
inductive Value where
  | int (v : Int)
  /-- A value of character type that is not a plain number: an
  indeterminate byte, or a fragment of a pointer. It can be copied, but any
  computation on an indeterminate one is undefined (see `docs/INTERP.md`). -/
  | raw (b : MByte)
  /-- A value of floating type: its bit pattern, binary32 for `float` and
  binary64 for `double`, and whether its sign comes from one C leaves
  open (`signFree`: that of a NaN from an operation with a free result,
  through operations that keep or copy a sign, which may give a number, or
  read from an unspecified byte; docs/INTERP.md, *Floating point*). Only a
  NaN's free sign is explored (`printf`); a number's records where it came
  from, and using it otherwise loses it (`IState.signLost`). -/
  | float (v : FloatBits) (signFree : Bool)
  /-- A value of complex type: the bit patterns of its real and imaginary
  parts, each in the format of the corresponding real type, and whether
  the sign of each is free (as for `float`). -/
  | complex (re im : FloatBits) (reFree imFree : Bool)
  | ptr (p : Ptr)
  /-- A structure or union value: its bytes. -/
  | agg (bytes : Array MByte)
  | void
  /-- The result of a call to a non-void function that returned without a
  value (C11 6.9.1p12): using it is undefined. -/
  | missing
  deriving BEq, Repr, Inhabited

/-- How a run stops before or at the end of the program. -/
inductive Stop where
  | exit (status : Nat)
  /-- Abnormal termination: `abort()` or `__builtin_trap()`. -/
  | abort (why : String)
  | ub (reason : String) (loc : SrcPos) (msg : String)
  | unsupported (what : String) (loc : SrcPos) (msg : String)
  | outOfFuel (msg : String)
  deriving BEq, Repr, Inhabited

inductive AllocKind where
  | static
  | auto
  | heap
  | string
  /-- A function, by its index in `Program.functions`. -/
  | function (idx : Nat)
  /-- A temporary holding an rvalue structure or union (C11 6.2.4p8). -/
  | temp
  /-- An object declared but not defined in this translation unit. -/
  | external
  /-- The address of label `name` of the function of index `fn`
  (`ExprNode.labelAddr`, GNU *Labels as Values*): one allocation per label
  (`IState.labelAllocs`), a constant address in the code, valid in every
  activation of the function; it never dies. Labels on the same statement
  (`A: B: s`) are one entry point, with one allocation, of the first
  (`IState.labelCanon`). It is no object: an access through it is
  undefined. -/
  | label (fn : Nat) (name : String)
  deriving BEq, Repr, Inhabited

/-! Effective-type tags (one byte per byte of memory). -/
namespace Tag
def none : UInt8 := 0
/-- Any access is allowed (union members, bit-field storage). -/
def any : UInt8 := 1
def char : UInt8 := 2
def bool : UInt8 := 3
def short : UInt8 := 4
def int : UInt8 := 5
def long : UInt8 := 6
def llong : UInt8 := 7
def float32 : UInt8 := 8
def float64 : UInt8 := 9
def ptr : UInt8 := 10
def int128 : UInt8 := 11
def complex32 : UInt8 := 12
def complex64 : UInt8 := 13
/-- `long double` (when it is binary64, `Target.longDouble64`): a type of
its own, distinct from `double`. -/
def longDouble : UInt8 := 14
/-- `long double _Complex`, whose parts are `long double` (`__real__` and
`__imag__` of an object; its values are not supported). -/
def complexLongDouble : UInt8 := 15
def name (t : UInt8) : String :=
  match t.toNat with
  | 2 => "a character type" | 3 => "_Bool" | 4 => "short" | 5 => "int" | 6 => "long"
  | 7 => "long long" | 8 => "float" | 9 => "double" | 10 => "a pointer type"
  | 11 => "__int128" | 12 => "float _Complex" | 13 => "double _Complex" | 14 => "long double"
  | 15 => "long double _Complex"
  | _ => "no type"
/-- The real part type's tag of a complex tag. -/
def partOf (t : UInt8) : UInt8 :=
  if t == complex32 then float32 else if t == complex64 then float64
  else if t == complexLongDouble then longDouble else t
end Tag

structure Alloc where
  name : String
  kind : AllocKind
  base : Nat
  size : Nat
  bytes : Array MByte
  tags : ByteArray
  live : Bool := true
  readOnly : Bool := false
  /-- Declared objects keep their declared effective types; allocated
  objects take the type of the last store. -/
  declared : Bool := true
  /-- Whether anything has been stored into it (C11 6.3.2.1p2 needs to
  know whether an automatic object is uninitialised). -/
  written : Bool := false
  /-- The alignment it was allocated with: for a declared object, its own,
  which an `aligned` attribute may make less than its type's (#350). -/
  align : Nat := 1
  deriving Inhabited

/-- One memory access of the current full expression, for detecting
unsequenced conflicts. -/
structure Access where
  alloc : AllocId
  /-- The bits accessed, `[lo, hi)`, counted from the start of the
  allocation: an access to a bit-field covers only the field's bits, so
  that two bit-fields sharing a byte are distinct objects (C11 6.5p2). -/
  lo : Int
  hi : Int
  write : Bool
  /-- Sequenced before the value computation of the expression being
  evaluated (it was followed by a sequence point inside it). -/
  settled : Bool := false
  /-- Which touches of the compiler's semantics the access stands for
  (`AccessForm`, `Interp/Touch.lean`): by default, a scalar access through
  a pointer, a representation access. -/
  form : AccessForm := .scalar true .plain
  deriving Inhabited, Repr

structure VaState where
  args : Array (QualType × Value)
  pos : Nat := 0
  live : Bool := true
  /-- The call depth of the frame whose arguments these are. -/
  depth : Nat
  deriving Inhabited

/-- A `[static n]` precondition waiting for the bounds the entry
statements set (`Frame.staticChecks`). -/
structure StaticCheck where
  /-- The parameter's source name. -/
  name : String
  /-- The length `n`: a constant, or the bound the entry sets. -/
  len : ArrayLen
  /-- The pointee type. -/
  elem : CType
  /-- The argument. -/
  arg : Value
  /-- The call's position. -/
  loc : SrcPos
  /-- The bounds still to be set: the length's and the element type's. -/
  waits : List String
  deriving Inhabited

/-- A function activation. -/
structure Frame where
  fn : Nat := 0
  locals : Std.HashMap String AllocId := {}
  varargs : Array (QualType × Value) := #[]
  /-- The `[static n]` preconditions of the call (`OuterBound.static`)
  whose length is variable or whose element type has variable length
  arrays, checked once the entry statements have set the bounds they wait
  for. -/
  staticChecks : Array StaticCheck := #[]
  /-- The objects that `__builtin_alloca` and its variants allocated in
  this activation (`Builtin.alloca`), whose lifetimes end when it returns. -/
  allocas : Array AllocId := #[]
  deriving Inhabited

structure Config where
  /-- The step budget of one run. -/
  fuel : Nat := 20000000
  /-- The deepest call nesting allowed (the interpreter's own recursion is
  bounded by it). -/
  maxDepth : Nat := 100000
  /-- Pick unspecified orders pseudo-randomly from this seed (one run);
  without a seed, explore every order up to `maxRuns` runs. -/
  seed : Option Nat := none
  maxRuns : Nat := 64
  deriving Inhabited, Repr

/-- Data computed once per program. -/
structure Ctx where
  prog : Program
  target : Target
  /-- The local objects of each defined function, by unique name. -/
  localInfo : Array (Std.HashMap String LocalVar)
  /-- Function index by symbol. -/
  funBySymbol : Std.HashMap String Nat
  /-- The defined functions (by symbol) whose calls neither read nor write
  any object other than their own automatic objects, nor produce output:
  their order relative to other evaluations is never observable. -/
  pureFns : Std.HashSet String := {}
  /-- The functions (defined, or in the libc model) whose calls write no
  memory that outlives them, produce no output and allocate nothing. -/
  readOnlyFns : Std.HashSet String := {}
  /-- For each function, its automatic objects (and parameters) whose
  address is never taken. -/
  privateLocals : Array (Std.HashSet String) := #[]
  /-- The effective-type tag of each pointer type of the program (by
  `typeKey`), and the name of each such tag. -/
  ptrTags : Std.HashMap String UInt8 := {}
  ptrTagNames : Std.HashMap UInt8 String := {}
  /-- Whether the program can observe the floating-point environment: it
  declares one of the `<fenv.h>` functions, or has an operation in the
  scope of `#pragma STDC FENV_ACCESS ON` (`docs/INTERP.md`, *The
  floating-point environment*). Only then are the exceptions of the
  operations outside that scope tracked (`FenvState.unknown`). -/
  fenvUsed : Bool := false
  deriving Inhabited

/-- The floating-point environment of a run (C11 7.6): the dynamic rounding
mode and the status flags, as `Float.Fenv.Exc` sets. A flag is `raised`
when an operation in the scope of `#pragma STDC FENV_ACCESS ON`, or
`feraiseexcept`, raised it since it was last cleared; it is `unknown` when
an operation outside that scope may have raised it since then (whether it
does is not fixed: the operation may be evaluated at translation time, or
not at all, C11 7.6.1p2), or an operation for which C leaves it unspecified
(the inexact exception of a conversion to an integer type, F.4). -/
structure FenvState where
  mode : IEEEFloat.RoundingMode := .nearestEven
  raised : Float.Fenv.Exc := 0
  unknown : Float.Fenv.Exc := 0
  deriving Inhabited

structure IState where
  ctx : Ctx
  cfg : Config
  mem : Array Alloc := #[]
  nextBase : Nat := 0x10000
  /-- Allocation of each global object, string literal and function symbol. -/
  symbols : Std.HashMap String AllocId := {}
  frame : Frame := {}
  depth : Nat := 0
  fuel : Nat
  out : ByteArray := .empty
  /-- The size of `out` at the last `fflush(stdout)` or `fflush(NULL)` (0
  before the first): whatever `out` has beyond it would still be in a real
  run's stdout buffer, which `_Exit` and `quick_exit` do not flush. -/
  flushedOut : Nat := 0
  log : Array Access := #[]
  vaLists : Array VaState := #[]
  /-- The choices to replay (exploration), then the choices made. -/
  replay : Array Nat := #[]
  trace : Array (Nat × Nat) := #[]
  rng : Nat := 0
  temps : Array AllocId := #[]
  /-- Objects of the libc model, created when first needed: the ctype
  tables and the standard streams; and, as `var:NAME`, the program's
  objects `stdin`, `stdout` and `stderr` that point to them. -/
  libcObjs : Std.HashMap String AllocId := {}
  /-- Where the run first executed a floating operation with a free result
  (`FloatBits.isFree`: more than one result permitted), counting the
  folding of static initialisers (`GlobalInit.freeFloat`); `none` if it has
  executed none, so that every floating result so far was forced. -/
  freeFloat : Option SrcPos := none
  /-- Whether a free sign (`Value.float`) may have reached a value that does
  not record it: an unspecified byte read as a number (`byteValue`), a
  number whose sign is free used other than by an operation that keeps or
  sets its sign (`dropSign`), or a static initialiser folded freely
  (`GlobalInit.freeFloat`). From then on `printf` explores both signs of
  every NaN (decision 73b). -/
  signLost : Bool := false
  /-- The floating-point environment. -/
  fenv : FenvState := {}
  /-- The addresses of labels (`&&label`, `DataItem.labelAddr`), by
  function index and label: allocations of kind `label`, made at setup (`setup`)
  or for a static initialiser. -/
  labelAllocs : Std.HashMap (Nat × String) AllocId := {}
  /-- For each label on a statement that another label of the same
  statement precedes (`A: B: s`, `A: case 1: B: s`), by function index
  and label: the first, whose allocation it shares (`AllocKind.label`). -/
  labelCanon : Std.HashMap (Nat × String) String := {}
  deriving Inhabited

abbrev M := EStateM Stop IState

instance : Inhabited (M α) := ⟨throw (.outOfFuel "internal")⟩

def ub (reason : String) (loc : SrcPos) (msg : String) : M α := throw (.ub reason loc msg)
def unsupported (what : String) (loc : SrcPos) (msg : String) : M α :=
  throw (.unsupported what loc msg)
def internal (loc : SrcPos) (msg : String) : M α :=
  throw (.unsupported "internal" loc s!"interpreter error: {msg}")

def tick : M Unit := do
  let s ← get
  if s.fuel == 0 then throw (.outOfFuel s!"step budget of {s.cfg.fuel} exhausted")
  set { s with fuel := s.fuel - 1 }

/-- Record that the run executed, at `loc`, a floating operation whose
result is free (`IState.freeFloat`); the first location is kept. -/
def noteFree (loc : SrcPos) : M Unit :=
  modify fun s => if s.freeFloat.isSome then s else { s with freeFloat := some loc }

/-- Record that a free sign may have reached a value that does not record
it (`IState.signLost`). -/
def loseSign : M Unit :=
  modify fun s => { s with signLost := true }

/-- A floating operation at `loc` on the parts `operands` gave the parts
`results`: record it if its result is free (`FloatBits.isFree`; `exact`
for the sign operations and same-format conversions, which are never
free). -/
def noteFloat (loc : SrcPos) (exact : Bool) (operands results : List FloatBits) : M Unit :=
  if FloatBits.isFree exact operands results then noteFree loc else pure ()

/-- `noteFloat` sets `IState.freeFloat` to `loc` if it was unset and the
operation's result is free, and changes nothing else. -/
theorem noteFloat_ok (loc : SrcPos) (exact : Bool) (ops rs : List FloatBits) (s : IState) :
    noteFloat loc exact ops rs s =
      .ok () { s with freeFloat := s.freeFloat <|> (if FloatBits.isFree exact ops rs then some loc else none) } := by
  unfold noteFloat noteFree
  cases hf : FloatBits.isFree exact ops rs <;> cases h : s.freeFloat <;>
    simp [h, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure] <;>
    cases s <;> simp_all

/-- The reporting invariant of one operation: after `noteFloat`,
`IState.freeFloat` is unset exactly when it was before and the operation's
result is not free, so is forced (`LeanCFrontend/Float/Free.lean`). -/
theorem noteFloat_none (loc : SrcPos) (exact : Bool) (ops rs : List FloatBits) (s : IState) :
    ∃ s', noteFloat loc exact ops rs s = .ok () s' ∧
      (s'.freeFloat = none ↔ s.freeFloat = none ∧ FloatBits.isFree exact ops rs = false) := by
  refine ⟨_, noteFloat_ok loc exact ops rs s, ?_⟩
  cases s.freeFloat <;> cases FloatBits.isFree exact ops rs <;> simp

def tgt : M Target := return (← get).ctx.target
def prog : M Program := return (← get).ctx.prog

/-! ## Types -/

section Types
variable (p : Program) (t : Target)

def intKindOf? : CType → Option IntKind
  | .int k => some k
  | .enum id => some ((p.enums[id]?.map (·.compatible)).getD .uint)
  | _ => none

def isCharKind : IntKind → Bool
  | .char | .schar | .uchar => true
  | _ => false

partial def sizeOf : CType → Nat
  | .void => 1
  | .int k => (t.intLayout k).size
  | .enum id => (t.intLayout ((p.enums[id]?.map (·.compatible)).getD .uint)).size
  | .float k => (t.floatLayout k).size
  | .complex k => (t.complexLayout k).size
  | .pointer _ | .nullptr => t.pointer.size
  | .array e (.fixed n) => n * sizeOf e.ty
  | .array _ _ => 0
  | .function _ => 1
  | .composite id => (p.composites[id]?.map (·.size)).getD 0
  | .atomic _ size _ => size

partial def alignOf : CType → Nat
  | .void => 1
  | .int k => (t.intLayout k).align
  | .enum id => (t.intLayout ((p.enums[id]?.map (·.compatible)).getD .uint)).align
  | .float k => (t.floatLayout k).align
  | .complex k => (t.complexLayout k).align
  | .pointer _ | .nullptr => t.pointer.align
  | .array e _ => alignOf e.ty
  | .function _ => 1
  | .composite id => (p.composites[id]?.map (·.align)).getD 1
  | .atomic _ _ align => align

end Types

/-- The entries a complete entry of a linked program is compatible with as
another unit's definition (`Composite.linkedCompatible`, which linking
lists on both entries of a pair), when they are compatible with each other
too, each pair of them: then the entry, those and itself are compatible
with each other, and with no other entry (`typeKey`). None when it is
compatible with two entries that are not compatible with each other
(`Composite.linkedCompatible`: compatibility across units is not
transitive), so that no key may stand for its pointer types. -/
def linkedClique? (p : Program) (id : Nat) : Option (Array Nat) :=
  match p.composites[id]? with
  | none => some #[id]
  | some c =>
    let r := c.linkedCompatible
    if r.isEmpty then some #[id]
    else if r.all fun y => r.all fun z => y == z || p.linkedTagCompat y z then
      some ((r.push id).qsort (· < ·))
    else none

/-- A key identifying a type up to qualifiers, array lengths and function
parameters: object pointer types with different keys are not compatible.
A complete composite of a linked program is keyed by itself and the
entries compatible with it (`linkedClique?`), so that the pointer types of
two compatible definitions of separate units have one key, and those of
two definitions compatible with the same ones only. -/
partial def typeKey (p : Program) : CType → String
  | .void => "void"
  | .int k => IntKind.macroSpelling k
  | .enum id => IntKind.macroSpelling ((p.enums[id]?.map (·.compatible)).getD .uint)
  | .float k => match k with | .float => "float" | .double => "double" | _ => "long double"
  | .complex k => match k with
    | .float => "float _Complex" | .double => "double _Complex" | _ => "long double _Complex"
  | .pointer q => s!"{typeKey p q.ty} *"
  | .array e _ => s!"{typeKey p e.ty} []"
  | .function _ => "function"
  | .composite id => match p.composites[id]? with
    | some c =>
      let ids := ",".intercalate (((linkedClique? p id).getD #[id]).toList.map toString)
      s!"{if c.isUnion then "union" else "struct"} {c.tag.getD "<anonymous>"} #{ids}"
    | none => s!"composite #{id}"
  | .nullptr => "nullptr_t"
  | .atomic b _ _ => s!"_Atomic({typeKey p b})"

/-- The pointer types of a program, each with its own effective-type tag
(from `Tag.firstPtr`; `Tag.ptr` is shared by the rest). -/
abbrev PtrTags := Std.HashMap String UInt8

namespace Tag
/-- The first tag of a specific pointer type. -/
def firstPtr : UInt8 := 16
def isPtr (t : UInt8) : Bool := t == ptr || t ≥ firstPtr
/-- Two tags agree: equal, or both pointer tags with one of them generic. -/
def agree (a b : UInt8) : Bool := a == b || (isPtr a && isPtr b && (a == ptr || b == ptr))
/-- Whether bytes of tag `obj` may be accessed by an lvalue of tag `acc`: the
tags agree, or the bytes are of a complex object and the lvalue of its
corresponding real type, which reaches its parts (C11 6.2.5p13). -/
def allows (obj acc : UInt8) : Bool := agree obj acc || partOf obj == acc && obj != acc
end Tag

/-- Whether a type is, or is derived (by pointers, arrays and `_Atomic`)
from, a linked program's entry compatible with entries that are not
compatible with each other: an entry of forward declarations compatible
with several completions of its tag (`Composite.linkedForward`), or a
complete entry compatible with two definitions of other units that are not
(`Composite.linkedCompatible`, `linkedClique?`). -/
partial def reachesLinkedForward (p : Program) : CType → Bool
  | .pointer q => reachesLinkedForward p q.ty
  | .array e _ => reachesLinkedForward p e.ty
  | .atomic b _ _ => reachesLinkedForward p b
  | .composite id => (p.composites[id]?).any (!·.linkedForward.isEmpty) || (linkedClique? p id).isNone
  | _ => false

/-- The effective-type tag of a scalar type. A complex object's bytes have
the complex type's tag: an lvalue of the corresponding real type may reach
them (its parts, `Tag.allows`), but a complex lvalue may not reach an
array of two real elements, which only has the same representation (C11
6.2.5p13). -/
def scalarTag (p : Program) (pt : PtrTags) : CType → UInt8
  | .float .float => Tag.float32
  | .float .longDouble => Tag.longDouble
  | .float _ => Tag.float64
  | .complex .float => Tag.complex32
  | .complex .longDouble => Tag.complexLongDouble
  | .complex _ => Tag.complex64
  | .nullptr => Tag.ptr
  -- A pointer type derived from an entry compatible with several
  -- completions, or with several definitions that are not compatible with
  -- each other (`reachesLinkedForward`), is compatible with the pointer
  -- types derived from each, which are not with each other: the generic
  -- tag, which agrees with every pointer tag (C11 6.5p7, 6.2.7p1).
  | ty@(.pointer _) => if reachesLinkedForward p ty then Tag.ptr else (pt[typeKey p ty]?).getD Tag.ptr
  | ty => match intKindOf? p ty with
    | some k => match k with
      | .char | .schar | .uchar => Tag.char
      | .bool => Tag.bool
      | .short | .ushort => Tag.short
      | .int | .uint => Tag.int
      | .long | .ulong => Tag.long
      | .llong | .ullong => Tag.llong
      | .int128 | .uint128 => Tag.int128
      -- As its carrier (`IntKind.carrier`).
      | .bits _ w => if w < 8 then Tag.char else if w < 16 then Tag.short else if w < 32 then Tag.int
        else if w < 64 then Tag.long else Tag.int128
    | none => Tag.any

/-- The tags of a declared object of type `ty`, written at `off`. -/
partial def declTags (p : Program) (t : Target) (pt : PtrTags) (ty : CType) (off : Nat) (tags : ByteArray) :
    ByteArray :=
  let fill (tg : UInt8) (n : Nat) (tags : ByteArray) : ByteArray := Id.run do
    let mut tags := tags
    for i in [off:off + n] do
      if i < tags.size then tags := tags.set! i tg
    return tags
  match ty with
  | .array e (.fixed n) =>
    let es := sizeOf p t e.ty
    if es == 0 then tags
    else
      match e.ty with
      | .int _ | .enum _ | .float _ | .complex _ | .pointer _ =>
        -- A scalar array: fill in one pass.
        fill (scalarTag p pt e.ty) (n * es) tags
      | _ => Id.run do
        let mut tags := tags
        for i in [0:n] do
          tags := declTags p t pt e.ty (off + i * es) tags
        return tags
  | .array _ _ => tags
  | .composite id =>
    match p.composites[id]? with
    | none => tags
    | some c =>
      if c.isUnion then fill Tag.any c.size tags
      else Id.run do
        let mut tags := tags
        for m in c.members do
          match m.bitField with
          | some bf =>
            if bf.width > 0 then
              let lo := off + bf.unitOffset + bf.bitPos / 8
              for i in [lo:off + bf.unitOffset + (bf.bitPos + bf.width - 1) / 8 + 1] do
                if i < tags.size then tags := tags.set! i Tag.any
          | none => tags := declTags p t pt m.type.ty (off + m.offset) tags
        return tags
  | .void | .function _ => tags
  -- An atomic object holds a value of its non-atomic type (any padding
  -- bytes after it are untagged).
  | .atomic b _ _ => declTags p t pt b off tags
  | ty => fill (scalarTag p pt ty) (sizeOf p t ty) tags

/-! ## Allocations -/

def roundUp (n a : Nat) : Nat := if a ≤ 1 then n else (n + a - 1) / a * a

/-- Create an allocation. -/
def newAlloc (name : String) (kind : AllocKind) (size align : Nat) (bytes : Array MByte)
    (declaredType : Option CType) (readOnly : Bool := false) : M AllocId := do
  let s ← get
  let base := roundUp s.nextBase (max align 16)
  let tags0 := ByteArray.mk (Array.replicate size Tag.none)
  let tags := match declaredType with
    | some ty => declTags s.ctx.prog s.ctx.target s.ctx.ptrTags ty 0 tags0
    | none => tags0
  let a : Alloc := { name, kind, base, size, bytes, tags, readOnly, declared := declaredType.isSome, align }
  let id := s.mem.size
  set { s with mem := s.mem.push a, nextBase := base + size + 16 }
  return id

/-- The address of the label `l` of the function of index `fn`
(`AllocKind.label`): its allocation, made the first time. -/
def labelAlloc (fn : Nat) (l : String) : M AllocId := do
  let l := (← get).labelCanon.getD (fn, l) l
  if let some id := (← get).labelAllocs[(fn, l)]? then return id
  let fnName := ((← get).ctx.prog.functions[fn]?.map (·.name)).getD "?"
  let id ← newAlloc s!"&&{l} of {fnName}" (.label fn l) 1 1 #[.lit 0] none (readOnly := true)
  modify fun s => { s with labelAllocs := s.labelAllocs.insert (fn, l) id }
  return id

def getAlloc (id : AllocId) : M Alloc := do
  match (← get).mem[id]? with
  | some a => return a
  | none => internal default s!"no allocation {id}"

/-- End an allocation's lifetime. Its contents are dropped: a dead
allocation is never read again. -/
def killAlloc (id : AllocId) : M Unit :=
  modify fun s => { s with mem := s.mem.modify id fun a =>
    { a with live := false, bytes := #[], tags := .empty } }

/-- The report of a use (`what`, such as "read of") of a pointer to the
dead allocation `a`: `use-after-free` for freed memory, `dead-object`
otherwise, as for an access through it (`checkAccess`). -/
def deadPtrUB (a : Alloc) (loc : SrcPos) (what : String) : M α :=
  if a.kind == .heap then ub "use-after-free" loc s!"{what} a pointer to freed memory"
  else ub "dead-object" loc s!"{what} a pointer to '{a.name}' after the end of its lifetime"

/-- Using the value of a pointer to an object whose lifetime has ended,
freed memory included, is undefined: the value is indeterminate (C17
6.2.4p2, 7.22.3p1; J.2). Checked at every lvalue conversion of a pointer
and every use of a pointer value (docs/INTERP.md, *Pointers to dead
objects*); a null pointer, an address without provenance, and a pointer to
a live object or one past its end pass. -/
@[inline] def checkLivePtr (p : Ptr) (loc : SrcPos) (what : String) : M Unit :=
  match p with
  | .addr id .. => do
    match (← get).mem[id]? with
    | some a => if !a.live then deadPtrUB a loc what
    | none => pure ()
  | _ => pure ()

/-- `checkLivePtr` of a pointer value; other values pass. -/
@[inline] def checkLiveValue (v : Value) (loc : SrcPos) (what : String) : M Unit :=
  match v with
  | .ptr p => checkLivePtr p loc what
  | _ => pure ()

/-- Whether `v` is a pointer to a dead allocation. -/
def isDeadPtr (v : Value) : M Bool :=
  match v with
  | .ptr (.addr id ..) => return !(((← get).mem[id]?.map (·.live)).getD true)
  | _ => return false

/-- The numeric address of a pointer. -/
def ptrAddress (p : Ptr) : M Nat := do
  match p with
  | .null => return 0
  | .int n => return n
  | .addr a o .. =>
    let al ← getAlloc a
    return ((al.base : Int) + o).toNat % 2 ^ 64

/-- An integer converted to a pointer (C11 6.3.2.3p5): the null pointer for
0; otherwise the address regains the provenance of the live allocation it
lies in (or one past), if any. -/
def intToPtr (n : Nat) : M Ptr := do
  if n == 0 then return .null
  let s ← get
  let mut found : Option (AllocId × Int) := none
  for h : i in [0:s.mem.size] do
    let a := s.mem[i]
    if a.live && a.base ≤ n && n ≤ a.base + a.size then
      found := some (i, (n : Int) - a.base)
  match found with
  | some (i, o) => return .addr i o
  | none => return .int n

/-- The numeric value of an abstract byte that is not indeterminate; an
unspecified byte's value is a free result at `loc` (`MByte.unspec`). -/
def byteValue (b : MByte) (loc : SrcPos := default) : M (Option Nat) := do
  match b with
  | .undef => return none
  | .lit v => return some v.toNat
  | .unspec v =>
    noteFree loc
    loseSign
    return some v.toNat
  | .frag p i => return some ((← ptrAddress p) / 2 ^ (8 * i) % 256)
  | .bits .. => return none

/-- The value of an abstract byte and the mask of its determinate bits. -/
def byteBits (b : MByte) (loc : SrcPos := default) : M (Nat × Nat) := do
  match b with
  | .bits v m => return (v.toNat, m.toNat)
  | _ => match ← byteValue b loc with
    | some v => return (v, 255)
    | none => return (0, 0)

/-! ## Choices -/

/-- Choose one of `n` alternatives at a point the program leaves
unspecified: replay the exploration prefix, then use the seed, or take the
first. -/
def choose (n : Nat) : M Nat := do
  if n ≤ 1 then return 0
  let s ← get
  let i := s.trace.size
  let c ← if h : i < s.replay.size then pure (min s.replay[i] (n - 1))
    else match s.cfg.seed with
      | some _ =>
        -- A 64-bit linear congruential generator.
        let r := (s.rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
        set { s with rng := r }
        pure ((r / 2 ^ 33) % n)
      | none => pure 0
  modify fun s => { s with trace := s.trace.push (c, n) }
  return c

/-! ## Access logging and unsequenced conflicts -/

def logAccess (a : Access) : M Unit := modify fun s => { s with log := s.log.push a }

/-- Whether two accesses are to the same scalar object (C17 6.5p2), by the
rule of lean-verified-c-compiler's semantics (`Touch.Same`,
`AccessForm.same`; docs/INTERP.md, *Sequencing*). -/
def sameObject (x y : Access) : Bool :=
  x.alloc == y.alloc && x.form.same x.lo x.hi y.form y.lo y.hi

/-- Two operand evaluations that are unsequenced (log ranges `[a0, a1)` and
`[b0, b1)`) must not access the same scalar object with at least one write
(C11 6.5p2, `sameObject`). -/
def checkUnseq (loc : SrcPos) (r1 r2 : Nat × Nat) : M Unit := do
  let log := (← get).log
  for i in [r1.1:r1.2] do
    let x := log[i]!
    for j in [r2.1:r2.2] do
      let y := log[j]!
      if (x.write || y.write) && sameObject x y then
        ub "unsequenced" loc
          (if x.write && y.write then "two unsequenced modifications of the same object"
           else "an unsequenced modification and read of the same object")

/-- The store `st` of an assignment is unsequenced with the side effects
(the writes) of its operands (C11 6.5.16p3). -/
def checkStore (loc : SrcPos) (r : Nat × Nat) (st : Access) : M Unit := do
  let log := (← get).log
  for i in [r.1:r.2] do
    let x := log[i]!
    if x.write && !x.settled && sameObject x st then
      ub "unsequenced" loc "the store of an assignment is unsequenced with a side effect on the same object"

/-- The accesses logged from position `start` on are followed by a
sequence point (after the first operand of `&&`, `||`, `?:` and `,`, and
before a call): they are sequenced before the value computation of the
enclosing expression, but still unsequenced with its siblings. -/
def settle (start : Nat) : M Unit := modify fun s =>
  { s with log := Id.run do
      let mut log := s.log
      for i in [start:log.size] do
        log := log.modify i ({ · with settled := true })
      return log }

/-- Run `x` with an empty access log, restoring the current one afterwards:
the evaluations inside a called function (or a statement expression) are
indeterminately sequenced with the caller's, never unsequenced. -/
def isolated (x : M α) : M α := do
  let saved := (← get).log
  modify fun s => { s with log := #[] }
  let r ← tryCatch x fun e => do modify (fun s => { s with log := saved }); throw e
  modify fun s => { s with log := saved }
  return r

/-! ## Byte access -/

/-- Check an access of `size` bytes at `p` with alignment `align`, log it,
and return the allocation and offset. `form` is what the access stands for
in the unsequenced-access check (`AccessForm`). -/
def checkAccess (p : Ptr) (size align : Nat) (write : Bool) (loc : SrcPos)
    (form : AccessForm := .scalar true .plain) : M (AllocId × Nat) := do
  match p with
  | .null => ub "null-dereference" loc "access through a null pointer"
  | .int n => ub "invalid-pointer" loc s!"access through the address 0x{String.ofList (Nat.toDigits 16 n)}, which has no provenance"
  | .addr id o bounds =>
    let a ← getAlloc id
    match a.kind with
    | .function _ => ub "invalid-pointer" loc "access to a function as an object"
    | .label _ l => ub "invalid-pointer" loc s!"access to the address of the label '{l}' as an object"
    | .external => unsupported "external-object" loc s!"access to '{a.name}', which this translation unit does not define"
    | _ => pure ()
    if !a.live then
      if a.kind == .heap then ub "use-after-free" loc s!"access to freed memory"
      else ub "dead-object" loc s!"access to '{a.name}' after the end of its lifetime"
    if o < 0 || o + size > a.size then
      ub "out-of-bounds" loc s!"access of {size} bytes at offset {o} of '{a.name}' ({a.size} bytes)"
    if let some (lo, hi) := bounds then
      if o < lo || o + size > hi then
        ub "out-of-bounds" loc s!"access of {size} bytes at offset {o} of '{a.name}', outside its subarray at offsets {lo} to {hi}"
    if ((a.base : Int) + o) % (align : Int) != 0 then
      ub "misaligned-access" loc s!"access requiring alignment {align} at offset {o} of '{a.name}'"
    logAccess { alloc := id, lo := 8 * o, hi := 8 * (o + size), write, form }
    return (id, o.toNat)

/-- Narrow the last logged access to the bits `[lo, hi)` of its
allocation (a bit-field access, `AccessForm.bitField`). -/
def narrowLastAccess (lo hi : Nat) : M Unit := modify fun s =>
  { s with log := s.log.modify (s.log.size - 1) fun a => { a with lo := lo, hi := hi, form := .bitField } }

def readBytes (id : AllocId) (off n : Nat) : M (Array MByte) := do
  let a ← getAlloc id
  return a.bytes.extract off (off + n)

def readTags (id : AllocId) (off n : Nat) : M ByteArray := do
  let a ← getAlloc id
  return a.tags.extract off (off + n)

def writeBytes (id : AllocId) (off : Nat) (bs : Array MByte) : M Unit :=
  modify fun s => { s with mem := s.mem.modify id fun a => Id.run do
    let mut bytes := a.bytes
    for h : i in [0:bs.size] do
      bytes := bytes.set! (off + i) bs[i]
    return { a with bytes, written := true } }

def setTags (id : AllocId) (off n : Nat) (tg : UInt8) : M Unit :=
  modify fun s => { s with mem := s.mem.modify id fun a => Id.run do
    let mut tags := a.tags
    for i in [off:off + n] do
      tags := tags.set! i tg
    return { a with tags } }

def copyTags (id : AllocId) (off : Nat) (tags : ByteArray) : M Unit :=
  modify fun s => { s with mem := s.mem.modify id fun a => Id.run do
    let mut tg := a.tags
    for i in [0:tags.size] do
      tg := tg.set! (off + i) tags[i]!
    return { a with tags := tg } }

/-! ## Scalar representations -/

/-- The `n` little-endian bytes of `v` (reduced modulo `2 ^ (8 * n)`). -/
def leBytesL : Nat → Nat → List MByte
  | _, 0 => []
  | v, n + 1 => .lit (UInt8.ofNat (v % 256)) :: leBytesL (v / 256) n

def leBytes (v : Nat) (n : Nat) : Array MByte := (leBytesL v n).toArray

/-- Two's-complement reduction of `v` to `w` bits, as an unsigned number. -/
def toBits (w : Nat) (v : Int) : Nat := (v % ((2 ^ w : Nat) : Int)).toNat

/-- Interpret `w` bits as a signed number. -/
def ofBitsSigned (w : Nat) (b : Nat) : Int :=
  if w > 0 && b ≥ 2 ^ (w - 1) then (b : Int) - (2 ^ w : Nat) else b

/-- Wrap an integer to the range of kind `k` (C11 6.3.1.3; GCC reduces
modulo 2^N for signed kinds too). -/
def wrapKind (t : Target) (k : IntKind) (v : Int) : Int :=
  if k == .bool then (if v == 0 then 0 else 1)
  else
    let w := t.intWidth k
    let b := toBits w v
    if t.isSigned k then ofBitsSigned w b else b

/-- The index of the byte (little-endian) of a value of format `fmt` that
holds its sign bit. -/
def signByte : FloatFormat → Nat
  | .binary32 => 3
  | .binary64 => 7
  | .x87Extended => 9
  | .binary128 => 15

/-- The `n` bytes of a floating value: its bit pattern, little-endian (an
x87 extended value's 10, then unspecified bytes, `MByte.unspec`, chosen
zero). A NaN's bytes are those of the NaN computed, its payload included:
where C leaves the payload open the operation that computed it is reported
as free (`noteFloat`; docs/INTERP.md, *Floating point*). The byte with the
sign of a NaN whose sign is free (`signFree`) is unspecified. -/
def floatBytes (v : FloatBits) (signFree : Bool) (n : Nat) : Array MByte :=
  let bs := if v.format == .x87Extended && n > 10 then
      leBytes v.toNat 10 ++ Array.replicate (n - 10) (.unspec 0)
    else leBytes v.toNat n
  if signFree then
    match bs[signByte v.format]? with
    | some (.lit b) => bs.set! (signByte v.format) (.unspec b)
    | _ => bs
  else bs

/-- Decode bytes as a floating value of kind `k`, in the target's format
for it (an x87 extended value is the first 10 bytes of its 16; the rest
are padding), and whether its sign is free: whether its sign byte is
unspecified (`Value.float`). An unspecified byte is a free result
(`noteFree`), but one read so is not lost (`IState.signLost`): an
unspecified sign byte is recorded in the flag, and another byte holds no
sign. -/
def decodeFloat (k : FloatKind) (bs : Array MByte) (loc : SrcPos) : M (FloatBits × Bool) := do
  let fmt := (← get).ctx.target.floatFormat k
  let bs := if fmt == .x87Extended then bs.extract 0 10 else bs
  let mut v := 0
  for h : i in [0:bs.size] do
    let b ← match bs[i] with
      | .unspec b => noteFree loc; pure (some b.toNat)
      | b => byteValue b loc
    match b with
    | some b => v := v + b * 2 ^ (8 * i)
    | none => ub "indeterminate-read" loc "read of a floating object whose value is indeterminate"
  let x := FloatBits.ofNat fmt v
  return (x, bs[signByte fmt]? matches some (.unspec _))

/-- Encode a scalar or aggregate value of type `ty`. -/
def encode (ty : CType) (v : Value) (loc : SrcPos) : M (Array MByte) := do
  let s ← get
  let p := s.ctx.prog
  let t := s.ctx.target
  let n := sizeOf p t ty
  match v with
  | .agg bs => return bs
  | .raw b => return #[b]
  | .int x => return leBytes (toBits (8 * n) x) n
  | .float v f => return floatBytes v f n
  | .complex re im fr fi => return floatBytes re fr (n / 2) ++ floatBytes im fi (n / 2)
  | .ptr .null => return leBytes 0 n
  | .ptr (.int a) => return leBytes a n
  | .ptr q@(.addr ..) => return (List.range n).toArray.map (MByte.frag q)
  | .void => internal loc "storing a void value"
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"

/-- Decode bytes as a pointer (C11 6.2.6.1): the pointer whose fragments
they are, in order, or else the integer address they spell. -/
def decodePtr (bs : Array MByte) (loc : SrcPos) : M Ptr := do
  if let some (MByte.frag q 0) := bs[0]? then
    if bs.size == 8 && (List.range 8).all (fun i => bs[i]! == .frag q i) then return q
  let mut v := 0
  for h : i in [0:bs.size] do
    match ← byteValue bs[i] loc with
    | some b => v := v + b * 2 ^ (8 * i)
    | none => ub "indeterminate-read" loc "read of a pointer object whose value is indeterminate"
  intToPtr v

/-- Decode bytes as a value of scalar or aggregate type `ty`. -/
def decode (ty : CType) (bs : Array MByte) (loc : SrcPos) : M Value := do
  let s ← get
  let p := s.ctx.prog
  let t := s.ctx.target
  match ty with
  | .pointer _ => return .ptr (← decodePtr bs loc)
  | .nullptr => return .ptr .null
  | .composite _ | .array .. => return .agg bs
  | .float k => let (x, f) ← decodeFloat k bs loc; return .float x f
  | .complex k =>
    -- The two parts, real first, each a value of the real type.
    let h := bs.size / 2
    let (re, fr) ← decodeFloat k (bs.extract 0 h) loc
    let (im, fi) ← decodeFloat k (bs.extract h bs.size) loc
    return .complex re im fr fi
  | _ =>
    match intKindOf? p ty with
    | none => internal loc "decoding a value of non-scalar type"
    | some k =>
      if isCharKind k then
        match bs[0]? with
        | some (MByte.lit b) => return .int (if t.isSigned k then ofBitsSigned 8 b.toNat else b.toNat)
        | some b => return .raw b
        | none => internal loc "decoding an empty character"
      let mut v := 0
      for h : i in [0:bs.size] do
        match ← byteValue bs[i] loc with
        | some b => v := v + b * 2 ^ (8 * i)
        | none => ub "indeterminate-read" loc "read of an object whose value is indeterminate"
      if k == .bool && v > 1 then
        ub "invalid-bool" loc s!"read of a _Bool object holding {v}, a trap representation"
      let x : Int := if t.isSigned k then ofBitsSigned (8 * bs.size) v else v
      -- An object of a `bits` type whose bytes do not hold a value of it
      -- (padding bits that do not extend it): GCC assumes they do.
      if k.isBits && !(t.intMin k ≤ x && x ≤ t.intMax k) then
        ub "invalid-bits" loc s!"read of an object of type '{k.macroSpelling}' holding {x}, a trap representation"
      return .int x

/-- The integer value of a character value, or an error for an
indeterminate one. -/
def forceInt (v : Value) (k : Option IntKind) (loc : SrcPos) : M Int := do
  match v with
  | .int x => return x
  | .raw b =>
    match ← byteValue b loc with
    | some x =>
      let t ← tgt
      let signed := match k with
        | some k => t.isSigned k
        | none => false
      return if signed then ofBitsSigned 8 x else x
    | none => ub "indeterminate-read" loc "use of an indeterminate value"
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected an integer value, got {repr v}"

/-- Record that the free sign of a number, a floating value or a part of
a complex one, is lost if it is (`IState.signLost`), the value's flags
being dropped; a NaN's is not, since no other operation's result depends on
a NaN's sign but by being a NaN, whose sign is free. -/
def dropSign (v : Value) : M Unit := do
  match v with
  | .float b f => if f && !b.isNaN then loseSign
  | .complex re im fr fi => if (fr && !re.isNaN) || (fi && !im.isNaN) then loseSign
  | _ => pure ()

theorem dropSign_float_false (b : FloatBits) (s : IState) :
    dropSign (.float b false) s = .ok () s := rfl

/-- The bits of a floating value; using a missing return value is
undefined (C11 6.9.1p12). The flag is dropped (`dropSign`): the
operations that keep or copy a sign use `asFloatF`. -/
def asFloat (v : Value) (loc : SrcPos) : M FloatBits := do
  match v with
  | .float b _ => dropSign v; return b
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected a floating value, got {repr v}"

/-- The bits of a floating value and whether its sign is free
(`Value.float`). -/
def asFloatF (v : Value) (loc : SrcPos) : M (FloatBits × Bool) := do
  match v with
  | .float b f => return (b, f)
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected a floating value, got {repr v}"

/-- The parts of a complex value and whether the sign of each is free
(`Value.complex`). -/
def asComplexF (v : Value) (loc : SrcPos) : M (FloatBits × FloatBits × Bool × Bool) := do
  match v with
  | .complex re im fr fi => return (re, im, fr, fi)
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected a complex value, got {repr v}"

/-- A floating value computed by an operation that is not exact: a NaN
result's sign is free (any quiet NaN is permitted). -/
def freeF (r : FloatBits) : Value := .float r r.isNaN

/-- The parts of a complex value, dropping the flags as `asFloat` does. -/
def asComplex (v : Value) (loc : SrcPos) : M (FloatBits × FloatBits) := do
  match v with
  | .complex re im _ _ => dropSign v; return (re, im)
  | .missing => ub "no-return-value" loc "use of the value of a function that returned without one"
  | _ => internal loc s!"expected a complex value, got {repr v}"

end LeanCFrontend.Interp
