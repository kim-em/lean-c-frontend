/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Ast.ProgramEq
import LeanCFrontend.Ast.TypeIntern
import LeanCFrontend.Ast.TypeMemo
import LeanCFrontend.Util.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The JSON encoding of the elaborated AST

`encodeString` writes a `Program` as a JSON document (directly, without
building a `Json` value) and `decode` turns one back:
`decodeString (encodeString p) = p` for every program whose document nests
arrays and objects at most `Json.Limits.maxDepth` deep, the bound of the
decoder, and whose floating constants have the format of their types (as
`WellTyped` requires: the wire format does not repeat it; the test suite
checks this, with `roundTrip`, on every program it elaborates).
`encodeChecked`, which `--emit=json` uses, refuses a program with a
floating constant of another format, and a deeper
program instead of writing a document that cannot be read back. The encoding is documented in `docs/AST.md`
(section *JSON encoding*) and described by the JSON Schema
`docs/ast.schema.json`.

The main points:

* The document is an object whose first two members are `"format":
  "cfrontend/ast"` and `"version": 1`. The decoder refuses any other
  format or version. Version 1 is not frozen (decision 36): it changes
  in place, so a document should be read by a decoder of the commit that
  wrote it. The decoder ignores the members it does not know, and
  refuses unknown kinds and constructors.
* The third member, `"capabilities"`, lists what the producer guarantees
  beyond the version (`capabilities`; docs/AST.md, *Versioning*):
  `"sizeof-erased-vm"`, every `sizeofType` and `alignofType` node whose
  operand had a size expression that the AST does not keep is marked
  (`erasedVM`). The encoder always writes it; the decoder accepts a
  document without it (one written before it existed).
* Every structure is an object whose keys are its Lean field names, in
  declaration order. A value of an inductive type whose constructors all
  lack arguments is a string, the constructor name; a value of any other
  inductive type is an object whose first member `"kind"` is the
  constructor name, followed by the constructor's arguments. `Option` is the value
  or `null`.
* An `Expr` is one object: its node's `kind`, then `type`, `cat` and `loc`,
  then the node's fields. A node field named `kind` in Lean is written
  `convKind`, `arithKind` or `cmpKind`.
* Types are interned: the document's `types` table lists every `QualType`
  once, and every type is written as its index in the table. An entry
  refers only to earlier entries. Source files are interned the same way in
  `files`, and a position is `[file, line, col]`.
* Integers are JSON numbers when their magnitude is at most `2^53 - 1`
  (exactly representable as an IEEE double, so every JSON consumer reads
  them exactly), and decimal strings otherwise. Floating-point bit patterns
  are hexadecimal strings, `0x` and 8 digits (binary32), 16 (binary64), 20
  (x87 extended) or 32 (binary128).

The encoding is total and deterministic: object keys are in a fixed order,
and the tables are in order of first use in a fixed traversal. The encoder
is linear in the size of the program: a type occurrence costs a bounded
hash and lookup when the type, or one sharing its components, was met
before, and a new type a walk down to the types it shares (`lookupIdx`).
-/

namespace LeanCFrontend.Ast.JsonCodec

open Std

/-- The `format` member of an encoded program. -/
def formatName : String := "cfrontend/ast"
/-- The version of the encoding this module writes and reads. -/
def formatVersion : Nat := 1

/-- The capabilities the encoder declares in every document, its
`"capabilities"` member (docs/AST.md, *Versioning*): guarantees of the
producer that a consumer can check on the raw document before decoding it,
without a new version. `"sizeof-erased-vm"`: every `sizeofType` and
`alignofType` node whose operand as written had a size expression of a
variable length array declarator, or a `typeof` operand of variably
modified type, that the AST does not keep, has `erasedVM` set; a document
without it may have such nodes unmarked. The typed source tree's encoding
declares the same. A program decoded from a document is encoded again with
the capabilities that document declares (`declaredCapabilities`), which the
program keeps, not these: `--decode-json --emit=json` of a document without
them writes `"capabilities":[]`. `"used-externals"`: the program's
`usedExternals` member lists every external symbol the unit uses in the
sense of C11 6.9p5 (`Program.usedExternals`), and its absence means there
are none; a document without the capability may omit some, or all. -/
def capabilities : Array String := #["sizeof-erased-vm", "used-externals"]

/-- The `"capabilities"` member `caps`, as written after `"version"`. -/
def capabilitiesText (caps : Array String := capabilities) : String :=
  ",\"capabilities\":[" ++ ",".intercalate (caps.toList.map fun c => "\"" ++ c ++ "\"") ++ "]"

/-- The largest magnitude written as a JSON number. -/
def maxSafe : Nat := 2 ^ 53 - 1

/-! ## Names of the enumerations -/

/-- An enumeration written as a string: every value, and its name. -/
class JsonEnum (α : Type) where
  all : List α
  name : α → String

instance : JsonEnum IntKind where
  all := IntKind.all
  name
    | .bool => "bool" | .char => "char" | .schar => "schar" | .uchar => "uchar"
    | .short => "short" | .ushort => "ushort" | .int => "int" | .uint => "uint"
    | .long => "long" | .ulong => "ulong" | .llong => "llong" | .ullong => "ullong"
    | .int128 => "int128" | .uint128 => "uint128"
    -- A `bits` type is written as the kind of its carrier, with a `width`
    -- (`cType`).
    | k@(.bits ..) => match k.carrier with
      | .schar => "schar" | .uchar => "uchar" | .short => "short" | .ushort => "ushort"
      | .int => "int" | .uint => "uint" | .long => "long" | .ulong => "ulong"
      | .int128 => "int128" | _ => "uint128"

instance : JsonEnum FloatKind where
  all := [.float, .double, .longDouble]
  name | .float => "float" | .double => "double" | .longDouble => "longDouble"

instance : JsonEnum ValueCat where
  all := [.lvalue, .rvalue]
  name | .lvalue => "lvalue" | .rvalue => "rvalue"

instance : JsonEnum ConvKind where
  all := [.intPromotion, .usualArith, .lvalue, .arrayDecay, .functionDecay, .toBool,
    .nullToPointer, .pointerToInt, .intToPointer, .pointerToPointer, .defaultArgPromotion,
    .assign, .cast, .toVoid, .toTransparentUnion]
  name
    | .intPromotion => "intPromotion" | .usualArith => "usualArith" | .lvalue => "lvalue"
    | .arrayDecay => "arrayDecay" | .functionDecay => "functionDecay" | .toBool => "toBool"
    | .nullToPointer => "nullToPointer" | .pointerToInt => "pointerToInt"
    | .intToPointer => "intToPointer" | .pointerToPointer => "pointerToPointer"
    | .defaultArgPromotion => "defaultArgPromotion" | .assign => "assign"
    | .cast => "cast" | .toVoid => "toVoid" | .toTransparentUnion => "toTransparentUnion"

instance : JsonEnum ArithOp where
  all := [.add, .sub, .mul, .div, .rem, .shl, .shr, .bitAnd, .bitXor, .bitOr]
  name
    | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
    | .shl => "shl" | .shr => "shr" | .bitAnd => "bitAnd" | .bitXor => "bitXor"
    | .bitOr => "bitOr"

instance : JsonEnum CmpOp where
  all := [.lt, .gt, .le, .ge, .eq, .ne]
  name | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge" | .eq => "eq" | .ne => "ne"

instance : JsonEnum UnaryArith where
  all := [.neg, .bitNot]
  name | .neg => "neg" | .bitNot => "bitNot"

instance : JsonEnum OverflowOp where
  all := [.add, .sub, .mul]
  name | .add => "add" | .sub => "sub" | .mul => "mul"

instance : JsonEnum MinMaxOp where
  all := MinMaxOp.all
  name
    | .minimum => "minimum" | .maximum => "maximum" | .minimumNumber => "minimumNumber"
    | .maximumNumber => "maximumNumber"

instance : JsonEnum IntegralOp where
  all := IntegralOp.all
  name op := op.suffix

instance : JsonEnum Linkage where
  all := [.external, .internal, .none]
  name | .external => "external" | .internal => "internal" | .none => "none"

instance : JsonEnum DefStatus where
  all := [.definition, .declaration, .tentative]
  name | .definition => "definition" | .declaration => "declaration" | .tentative => "tentative"

instance : JsonEnum DeclScope where
  all := [.file, .block]
  name | .file => "file" | .block => "block"

instance : JsonEnum DeclStorage where
  all := [.none, .extern, .static]
  name | .none => "none" | .extern => "extern" | .static => "static"

instance : JsonEnum SysOrigin where
  all := [.include, .marker]
  name | .include => "include" | .marker => "marker"

instance : JsonEnum FunctionDef where
  all := [.none, .external, .inlineOnly, .internal]
  name
    | .none => "none" | .external => "external" | .inlineOnly => "inlineOnly"
    | .internal => "internal"

instance : JsonEnum Visibility where
  all := [.default, .hidden, .protectedVis, .internalVis]
  name
    | .default => "default" | .hidden => "hidden" | .protectedVis => "protectedVis"
    | .internalVis => "internalVis"

instance : JsonEnum TlsModel where
  all := [.globalDynamic, .localDynamic, .initialExec, .localExec]
  name
    | .globalDynamic => "globalDynamic" | .localDynamic => "localDynamic"
    | .initialExec => "initialExec" | .localExec => "localExec"

instance : JsonEnum MemOrder where
  all := [.relaxed, .consume, .acquire, .release, .acqRel, .seqCst]
  name
    | .relaxed => "relaxed" | .consume => "consume" | .acquire => "acquire"
    | .release => "release" | .acqRel => "acqRel" | .seqCst => "seqCst"

instance : JsonEnum AsmReg where
  all := AsmReg.all
  name
    | .r => "r" | .q => "q" | .a => "a" | .b => "b" | .c => "c" | .d => "d"
    | .S => "S" | .D => "D" | .x => "x"

instance : JsonEnum AsmOutputMode where
  all := [.write, .readWrite]
  name | .write => "write" | .readWrite => "readWrite"

/-! ## Encoding

The encoder writes the text directly (building no `Json` value), into the
`out` buffer of its state. Type table entries are written into their own
buffer, `types`, as they are interned; the document is assembled at the
end. -/

/-- The JSON form of an embedder builtin: `{"name":S,"params":[P...],
"result":R}`, then `"variadic":true` for a variadic one, where a parameter
is `"scalar"`, `"common"` or `{"type":S}` with the type's C spelling
(`BuiltinType.spelling`), and the result `"common"` or `{"type":S}`. -/
def builtinToJson (d : BuiltinDecl) : Json :=
  let ty (t : BuiltinType) := Json.obj #[("type", .str t.spelling)]
  .obj (#[("name", .str d.name),
    ("params", .arr (d.params.map fun
      | .scalar => .str "scalar" | .common => .str "common" | .typed t => ty t)),
    ("result", match d.result with | .common => .str "common" | .typed t => ty t)] ++
    (if d.variadic then #[("variadic", .bool true)] else #[]))

/-- The first key of `fs` that an earlier member already has, if any: every
member counts, known or not, and no value is looked at. Quadratic for the
small objects of the encoding, through a hash set for large ones, so that
no input makes the check slow. -/
def repeatedKey? (fs : Array (String × Json)) : Option String := Id.run do
  if fs.size ≤ 16 then
    for h : i in [0:fs.size] do
      let k := fs[i].1
      if (fs.extract 0 i).any (·.1 == k) then return some k
    return none
  let mut seen : Std.HashSet String := {}
  for (k, _) in fs do
    if seen.contains k then return some k
    seen := seen.insert k
  return none

/-- Read the JSON form of an embedder builtin (`builtinToJson`). With
`ignoreUnknown`, as in an AST document (docs/AST.md, *Versioning*), members
other than those of the form are ignored; otherwise, as in an environment
(docs/INTERFACE.md), they are refused. -/
def builtinOfJson (j : Json) (ignoreUnknown : Bool := false) : Except String BuiltinDecl := do
  let .obj fs := j | throw "a builtin must be a JSON object"
  let known := ["name", "params", "result", "variadic"]
  if let some k := repeatedKey? fs then throw s!"duplicate member '{k}' in a builtin"
  unless ignoreUnknown do
    for (k, _) in fs do
      unless known.contains k do throw s!"unknown member '{k}' in a builtin"
  let some (.str name) := j.get? "name" | throw "member 'name' of a builtin must be a string"
  let ty (what : String) (v : Json) : Except String BuiltinType := do
    let typeStr? : Option String := match v with
      | .obj #[("type", .str s)] => some s
      | .obj ms =>
        -- `{"type":S}`, with other members only when they are ignored, and
        -- no key twice.
        if ignoreUnknown && (repeatedKey? ms).isNone then
          match ms.find? (·.1 == "type") with
          | some (_, .str s) => some s
          | _ => none
        else none
      | _ => none
    match typeStr? with
    | some s =>
      match BuiltinType.parse? s with
      | some t => pure t
      | none => throw s!"the {what} of the builtin '{name}' has the type '{s}', which is not a builtin type"
    | none => throw s!"the {what} of the builtin '{name}' must be \"scalar\", \"common\" or \{\"type\":S}"
  let some (.arr ps) := j.get? "params" | throw "member 'params' of a builtin must be an array"
  let params ← ps.mapM fun
    | .str "scalar" => pure BuiltinParam.scalar
    | .str "common" => pure .common
    | v => do return BuiltinParam.typed (← ty "parameter" v)
  let result ← match j.get? "result" with
    | some (.str "common") => pure BuiltinResult.common
    | some v => do pure (BuiltinResult.typed (← ty "result" v))
    | none => throw s!"missing member 'result' in the builtin '{name}'"
  let variadic ← match j.get? "variadic" with
    | some (.bool b) => pure b
    | some _ => throw s!"member 'variadic' of the builtin '{name}' must be a boolean"
    | none => pure false
  return { name, params, result, variadic }

/-- An integer: a number when its magnitude is at most `maxSafe`, otherwise
a decimal string. -/
def encInt (v : Int) : Json := if v.natAbs ≤ maxSafe then .num v else .str (toString v)

/-- The qualifiers of a type. -/
def encQuals (q : Quals) : Json :=
  .obj (#[("const", .bool q.const), ("volatile", .bool q.volatile), ("restrict", .bool q.restrict)] ++
    (if q.align == 0 then #[] else #[("align", .num q.align)]) ++
    (if q.mayAlias then #[("mayAlias", .bool true)] else #[]))

/-- The length of the chain of pointer and array types that starts at a
type, and a hash of the first levels of the type it ends at. Types with
different values differ; `EncState.typeCache` compares them first, so
that two pointer chains n deep that differ only at their ends, or in their
lengths, are told apart without walking down them in step. -/
def spineInfo : QualType → Nat × UInt64
  | .mk (.pointer a) _ _ => let i := spineInfo a; (i.1 + 1, i.2)
  | .mk (.array a _) _ _ => let i := spineInfo a; (i.1 + 1, i.2)
  | q => (0, TypeIntern.hashQ 2 q)

/-- `spineInfo q`, computed when needed (a cache lookup that finds `q`
itself needs none) and then kept: the value of a pointer's or array's
component is that of the type, one shorter (`QInfo.down`), so a walk down
a chain computes it at most once. -/
abbrev QInfo (q : QualType) := Thunk { i : Nat × UInt64 // i = spineInfo q }

/-- `spineInfo q`, computed when needed. -/
@[inline] def QInfo.of (q : QualType) : QInfo q := Thunk.mk fun _ => ⟨spineInfo q, rfl⟩

/-- The `QInfo` of the component of a pointer or array type, from the
type's. -/
@[inline] def QInfo.down {q a : QualType} (h : spineInfo q = ((spineInfo a).1 + 1, (spineInfo a).2))
    (i : QInfo q) : QInfo a :=
  Thunk.mk fun _ =>
    let v := i.get
    ⟨(v.1.1 - 1, v.1.2), by rw [v.2, h]; simp⟩

/-- A type met by the encoder, its index in the type table, and its
`spineInfo`. -/
structure CacheEntry where
  ty : QualType
  idx : Nat
  info : QInfo ty

theorem spineInfo_pointer (a : QualType) (qs : Quals) (w : Option String) :
    spineInfo (.mk (.pointer a) qs w) = ((spineInfo a).1 + 1, (spineInfo a).2) := by
  simp [spineInfo]

theorem spineInfo_array (a : QualType) (len : ArrayLen) (qs : Quals) (w : Option String) :
    spineInfo (.mk (.array a len) qs w) = ((spineInfo a).1 + 1, (spineInfo a).2) := by
  simp [spineInfo]

instance (q : QualType) : Inhabited { i : Nat × UInt64 // i = spineInfo q } := ⟨⟨_, rfl⟩⟩

instance (q : QualType) : Subsingleton { i : Nat × UInt64 // i = spineInfo q } :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by subst ha; subst hb; rfl⟩

/-- The `spineInfo` of the pointer and array types the encoder has met, by
address (`TypeMemo.key`), each with its type (which keeps the address from
being reused) and the proof of its value: every `infoStride`-th level of
the chains `infoOf` walks. -/
abbrev InfoMemo := HashMap UInt64 (Σ q : QualType, { i : Nat × UInt64 // i = spineInfo q })

instance : Inhabited (Squash InfoMemo) := ⟨Squash.mk {}⟩

/-- Whether `a` and `b` are the same type: at once when they are the same
value in memory (a memo's entry found under the key of its own address),
compared otherwise. -/
def sameQ (a b : QualType) : Bool :=
  withPtrEq a b (fun _ => TypeIntern.typeEq a b) (fun h => h ▸ TypeIntern.typeEq_refl _)

theorem sameQ_eq {a b : QualType} (h : sameQ a b = true) : a = b := by
  simp only [sameQ, withPtrEq] at h
  exact TypeIntern.typeEq_iff.1 h

/-- How far apart the levels of a chain `infoOf` records are. -/
def infoStride : Nat := 8

/-- Whether `q` starts a chain of at least `n` pointer and array types: at
most `n` steps, so that a short chain over a wide function type is told
apart without hashing the function type (`spineInfo`'s end). -/
def chainAtLeast : Nat → QualType → Bool
  | 0, _ => true
  | n + 1, .mk (.pointer a) _ _ | n + 1, .mk (.array a _) _ _ => chainAtLeast n a
  | _ + 1, _ => false

/-- `spineInfo q`, through the memo `M`, which it does not change (so that
`M` may be shared): walking down `q` to the first type recorded. -/
partial def infoPeek (M : InfoMemo) (q : QualType) : { i : Nat × UInt64 // i = spineInfo q } :=
  match q with
  | .mk (.pointer a) qs w => peekStep (.mk (.pointer a) qs w) a (spineInfo_pointer a qs w)
  | .mk (.array a len) qs w => peekStep (.mk (.array a len) qs w) a (spineInfo_array a len qs w)
  | q => ⟨spineInfo q, rfl⟩
where
  peekStep (q a : QualType) (h : spineInfo q = ((spineInfo a).1 + 1, (spineInfo a).2)) :
      { i : Nat × UInt64 // i = spineInfo q } :=
    withPtrAddr q (fun u =>
      match M[TypeMemo.key u]? with
      | some ⟨e, i⟩ => if hs : sameQ e q then ⟨i.1, by rw [i.2, sameQ_eq hs]⟩ else ⟨spineInfo q, rfl⟩
      | none =>
        let ia := infoPeek M a
        ⟨(ia.1.1 + 1, ia.1.2), by rw [h, ia.2]⟩)
      (fun _ _ => Subsingleton.elim _ _)

mutual
/-- `spineInfo q`, through the memo `M`, and the memo with `q` and the
pointer and array types below it recorded (every `infoStride`-th level):
a chain met again, or one below a type met before (the pointee of a
typedef of a pointer type met before it, issue #259), costs at most
`infoStride` lookups, and each pointer or array type is walked down once. -/
partial def infoOf (M : InfoMemo) (q : QualType) (asked : Bool := false) :
    Squash InfoMemo × { i : Nat × UInt64 // i = spineInfo q } :=
  match hq : q.ty with
  | .pointer a => infoStep M q a asked (by
      obtain ⟨t, qs, w⟩ := q; cases hq; exact spineInfo_pointer a qs w)
  | .array a len => infoStep M q a asked (by
      obtain ⟨t, qs, w⟩ := q; cases hq; exact spineInfo_array a len qs w)
  | _ => (Squash.mk M, ⟨spineInfo q, rfl⟩)

/-- `infoOf` of a pointer or array type `q` whose component is `a`. -/
partial def infoStep (M : InfoMemo) (q a : QualType) (asked : Bool)
    (h : spineInfo q = ((spineInfo a).1 + 1, (spineInfo a).2)) :
    Squash InfoMemo × { i : Nat × UInt64 // i = spineInfo q } :=
  withPtrAddr q (fun u =>
    let k := TypeMemo.key u
    match M[k]? with
    | some ⟨e, i⟩ =>
      if hs : sameQ e q then (Squash.mk M, ⟨i.1, by rw [i.2, sameQ_eq hs]⟩)
      else (Squash.mk M, ⟨spineInfo q, rfl⟩)
    | none =>
      let (M', ia) := infoOf M a
      let v : { i : Nat × UInt64 // i = spineInfo q } := ⟨(ia.1.1 + 1, ia.1.2), by rw [h, ia.2]⟩
      -- Only every `infoStride`-th level is recorded, and the type asked
      -- for (`asked`, when its chain is that long): a lookup below one
      -- walks down at most `infoStride - 1` levels to the next.
      if v.1.1 % infoStride == 0 || asked && v.1.1 ≥ infoStride then
        (Squash.lift M' fun M'' => Squash.mk (M''.insert k ⟨q, v⟩), v)
      else (M', v))
    (fun _ _ => Subsingleton.elim _ _)
end

open TypeMemo (EqMemo EqRes) in
/-- Type equality: at once when `a` and `b` are the same value in memory;
otherwise their `spineInfo`s are compared, and then the types
structurally (`TypeMemo.eqQM`, through the encoder's memo of the pairs of
types it has found equal, `EncState.eqMemo`: two equal types built
separately, in different blocks, from the same chain of typedefs of
function types, are trees exponentially larger than their nodes, and each
typedef of a block's chain is compared with the one of the block before). -/
def infoEq (M : Squash EqMemo) (a b : QualType) (ai : QInfo a) (bi : QInfo b) : EqRes a b :=
  TypeMemo.ptrFirst M a b fun _ =>
    if h : ai.get.1 = bi.get.1 then TypeMemo.eqQM M a b
    else TypeMemo.EqRes.no M (by intro he; subst he; exact h (by rw [ai.get.2, bi.get.2]))

/-- Whether `t` is a pointer, array or atomic type: one component, so
nothing below it is shared twice within it. -/
@[inline] def onSpine : CType → Bool
  | .pointer _ | .array .. | .atomic .. => true
  | _ => false

open TypeMemo (EqMemo EqRes) in
/-- Equality of the components `x` and `y` of two pointer or array types:
`infoEq` (with their `spineInfo`s, built by `xi` and `yi` only then) when
they are pointer, array or atomic types themselves (whose chains may be
long), `TypeMemo.eqQM` (after the pointer-equality shortcut)
otherwise. -/
@[inline] def kidEq (M : Squash EqMemo) (x y : QualType) (xi : Unit → QInfo x) (yi : Unit → QInfo y) :
    EqRes x y :=
  if onSpine x.ty then infoEq M x y (xi ()) (yi ())
  else TypeMemo.ptrFirst M x y fun _ => TypeMemo.eqQM M x y

open TypeMemo (EqMemo EqRes) in
/-- Type equality, one level of a pointer or array type compared before
the components (`kidEq`): two types that are not the same value in memory
but share their components (the type of each object declared with a
typedef of a pointer type, say) are then equal at once, whatever their
depth. `bi` is `b`'s `spineInfo`, if known. -/
def stepEq (M : Squash EqMemo) : (a b : QualType) → QInfo a → Option (QInfo b) → EqRes a b
  | .mk (.pointer x) qa wa, .mk (.pointer y) qb wb, ai, bi =>
    if h : qa = qb ∧ wa = wb then
      (kidEq M x y (fun _ => ai.down (spineInfo_pointer x qa wa))
        (fun _ => match bi with
          | some bi => bi.down (spineInfo_pointer y qb wb)
          | none => .of y)).map (by simp [h])
    else TypeMemo.EqRes.no M (by intro he; simp only [QualType.mk.injEq] at he; exact h ⟨he.2.1, he.2.2⟩)
  | .mk (.array x lx) qa wa, .mk (.array y ly) qb wb, ai, bi =>
    if h : lx = ly ∧ qa = qb ∧ wa = wb then
      (kidEq M x y (fun _ => ai.down (spineInfo_array x lx qa wa))
        (fun _ => match bi with
          | some bi => bi.down (spineInfo_array y ly qb wb)
          | none => .of y)).map (by simp [h])
    else TypeMemo.EqRes.no M (by
      intro he; simp only [QualType.mk.injEq, CType.array.injEq] at he
      exact h ⟨he.1.2, he.2.1, he.2.2⟩)
  | a, b, _, _ => TypeMemo.eqQM M a b

open TypeMemo (EqMemo EqRes) in
/-- Whether a cache entry is the type `q` (`stepEq`, after the
pointer-equality shortcut). -/
def CacheEntry.is (M : Squash EqMemo) (e : CacheEntry) (q : QualType) (qi : Option (QInfo q)) :
    EqRes e.ty q :=
  TypeMemo.ptrFirst M e.ty q fun _ => stepEq M e.ty q e.info qi

/-- The index of the first of `es` that is the type `q` (`CacheEntry.is`),
if any, and the memo, passed on from one comparison to the next. -/
def findEntry (M : Squash TypeMemo.EqMemo) (q : QualType) (qi : Option (QInfo q)) :
    List CacheEntry → Option Nat × Squash TypeMemo.EqMemo
  | [] => (none, M)
  | e :: es =>
    let r := e.is M q qi
    if r.1.1 then (some e.idx, r.1.2) else findEntry r.1.2 q qi es

/-- A `packedKey`. Its hash mixes its bits: the fields of a key are laid
out in bit ranges, which `Nat`'s identity hash (folded by `HashMap` into
the low bits) would let cancel out (an array whose length is 16 times its
element's index). -/
def PackedKey := Nat

instance : BEq PackedKey := inferInstanceAs (BEq Nat)
instance : Hashable PackedKey where
  hash (k : Nat) := mixHash (UInt64.ofNat (k % 268435456)) (UInt64.ofNat (k >>> 28))

/-- Parameter lists of function types and their lengths, by key (their
address: one list per key). -/
def ArityMemo :=
  { M : HashMap UInt64 (List QualType × Nat) // ∀ (k : UInt64) (e : List QualType × Nat),
      M[k]? = some e → e.2 = e.1.length }

def ArityMemo.empty : ArityMemo := ⟨{}, fun k e he => by simp at he⟩

instance : Inhabited (Squash ArityMemo) := ⟨Squash.mk .empty⟩

instance (ps : List QualType) : Subsingleton { n : Nat // n = ps.length } :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by subst ha; subst hb; rfl⟩

/-- Whether two parameter lists are the same value in memory, with the
structural comparison the proof needs as the fallback (not taken: an
entry is found under the key of its own address, and the memo keeps it
alive). -/
def sameList (a b : List QualType) : Bool :=
  withPtrEq a b (fun _ => TypeIntern.listEq TypeIntern.typeEq a b)
    (fun h => h ▸ TypeIntern.listEq_refl _ TypeIntern.typeEq_refl a)

theorem sameList_eq {a b : List QualType} (h : sameList a b = true) : a = b := by
  simp only [sameList, withPtrEq] at h
  exact TypeIntern.listEq_eq (fun _ _ h => TypeIntern.typeEq_iff.1 h) h

/-- The length of `ps`, through the memo `S` where it has `ps` (without
adding to it): counted once per list in memory (`ArityMemo.record`), so
that a typedef of a function type with many parameters, which the types
written with it share, is not counted again at each lookup (issue #245). -/
def arityOf (S : Squash ArityMemo) (ps : List QualType) : Nat :=
  (Squash.lift S fun M => withPtrAddr ps (fun u =>
    match h : M.1[TypeMemo.key u]? with
    | some e =>
      if hs : sameList e.1 ps then (⟨e.2, by rw [M.2 _ e h, sameList_eq hs]⟩ : { n // n = ps.length })
      else ⟨ps.length, rfl⟩
    | none => ⟨ps.length, rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)).1

/-- Record the length of `ps` in the memo `S`. -/
def ArityMemo.record (S : Squash ArityMemo) (ps : List QualType) : Squash ArityMemo :=
  Squash.lift S fun M => withPtrAddr ps (fun u =>
    let k := TypeMemo.key u
    if M.1.contains k then Squash.mk M
    else Squash.mk ⟨M.1.insert k (ps, ps.length), fun k' x hx => by
      simp only [Std.HashMap.getElem?_insert] at hx
      split at hx
      next => simp only [Option.some.injEq] at hx; rw [← hx]
      next => exact M.2 k' x hx⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-- The part of `EncState` that is not written for every piece of text:
the type table, the caches and the files. Apart, so that appending text
(`raw`) rebuilds a state of four fields rather than of all of them. -/
structure EncCold where
  /-- The type table entries written so far, separated by commas. -/
  types : String := ""
  ntypes : Nat := 0
  /-- The index of every type in the table, by its entry: the entry of a
  type names its components by index, so two types have the same entry
  exactly when they are equal. Only the types without a `packedKey` are
  here. -/
  entryIds : HashMap String Nat := {}
  /-- The index of every type in the table that has a `packedKey`, by it:
  a scalar standing for the entry, so that the common types (pointers and
  arrays) cost no string to look up and keep none. -/
  packedIds : HashMap PackedKey Nat := {}
  /-- Types already met, with their index, by `cacheHash` (most recent
  first, at most `typeCacheCap` per hash), compared with `CacheEntry.is`,
  so that a type shared by many others is written once without walking it
  again. A type is looked up at every level, but the pointer and array
  types below the one asked for are not added (see `lookupIdx`). -/
  typeCache : HashMap Nat (List CacheEntry) := {}
  /-- The pointer and array types asked for, and every `infoStride`-th
  level of the chains below them, with their index, by `spineKey` (most
  recent first, at most `typeCacheCap` per key), looked up after
  `typeCache` (see `lookupIdx`, issue #259). Its key has the chain's
  length, so the levels of one chain do not share an entry. -/
  spineCache : HashMap Nat (List CacheEntry) := {}
  /-- The `spineInfo`s of the pointer and array types met (`infoOf`). -/
  infos : Squash InfoMemo := default
  /-- The pairs of types the cache's comparisons have found equal
  (`TypeMemo.eqQM`), kept from one comparison to the next. -/
  eqMemo : Squash TypeMemo.EqMemo := Squash.mk TypeMemo.EqMemo.empty
  /-- The lengths of the parameter lists of the function types in the
  table (`ArityMemo.record`), for `cacheHash` (`arityOf`). -/
  arities : Squash ArityMemo := Squash.mk .empty
  files : Array String := #[]
  fileIds : HashMap String Nat := {}
  /-- The file of the last position written, and its index. -/
  lastFile : Option (String × Nat) := none
  /-- The first floating constant met whose format is not its type's,
  which the decoder would read back in the type's format. -/
  badFloat : Option String := none
  /-- The first integer kind met of a width no `bits` kind has
  (`IntKind.bitsWidthOK`), which the decoder refuses (`decIntKind`). -/
  badWidth : Option String := none
  /-- The `long double` format of the program's target (`ldFormatOf`),
  in which the decoder reads a `long double` constant. -/
  ldFormat : FloatFormat := .binary64
  /-- Whether to keep `entries`. -/
  recordEntries : Bool := false
  /-- With `recordEntries`, each type added to the table since `entries`
  was last emptied, in the order of its index, with its components'
  indices (a pointer's pointee, an array's element, an atomic type's base
  as `QualType.ofType`, a function type's result and parameters): the
  freeze of `include_c` (`LeanCFrontendEmbed`) builds one literal per entry
  from them. -/
  entries : Array (QualType × Array Nat) := #[]

structure EncState where
  /-- The text written so far. -/
  out : String := ""
  /-- How many arrays and objects are open where the text is written, in
  the document (the top-level object is open; a type table entry is
  written inside the `types` array), and the most so far: every bracket is
  written by `kindObj`, `openObj`, `close`, `wArr` or `wPos`, which keep
  them, so that `encodeChecked` need not scan the text (`textDepth`). -/
  depth : Nat := 1
  deepest : Nat := 2
  cold : EncCold := {}

/-! Reading the fields of `EncCold` from the state. -/

@[inline] def EncState.types (st : EncState) := st.cold.types
@[inline] def EncState.ntypes (st : EncState) := st.cold.ntypes
@[inline] def EncState.entryIds (st : EncState) := st.cold.entryIds
@[inline] def EncState.packedIds (st : EncState) := st.cold.packedIds
@[inline] def EncState.typeCache (st : EncState) := st.cold.typeCache
@[inline] def EncState.spineCache (st : EncState) := st.cold.spineCache
@[inline] def EncState.infos (st : EncState) := st.cold.infos
@[inline] def EncState.eqMemo (st : EncState) := st.cold.eqMemo
@[inline] def EncState.arities (st : EncState) := st.cold.arities
@[inline] def EncState.files (st : EncState) := st.cold.files
@[inline] def EncState.fileIds (st : EncState) := st.cold.fileIds
@[inline] def EncState.lastFile (st : EncState) := st.cold.lastFile
@[inline] def EncState.badFloat (st : EncState) := st.cold.badFloat
@[inline] def EncState.badWidth (st : EncState) := st.cold.badWidth
@[inline] def EncState.ldFormat (st : EncState) := st.cold.ldFormat
@[inline] def EncState.recordEntries (st : EncState) := st.cold.recordEntries
@[inline] def EncState.entries (st : EncState) := st.cold.entries

abbrev EncM := StateM EncState

/-- Apply `f` to the output buffer. The buffer is first taken out of the
state, so that `f` holds the only reference to it and appends in place.
(Computing `f st.out` inside one `modify` can copy the whole buffer: the
compiler may evaluate it while the old state still refers to it.) -/
@[inline] def emit (f : String → String) : EncM Unit := do
  let out ← modifyGet fun st => (st.out, { st with out := "" })
  modify fun st => { st with out := f out }

/-- Append text. Every key and constructor name the encoder writes is a
plain identifier, so it is written as it is. -/
@[inline] def raw (s : String) : EncM Unit := emit (· ++ s)

/-- An array or object opens (see `EncState.depth`). -/
@[inline] def opened : EncM Unit :=
  modify fun st => let d := st.depth + 1; { st with depth := d, deepest := max st.deepest d }
/-- An array or object closes. -/
@[inline] def closed : EncM Unit := modify fun st => { st with depth := st.depth - 1 }

/-- Start an object with the member `kind`. -/
@[inline] def kindObj (k : String) : EncM Unit := do opened; raw "{\"kind\":\""; raw k; raw "\""
/-- Start an object with the key `k`. -/
@[inline] def openObj (k : String) : EncM Unit := do opened; raw "{\""; raw k; raw "\":"
/-- A key after the first. -/
@[inline] def key (k : String) : EncM Unit := do raw ",\""; raw k; raw "\":"
@[inline] def close : EncM Unit := do closed; raw "}"
/-- An object with only the member `kind`. -/
@[inline] def kindOnly (k : String) : EncM Unit := do kindObj k; close

def wStr (s : String) : EncM Unit := emit (Json.renderString · s)
def wBool (b : Bool) : EncM Unit := raw (if b then "true" else "false")
def wNull : EncM Unit := raw "null"
/-- An integer, as `encInt`. -/
def wInt (v : Int) : EncM Unit := emit fun out =>
  if v.natAbs ≤ maxSafe then Json.pushInt out v else (Json.pushInt (out.push '"') v).push '"' 
def wNat (n : Nat) : EncM Unit := wInt n
/-- A bit pattern: `0x` and at least `digits` lowercase hexadecimal
digits. -/
def wHex (digits : Nat) (n : Nat) : EncM Unit :=
  let h := Nat.toDigits 16 n
  raw ("\"0x" ++ String.ofList (List.replicate (digits - h.length) '0' ++ h) ++ "\"")
def wEnum [JsonEnum α] (a : α) : EncM Unit := do raw "\""; raw (JsonEnum.name a); raw "\""
/-- An integer kind, by name, then, for GCC's type of a bit-field width
(`IntKind.bits`), whose name is its carrier's (which has its signedness),
the member `w` with the width: the value of the previous key, so that the
caller writes the key of the kind first. -/
def wIntKind (w : String) (k : IntKind) : EncM Unit := do
  wEnum k
  if let .bits _ n := k then
    key w; wNat n
    unless IntKind.bitsWidthOK n do
      modify fun st => if st.badWidth.isSome then st else
        { st with cold.badWidth := some s!"an integer kind of {n} bits (as \"{JsonEnum.name k}\", member \"{w}\"), a width no bit-field type has" }
/-- The width of a `bits` kind in `t` that no bit-field type has
(`IntKind.bitsWidthOK`), whose spelling `BuiltinType.parse?` refuses. -/
def builtinTypeBadWidth? : BuiltinType → Option Nat
  | .int (.bits _ n) => if IntKind.bitsWidthOK n then none else some n
  | .pointer p _ => builtinTypeBadWidth? p
  | _ => none

/-- `builtinTypeBadWidth?`, of the signature of the embedder builtin `d`. -/
def builtinBadWidth? (d : BuiltinDecl) : Option Nat :=
  let tys := d.params.filterMap (fun | .typed t => some t | _ => none) ++
    (match d.result with | .typed t => #[t] | .common => #[])
  tys.findSome? builtinTypeBadWidth?

/-- `wIntKind`'s check, of the signatures of the embedder builtins `ds`
(`builtinToJson`): a `bits` kind of a width no bit-field type has spells a
type the decoder refuses. -/
def noteBuiltinWidths (ds : Array BuiltinDecl) : EncM Unit := do
  for d in ds do
    if let some n := builtinBadWidth? d then
      modify fun st => if st.badWidth.isSome then st else
        { st with cold.badWidth := some s!"an integer kind of {n} bits (in the signature of the builtin '{d.name}'), a width no bit-field type has" }

def wOpt (f : α → EncM Unit) : Option α → EncM Unit | some a => f a | none => wNull
def wStrOpt : Option String → EncM Unit := wOpt wStr

@[specialize] def wArr (xs : Array α) (f : α → EncM Unit) : EncM Unit := do
  opened; raw "["
  for h : i in [0:xs.size] do
    if i > 0 then raw ","
    f xs[i]
  closed; raw "]"

def wQuals (q : Quals) : EncM Unit := do
  openObj "const"; wBool q.const; key "volatile"; wBool q.volatile
  key "restrict"; wBool q.restrict
  if q.align != 0 then key "align"; wNat q.align
  if q.mayAlias then key "mayAlias"; wBool true
  close

/-- The index of file `f`, adding it when it is new. -/
def fileId (f : String) : EncM Nat := do
  match ← modifyGet fun st => (st.fileIds.get? f, st) with
  | some i => modify fun st => { st with cold.lastFile := some (f, i) }; return i
  | none =>
    let (files, ids) ← modifyGet fun st => ((st.files, st.fileIds), { st with cold.files := #[], cold.fileIds := {} })
    let i := files.size
    let files := files.push f
    let ids := ids.insert f i
    modify fun st => { st with cold.files := files, cold.fileIds := ids, cold.lastFile := some (f, i) }
    return i

-- The state is only ever read inside `modifyGet`, never with `get`: a
-- `get` would share it, and the next append to `out` would then copy the
-- whole buffer. For the same reason, a growing component is taken out of
-- the state before it is extended.
def wPos (p : SrcPos) : EncM Unit := do
  -- Consecutive positions are usually in the same file.
  let last ← modifyGet fun st => (match st.lastFile with
    | some (f, i) => if f == p.file then some i else none
    | none => none, st)
  let id ← match last with
    | some i => pure i
    | none => fileId p.file
  opened; raw "["; wNat id; raw ","; wNat p.line; raw ","; wNat p.col; raw ","; wNat p.offset
  closed; raw "]"

/-- A range: `[start, stop]`, two positions. -/
def wRange (r : SrcRange) : EncM Unit := do
  opened; raw "["; wPos r.start; raw ","; wPos r.stop; closed; raw "]"

/-- Run `m` with an empty output buffer; return what it wrote, a type
table entry (so at the depth of the `types` array). -/
def capture (m : EncM Unit) : EncM String := do
  let (saved, depth) ← modifyGet fun st => ((st.out, st.depth), { st with out := "", depth := 2 })
  m
  modifyGet fun st => (st.out, { st with out := saved, depth })

/-- How many types `EncState.typeCache` keeps per hash: types that agree
in their first levels (`int (****)[N]` for many `N`) cost a bounded number
of comparisons each. -/
def typeCacheCap : Nat := 8

/-- `h` mixed with the qualifiers and array lengths of the chain of pointer
and array types that starts at `t`, at most `n` levels of it (a bounded
amount of work). -/
def spinePrefixHash (t : QualType) (n : Nat) (h : UInt64) : UInt64 :=
  match n, t with
  | n + 1, .mk (.pointer a) q _ => spinePrefixHash a n (mixHash (mixHash h 23) (hash q))
  | n + 1, .mk (.array a len) q _ => spinePrefixHash a n (mixHash (mixHash h (hash len)) (hash q))
  | _, _ => h

/-- `TypeIntern.hashQ`, with the number of parameters of each function
type through the memo `S` (`arityOf`): the hash of a type with a wide
function type in its first levels takes bounded time once the function
type is in the table, and keeps their number (types that differ only in
it are not all put in one entry of the cache, issue #245). -/
def hashQA (S : Squash ArityMemo) : Nat → QualType → UInt64
  | 0, _ => 7
  | d + 1, .mk t q w =>
    let ht : UInt64 := match t with
      | .void => 11
      | .int k => mixHash 13 (hash k)
      | .enum i => mixHash 17 (hash i)
      | .float k => mixHash 19 (hash k)
      | .complex k => mixHash 47 (hash k)
      | .pointer a => mixHash 23 (hashQA S d a)
      | .array a n => mixHash 29 (mixHash (hashQA S d a) (hash n))
      | .function (.mk r ps v p) =>
        let hp := (ps.take TypeIntern.hashParams).foldl (fun h a => mixHash h (hashQA S d a))
          (hash (arityOf S ps))
        mixHash 31 (mixHash (hashQA S d r) (mixHash hp (mixHash (hash v) (hash p))))
      | .composite i => mixHash 37 (hash i)
      | .nullptr => 41
      | .atomic b s a => mixHash 43 (mixHash (hashQA S d (.ofType b)) (mixHash (hash s) (hash a)))
    mixHash ht (mixHash (hash q) (hash w))

/-- The key of a type in `EncState.typeCache`, as a scalar `Nat`: a hash
of its first three levels (`TypeIntern.hashQ`) and of the qualifiers and
array lengths of its first 12 levels of pointer and array types
(`spinePrefixHash`; `int (****)[N]` for many `N` then have different
keys): a bounded amount of work whatever the type's depth. -/
@[inline] def cacheHash (S : Squash ArityMemo) (q : QualType) : Nat :=
  (spinePrefixHash q 12 (hashQA S 3 q) >>> 2).toNat

mutual
/-- `n` minus the number of nodes of the tree of a type (counted with
repetition), or `0` when it has `n` or more: a bounded amount of work,
allocating nothing. -/
def fuelC : CType → Nat → Nat
  | _, 0 => 0
  | .pointer p, n + 1 | .array p _, n + 1 => fuelQ p n
  | .atomic b _ _, n + 1 => fuelC b n
  | .function (.mk r ps _ _), n + 1 => fuelL ps (fuelQ r n)
  | _, n + 1 => n
termination_by structural t => t
def fuelQ : QualType → Nat → Nat
  | .mk t _ _, n => fuelC t n
termination_by structural q => q
def fuelL : List QualType → Nat → Nat
  | _, 0 => 0
  | [], n => n
  | p :: ps, n => fuelL ps (fuelQ p n)
termination_by structural l => l
end

/-- Whether `q` is small: a type without components, a pointer or array
type whose component has none, or a type of at most 8 nodes (`fuelC`):
most of the types looked up, which are compared directly
(`TypeIntern.typeEq`, at most as many steps), without the memo. -/
@[inline] def shallowType (q : QualType) : Bool :=
  match q.ty with
  | .pointer p | .array p _ => TypeMemo.isLeaf p.ty || fuelC q.ty 9 != 0
  | .function _ => fuelC q.ty 9 != 0
  | t => TypeMemo.isLeaf t || fuelC t 9 != 0

/-- The index of `q` in `EncState.typeCache`, if it is there. -/
def cacheFind (h : Nat) (q : QualType) (qi : Option (QInfo q)) (shallow := shallowType q) :
    EncM (Option Nat) := do
  if shallow then
    return ← modifyGet fun st => (((st.typeCache.getD h []).find? fun e =>
      withPtrEq e.ty q (fun _ => TypeIntern.typeEq e.ty q)
        (fun h => h ▸ TypeIntern.typeEq_refl _)).map (·.idx), st)
  -- Otherwise through the memo (`findEntry`), unless there is no entry.
  let (es, M?) ← modifyGet fun st =>
    match st.typeCache.getD h [] with
    | [] => (([], none), st)
    | es => ((es, some st.eqMemo), { st with cold.eqMemo := Squash.mk TypeMemo.EqMemo.empty })
  let some M := M? | return none
  let (r, M) := findEntry M q qi es
  modify fun st => { st with cold.eqMemo := M }
  return r

/-- The key of a pointer or array type in `EncState.spineCache`: its
`cacheHash` `h` and its `spineInfo`. -/
@[inline] def spineKey (h : Nat) (i : Nat × UInt64) : Nat :=
  (mixHash (mixHash (UInt64.ofNat h) (UInt64.ofNat i.1)) i.2 >>> 2).toNat

/-- The index of `q` in `EncState.spineCache`, if it is there. -/
def spineFind (k : Nat) (q : QualType) (qi : QInfo q) : EncM (Option Nat) := do
  let (es, M?) ← modifyGet fun st =>
    match st.spineCache.getD k [] with
    | [] => (([], none), st)
    | es => ((es, some st.eqMemo), { st with cold.eqMemo := Squash.mk TypeMemo.EqMemo.empty })
  let some M := M? | return none
  let (r, M) := findEntry M q (some qi) es
  modify fun st => { st with cold.eqMemo := M }
  return r

/-- Record a type in `EncState.spineCache`. -/
def spineAdd (k : Nat) (e : CacheEntry) : EncM Unit := do
  let cache ← modifyGet fun st => (st.spineCache, { st with cold.spineCache := {} })
  let l := cache.getD k []
  modify fun st => { st with cold.spineCache := cache.insert k (e :: l.take (typeCacheCap - 1)) }

/-- The `spineInfo` of `q`, through `EncState.infos` (`infoOf`). -/
def infoM (q : QualType) : EncM (QInfo q) := do
  let S ← modifyGet fun st => (st.infos, { st with cold.infos := default })
  let (S, i) := Squash.lift S fun M => infoOf M q true
  modify fun st => { st with cold.infos := S }
  return Thunk.pure i

/-- Whether `t` is a pointer or array type (the types `spineInfo` walks
down). -/
@[inline] def onChain : CType → Bool
  | .pointer _ | .array .. => true
  | _ => false

/-- Record a type in `EncState.typeCache`. -/
def cacheAdd (h : Nat) (e : CacheEntry) : EncM Unit := do
  let cache ← modifyGet fun st => (st.typeCache, { st with cold.typeCache := {} })
  let l := cache.getD h []
  let cache := cache.insert h (e :: l.take (typeCacheCap - 1))
  modify fun st => { st with cold.typeCache := cache }

/-- Bounds for the fields of a `packedKey`. -/
def packedBound : Nat := 2 ^ 28

/-- A scalar that stands for the type table entry of a type without
alignment or typedef name whose kind is `tag` (`1` to `6`, see
`internIdx`), with qualifiers `q`, scalar field `n` and component index
`kid`, when the fields are in bounds: distinct entries have distinct keys,
and a key is below `2 ^ 62` (a scalar `Nat`). -/
@[inline] def packedKey (tag : Nat) (q : QualType) (n kid : Nat) : Option PackedKey :=
  match q with
  | .mk _ qs none =>
    if qs.align == 0 && !qs.mayAlias && n < packedBound && kid < packedBound then
      let qb := (if qs.const then 1 else 0) + (if qs.volatile then 2 else 0) + (if qs.restrict then 4 else 0)
      some (kid + packedBound * (n + packedBound * (qb + 8 * tag)))
    else none
  | _ => none

/-- Write the rest of `q`'s entry, after its kind's fields: its qualifiers
and typedef name, and close it. -/
def entryTail (q : QualType) : EncM Unit := do
  key "quals"; wQuals q.quals; key "written"; wStrOpt q.written; close

/-- Append a new entry to the type table, written by `m` (directly into
the table, at the depth of the `types` array), and return its index. -/
def addEntry (m : EncM Unit) : EncM Nat := do
  let (i, saved, types, depth) ← modifyGet fun st =>
    ((st.ntypes, st.out, st.types, st.depth), { st with out := "", cold.types := "", depth := 2 })
  modify fun st => { st with out := if i == 0 then types else types.push ',' }
  m
  modify fun st => { st with cold.types := st.out, out := "", cold.ntypes := i + 1 }
  modify fun st => { st with out := saved, depth }
  return i

/-- Record a new entry (`EncState.entries`). -/
@[inline] def noteEntry (q : QualType) (kids : Array Nat) : EncM Unit :=
  modify fun st => if st.recordEntries then { st with cold.entries := st.entries.push (q, kids) } else st

/-- The index of the entry written by `m` (the whole entry of `q`, whose
components already have their indices `kids`): `packed` is its
`packedKey`, if it has one; the entry is added when it is new. -/
def intern (q : QualType) (packed : Option PackedKey) (kids : Array Nat) (m : EncM Unit) : EncM Nat := do
  match packed with
  | some k =>
    if let some j ← modifyGet fun st => (st.packedIds.get? k, st) then return j
    let i ← addEntry (do m; entryTail q)
    let ids ← modifyGet fun st => (st.packedIds, { st with cold.packedIds := {} })
    modify fun st => { st with cold.packedIds := ids.insert k i }
    noteEntry q kids
    return i
  | none =>
    let entry ← capture (do m; entryTail q)
    if let some j ← modifyGet fun st => (st.entryIds.get? entry, st) then return j
    let (i, types, ids) ← modifyGet fun st =>
      ((st.ntypes, st.types, st.entryIds), { st with cold.types := "", cold.entryIds := {} })
    let types := if i == 0 then types ++ entry else types.push ',' ++ entry
    modify fun st => { st with cold.types := types, cold.entryIds := ids.insert entry i, cold.ntypes := i + 1 }
    noteEntry q kids
    return i

/-- The `kind` and fields of a function type with the given component
indices, as an object (the `f` of a function type's entry, and the
`fnType` of a call). -/
def wFunTypeIdx (f : FunType) (r : Nat) (ps : Array Nat) : EncM Unit := do
  openObj "ret"; wNat r; key "params"; wArr ps wNat
  key "variadic"; wBool f.variadic; key "prototyped"; wBool f.prototyped; close

/-- The fields of an array length. -/
def wArrayLen : ArrayLen → EncM Unit
  | .fixed n => do kindObj "fixed"; key "n"; wNat n; close
  | .incomplete => kindOnly "incomplete"
  | .variable b => do kindObj "variable"; key "bound"; wStr b; close
  | .unspecified => kindOnly "unspecified"

/-- The index of the pointer type `q` whose pointee has index `i`. -/
@[inline] def internPointer (q : QualType) (i : Nat) : EncM Nat :=
  intern q (packedKey 1 q 0 i) #[i] do kindObj "pointer"; key "pointee"; wNat i

/-- The index of the array type `q` of length `len` whose element has
index `i`. -/
@[inline] def internArray (q : QualType) (len : ArrayLen) (i : Nat) : EncM Nat :=
  let packed := match len with
    | .fixed n => packedKey 2 q n i
    | .incomplete => packedKey 3 q 0 i
    | .unspecified => packedKey 4 q 0 i
    | .variable _ => none
  intern q packed #[i] do kindObj "array"; key "elem"; wNat i; key "len"; wArrayLen len

/-- The first of `es` that is `q` (`sameQ`), with the proof. -/
def findSame (q : QualType) : List CacheEntry → Option { e : CacheEntry // e.ty = q }
  | [] => none
  | e :: es => if h : sameQ e.ty q then some ⟨e, sameQ_eq h⟩ else findSame q es

/-- `findEntry`, giving the entry found with the proof that it is `q`. -/
def findEntryP (M : Squash TypeMemo.EqMemo) (q : QualType) (qi : Option (QInfo q)) :
    List CacheEntry → Option { e : CacheEntry // e.ty = q } × Squash TypeMemo.EqMemo
  | [] => (none, M)
  | e :: es =>
    let r := e.is M q qi
    if h : r.1.1 then (some ⟨e, r.2.1 h⟩, r.1.2) else findEntryP r.1.2 q qi es

/-- `cacheFind`, giving the entry found with the proof that it is `q`. -/
def cacheFindP (h : Nat) (q : QualType) (qi : Option (QInfo q)) :
    EncM (Option { e : CacheEntry // e.ty = q }) := do
  if shallowType q then
    return ← modifyGet fun st => (findSame q (st.typeCache.getD h []), st)
  let (es, M?) ← modifyGet fun st =>
    match st.typeCache.getD h [] with
    | [] => (([], none), st)
    | es => ((es, some st.eqMemo), { st with cold.eqMemo := Squash.mk TypeMemo.EqMemo.empty })
  let some M := M? | return none
  let (r, M) := findEntryP M q qi es
  modify fun st => { st with cold.eqMemo := M }
  return r

/-- The `spineInfo` of `q`, read from `EncState.infos` without changing it,
when a comparison needs it. -/
@[inline] def peekInfo (S : Squash InfoMemo) (q : QualType) : QInfo q :=
  Thunk.mk fun _ => Squash.lift S fun M => infoPeek M q

/-- The index of a pointer or array type `q` asked for whose component is
written with a typedef name and in `EncState.typeCache` (a typedef of a
pointer to a typedef met before), from the component's entry, which also
gives `q`'s `spineInfo`: no lookup in `EncState.infos` or
`EncState.spineCache`. `none` otherwise (a component without a typedef
name, such as one level of a chain `__typeof__(*x)` walks down, is not
looked for: the levels of a chain agree in their first levels, so their
entries in `typeCache` share a hash and each lookup would compare them).
`q` is added to `typeCache` when `keep` holds. -/
def overCached (q : QualType) (h : Nat) (keep : Bool) : EncM (Option Nat) := do
  let S := (← get).infos
  match hq : q.ty with
  | .pointer a =>
    if a.written.isNone then return none
    let some ⟨e, he⟩ ← cacheFindP (cacheHash (← get).arities a) a (some (peekInfo S a)) | return none
    let v := (he ▸ e.info : QInfo a).get
    let qi : QInfo q := Thunk.pure ⟨(v.1.1 + 1, v.1.2), by
      obtain ⟨t, qs, w⟩ := q; cases hq; rw [spineInfo_pointer, v.2]⟩
    let j ← internPointer q e.idx
    if keep then cacheAdd h ⟨q, j, qi⟩
    return some j
  | .array a len =>
    if a.written.isNone then return none
    let some ⟨e, he⟩ ← cacheFindP (cacheHash (← get).arities a) a (some (peekInfo S a)) | return none
    let v := (he ▸ e.info : QInfo a).get
    let qi : QInfo q := Thunk.pure ⟨(v.1.1 + 1, v.1.2), by
      obtain ⟨t, qs, w⟩ := q; cases hq; rw [spineInfo_array, v.2]⟩
    let j ← internArray q len e.idx
    if keep then cacheAdd h ⟨q, j, qi⟩
    return some j
  | _ => return none

mutual
/-- The index of `q` in the type table, adding it (after its component
types) when it is new; `qi` is its `spineInfo`, if known. `q` is looked
up in `EncState.typeCache` first (which finds a type met before in a
bounded number of steps when it is the same value in memory or shares its
components, and otherwise compares the `spineInfo`s first), and added to
it when it is not there and `keep` holds. The pointer and array types below the type asked for
are not added there: a walk down a pointer chain n deep would otherwise
fill the cache with its levels, which agree with each other in their first
levels, and push out the types asked for. They are looked up, and every
`infoStride`-th level of a chain added, in `EncState.spineCache` instead,
whose key has the chain's length: so a type below one met before (the
pointee of a typedef of a pointer type met first, or `__typeof__(*x)`) is
found within `infoStride` levels, not by walking down its whole chain
again (issue #259). -/
partial def lookupIdx (q : QualType) (qi : Option (QInfo q)) (keep : Bool) : EncM Nat := do
  let h := cacheHash (← get).arities q
  -- A pointer or array type asked for that is not small: looked up in
  -- `typeCache` with its `spineInfo` read from `EncState.infos`, computed
  -- only if a comparison needs it (most finds are by address), and then
  -- computed through it (`infoM`).
  let (qi, searched) ← match qi with
    | some qi => pure (some qi, false)
    | none =>
      if !onChain q.ty || shallowType q then pure (none, false) else
      -- (Its `spineInfo` only when its component is on a chain too: the
      -- comparisons need none otherwise.)
      let S := (← get).infos
      let qi := match q.ty with
        | .pointer a | .array a _ => if onSpine a.ty then some (peekInfo S q) else none
        | _ => none
      if let some j ← cacheFind h q qi (shallow := false) then return j
      if let some j ← overCached q h keep then return j
      if chainAtLeast infoStride q then pure (some (← infoM q), true) else pure (none, true)
  -- A pointer or array type whose chain is at least `infoStride` long is
  -- looked up in `EncState.spineCache`, where the types asked for and every
  -- `infoStride`-th level of a chain walked down are added: a walk down a
  -- chain met before stops within `infoStride` levels. (A component is
  -- looked for there only, and only at those levels.)
  if let some qi := qi then
    if onChain q.ty && chainAtLeast infoStride q then
      let level := qi.get.1.1 % infoStride == 0
      let k := spineKey h qi.get.1
      if searched || level then
        if let some j ← spineFind k q qi then return j
      let j ← internIdx q qi
      if keep then cacheAdd h ⟨q, j, qi⟩
      if keep || level then spineAdd k ⟨q, j, qi⟩
      return j
  if !searched then
    if let some j ← cacheFind h q qi then return j
  let qi := qi.getD (.of q)
  let j ← internIdx q qi
  if keep then cacheAdd h ⟨q, j, qi⟩
  return j

/-- The index of a component `a` of a type, with its `spineInfo`. -/
partial def kidIdx (a : QualType) (ai : QInfo a) : EncM Nat :=
  lookupIdx a (some ai) (!onSpine a.ty)

/-- The index of `q`, its components' indices found first: a pointer,
array or atomic type is interned from its component's index
(`packedKey`). -/
partial def internIdx (q : QualType) (qi : QInfo q) : EncM Nat := do
  match q, qi with
  | .mk (.pointer a) qs w, qi =>
    let q := QualType.mk (.pointer a) qs w
    let i ← kidIdx a (qi.down (spineInfo_pointer a qs w))
    internPointer q i
  | .mk (.array a len) qs w, qi =>
    let q := QualType.mk (.array a len) qs w
    let i ← kidIdx a (qi.down (spineInfo_array a len qs w))
    internArray q len i
  -- The base type is unqualified: its entry is that of `QualType.ofType`.
  | q@(.mk (.atomic b sz al) _ _), _ =>
    let i ← kidIdx (.ofType b) (.of _)
    intern q none #[i] do kindObj "atomic"; key "base"; wNat i; key "size"; wNat sz; key "align"; wNat al
  | q@(.mk (.function f) _ _), _ =>
    -- (Its parameters counted once, for `cacheHash`.)
    modify fun st =>
      let S := st.arities
      let st := { st with cold.arities := Squash.mk .empty }
      { st with cold.arities := ArityMemo.record S f.params }
    let r ← typeIdx f.ret
    let ps ← f.params.toArray.mapM typeIdx
    intern q none (#[r] ++ ps) do kindObj "function"; key "f"; wFunTypeIdx f r ps
  | q@(.mk .void _ _), _ => intern q none #[] (kindObj "void")
  | q@(.mk (.int k) _ _), _ => intern q none #[] do
    kindObj "int"; key "k"; wIntKind "width" k
  | q@(.mk (.enum id) _ _), _ => intern q (packedKey 5 q id 0) #[] do kindObj "enum"; key "id"; wNat id
  | q@(.mk (.float k) _ _), _ => intern q none #[] do kindObj "float"; key "k"; wEnum k
  | q@(.mk (.complex k) _ _), _ => intern q none #[] do kindObj "complex"; key "k"; wEnum k
  | q@(.mk (.composite id) _ _), _ =>
    intern q (packedKey 6 q id 0) #[] do kindObj "composite"; key "id"; wNat id
  | q@(.mk .nullptr _ _), _ => intern q none #[] (kindObj "nullptr")

/-- The index of `q` in the type table, adding it (after its component
types) when it is new. -/
partial def typeIdx (q : QualType) : EncM Nat := lookupIdx q none true
end

/-- Write the index of `q` in the type table, adding it (after its
component types) when it is new. -/
def typeRef (q : QualType) : EncM Unit := do wNat (← typeIdx q)

/-- A function type, as an object (`wFunTypeIdx`), its components added to
the type table first. -/
def funType (f : FunType) : EncM Unit := do
  let r ← typeIdx f.ret
  let ps ← f.params.toArray.mapM typeIdx
  wFunTypeIdx f r ps

def wWidthKind (k : String) (w : Nat) : EncM Unit := do kindObj k; key "width"; wNat w; close

def wArithKind : ArithKind → EncM Unit
  | .signed w => wWidthKind "signed" w
  | .unsigned w => wWidthKind "unsigned" w
  | .float => kindOnly "float"
  | .double => kindOnly "double"
  | .longDouble => kindOnly "longDouble"
  | .complexFloat => kindOnly "complexFloat"
  | .complexDouble => kindOnly "complexDouble"

def wCmpKind : CmpKind → EncM Unit
  | .signed w => wWidthKind "signed" w
  | .unsigned w => wWidthKind "unsigned" w
  | .float => kindOnly "float"
  | .double => kindOnly "double"
  | .longDouble => kindOnly "longDouble"
  | .complexFloat => kindOnly "complexFloat"
  | .complexDouble => kindOnly "complexDouble"
  | .pointer => kindOnly "pointer"

def wVarRef : VarRef → EncM Unit
  | .local n => do kindObj "local"; key "name"; wStr n; close
  | .global s n => do
    kindObj "global"; key "symbol"; wStr s
    -- Optional, omitted for a reference through the entry's own name.
    if let some n := n then key "name"; wStr n
    close

def wStep : SubobjectStep → EncM Unit
  | .member c i => do kindObj "member"; key "composite"; wNat c; key "index"; wNat i; close
  | .element i => do kindObj "element"; key "index"; wNat i; close

def wPath (p : Array SubobjectStep) : EncM Unit := wArr p wStep

def wBuiltin : Builtin → EncM Unit
  | .vaStart => kindOnly "vaStart"
  | .vaEnd => kindOnly "vaEnd"
  | .vaCopy => kindOnly "vaCopy"
  | .unreachable => kindOnly "unreachable"
  | .trap => kindOnly "trap"
  | .bswap w => wWidthKind "bswap" w
  | .clz w => wWidthKind "clz" w
  | .ctz w => wWidthKind "ctz" w
  | .popcount w => wWidthKind "popcount" w
  | .fabs => kindOnly "fabs"
  | .sqrt => kindOnly "sqrt"
  | .memcpy => kindOnly "memcpy"
  | .overflow op => do kindObj "overflow"; key "op"; wEnum op; close
  | .overflowP op sg w => do
    kindObj "overflowP"; key "op"; wEnum op; key "signed"; wBool sg; key "width"; wNat w; close
  | .objectSize t dyn => do
    kindObj "objectSize"; key "type"; wNat t
    if dyn then key "dynamic"; wBool true
    close
  | .vaArgPack => kindOnly "vaArgPack"
  | .vaArgPackLen => kindOnly "vaArgPackLen"
  | .complex => kindOnly "complex"
  | .elementwise op => do kindObj "elementwise"; key "op"; wEnum op; close
  | .toIntegral op => do kindObj "toIntegral"; key "op"; wEnum op; close
  | .copysign => kindOnly "copysign"
  | .alloca a m => do
    kindObj "alloca"
    if let some a := a then key "align"; wNat a
    if let some m := m then key "max"; wNat m
    close
  | .embedder => kindOnly "embedder"

def wRMWOp : AtomicRMWOp → EncM Unit
  | .arith op k ct tc fc fe => do
    kindObj "arith"; key "op"; wEnum op; key "arithKind"; wArithKind k; key "computeType"; typeRef ct
    key "toCompute"; wEnum tc; key "fromCompute"; wEnum fc
    if fe then key "fenvAccess"; wBool true
    close
  | .nand k ct tc fc => do
    kindObj "nand"; key "arithKind"; wArithKind k; key "computeType"; typeRef ct
    key "toCompute"; wEnum tc; key "fromCompute"; wEnum fc; close
  | .ptrAdd sz sub addr => do
    kindObj "ptrAdd"; key "elemSize"; wNat sz; key "subtract"; wBool sub
    if addr then key "address"; wBool true
    close
  | .intPtrAdd sz fc => do kindObj "intPtrAdd"; key "elemSize"; wNat sz; key "fromCompute"; wEnum fc; close

def wUnits (us : Array Nat) : EncM Unit := wArr us wNat
def wStrs (ss : Array String) : EncM Unit := wArr ss wStr

def wAsmPlace : AsmPlace → EncM Unit
  | .reg cls => do kindObj "reg"; key "cls"; wEnum cls; close
  | .mem => kindOnly "mem"
  | .imm => kindOnly "imm"
  | .immNum => kindOnly "immNum"
  | .matching n => do kindObj "matching"; key "n"; wNat n; close

def wAsmConstraint (c : AsmConstraint) : EncM Unit := do
  openObj "places"; wArr c.places.toArray wAsmPlace; key "earlyClobber"; wBool c.earlyClobber; close

/-- The hexadecimal digits of bytes, two per byte, lowercase. -/
def hexBytes (bs : Array UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (bs.toList.flatMap fun b => [d (b.toNat / 16), d (b.toNat % 16)])

/-- The optional member `templateHex` of an `asm` statement or file-scope
`asm`: the template's bytes when they are not UTF-8 (`AsmInfo.bytes`),
omitted otherwise. -/
def wTemplateHex : Option (Array UInt8) → EncM Unit
  | some bs => do key "templateHex"; wStr (hexBytes bs)
  | none => pure ()

def wAsmInfo (a : AsmInfo) : EncM Unit := do
  openObj "template"; wStr a.template; key "basic"; wBool a.basic; key "volatile"; wBool a.volatile
  key "outputs"; wArr a.outputs fun o => do
    openObj "name"; wStrOpt o.name; key "mode"; wEnum o.mode; key "constraint"; wAsmConstraint o.constraint
    -- Optional, omitted when absent (#114).
    if let some w := o.written then key "written"; wStr w
    close
  key "inputs"; wArr a.inputs fun i => do
    openObj "name"; wStrOpt i.name; key "constraint"; wAsmConstraint i.constraint
    if let some w := i.written then key "written"; wStr w
    close
  key "clobbers"; wStrs a.clobbers; key "loc"; wPos a.loc
  wTemplateHex a.bytes
  -- Optional, omitted when empty.
  if !a.percentClobbers.isEmpty then key "percentClobbers"; wArr a.percentClobbers wNat
  close

/-- A pragma: `{"text":S,"loc":P}`. -/
def wPragma (p : Pragma) : EncM Unit := do
  openObj "text"; wStr p.text; key "loc"; wPos p.loc; close

/-- A floating bit pattern: 8 hexadecimal digits for binary32, 16 for
binary64, 20 for x87 extended and 32 for binary128. -/
def wFloatBits (v : FloatBits) : EncM Unit := wHex (2 * v.size) v.toNat

/-- The constructor name of a node. -/
def nodeKind : ExprNode → String
  | .var .. => "var" | .intConst .. => "intConst" | .floatConst .. => "floatConst"
  | .complexConst .. => "complexConst" | .complexPart .. => "complexPart"
  | .stringLit .. => "stringLit" | .sizeofType .. => "sizeofType"
  | .alignofType .. => "alignofType" | .vlaSizeof .. => "vlaSizeof" | .conv .. => "conv" | .unary .. => "unary"
  | .logNot .. => "logNot" | .arith .. => "arith" | .cmp .. => "cmp" | .ptrAdd .. => "ptrAdd"
  | .ptrDiff .. => "ptrDiff" | .vmPtrAdd .. => "vmPtrAdd" | .vmPtrDiff .. => "vmPtrDiff" | .logAnd .. => "logAnd" | .logOr .. => "logOr" | .cond .. => "cond"
  | .comma .. => "comma" | .deref .. => "deref" | .addrOf .. => "addrOf" | .labelAddr .. => "labelAddr"
  | .member .. => "member"
  | .bitField .. => "bitField" | .assign .. => "assign" | .compoundAssign .. => "compoundAssign"
  | .ptrCompoundAssign .. => "ptrCompoundAssign" | .intPtrAddAssign .. => "intPtrAddAssign"
  | .incDec .. => "incDec"
  | .ptrIncDec .. => "ptrIncDec" | .vmPtrCompoundAssign .. => "vmPtrCompoundAssign"
  | .vmPtrIncDec .. => "vmPtrIncDec" | .vlaBoundExpr .. => "vlaBoundExpr"
  | .call .. => "call" | .builtin .. => "builtin"
  | .vaArg .. => "vaArg" | .compoundLit .. => "compoundLit" | .stmtExpr .. => "stmtExpr"
  | .atomicLoad .. => "atomicLoad" | .atomicStore .. => "atomicStore"
  | .atomicExchange .. => "atomicExchange" | .atomicRMW .. => "atomicRMW"
  | .atomicCompareExchange .. => "atomicCompareExchange" | .atomicFence .. => "atomicFence"
  | .atomicSignalFence .. => "atomicSignalFence"

/-- The `long double` format of the target named `name`, in which the
decoder reads `long double` constants: `Target.floatFormat .longDouble`
(x87 extended on `x86_64-linux`, binary128 on `aarch64-linux`, binary64 on
`x86_64-linux-ldbl64`), binary64 for a target the frontend does not know
(whose programs the checker refuses). -/
def ldFormatOf (name : String) : FloatFormat :=
  match Target.byName? name with
  | some t => t.floatFormat .longDouble
  | none => .binary64

/-- The largest object size of the target named `name`, the largest
`ptrdiff_t` (as the elaborator bounds an object, `decl.array-too-large`);
`2 ^ 63 - 1` for a target the frontend does not know. -/
def objectMaxOf (name : String) : Nat :=
  match Target.byName? name with
  | some t => t.intMax t.ptrdiffT
  | none => 2 ^ 63 - 1

/-- Whether a floating constant's bit pattern `v` has the format the
decoder reads for type `ty` (`decFloatBits`), where `long double` has the
format `ld`. -/
def floatTagOK (ld : FloatFormat) (ty : QualType) (v : FloatBits) : Bool :=
  match ty.ty, v with
  | .float .float, .binary32 _ | .complex .float, .binary32 _ => true
  | .float .double, .binary64 _ | .complex .double, .binary64 _ => true
  -- A `long double` (whose values the checker accepts only where the
  -- frontend supports them, `Target.floatSupported`).
  | .float .longDouble, v => v.format == ld
  | _, _ => false

/-- Record a floating constant of the wrong format (`EncState.badFloat`). -/
def noteFloat (ty : QualType) (vs : List FloatBits) (loc : SrcPos) : EncM Unit := do
  if vs.all (floatTagOK (← get).ldFormat ty) then return
  modify fun st => if st.badFloat.isSome then st else
    { st with cold.badFloat := some s!"a floating constant at {loc.file}:{loc.line}:{loc.col} whose format is not that of its type" }

mutual
partial def wExpr : Expr → EncM Unit
  | .mk node ty cat loc => do
    match node with
    | .floatConst v => noteFloat ty [v] loc
    | .complexConst re im => noteFloat ty [re, im] loc
    | _ => pure ()
    kindObj (nodeKind node); key "type"; typeRef ty; key "cat"; wEnum cat; key "loc"; wPos loc
    wNode node
    close

/-- The fields of a node. -/
partial def wNode (n : ExprNode) : EncM Unit := do
  let e (k : String) (x : Expr) : EncM Unit := do key k; wExpr x
  let nat (k : String) (v : Nat) : EncM Unit := do key k; wNat v
  let bool (k : String) (v : Bool) : EncM Unit := do key k; wBool v
  -- `fenvAccess`, written only when set.
  let fenv (v : Bool) : EncM Unit := if v then bool "fenvAccess" true else pure ()
  let buffer (v : Bool) : EncM Unit := if v then bool "buffer" true else pure ()
  match n with
  | .var v => do key "v"; wVarRef v
  | .intConst v => do key "value"; wInt v
  | .floatConst b => do key "bits"; wFloatBits b
  | .complexConst re im => do key "re"; wFloatBits re; key "im"; wFloatBits im
  | .complexPart im x => do bool "imag" im; e "e" x
  | .stringLit s => do key "symbol"; wStr s
  | .sizeofType t v m | .alignofType t v m => do
    key "operand"; typeRef t; nat "value" v
    -- Written only when set.
    if m then bool "erasedVM" true
  | .vlaSizeof t x => do key "operand"; typeRef t; e "size" x
  | .conv k x c fe rp => do
    key "convKind"; wEnum k; e "e" x
    if c then bool "fromCast" true
    fenv fe
    -- Written only when not empty.
    if !rp.isEmpty then key "replaced"; wArr rp.toArray wEnum
  | .unary op k x => do key "op"; wEnum op; key "arithKind"; wArithKind k; e "e" x
  | .logNot x => e "e" x
  | .arith op k a b fe => do key "op"; wEnum op; key "arithKind"; wArithKind k; e "lhs" a; e "rhs" b; fenv fe
  | .cmp op k a b fe => do key "op"; wEnum op; key "cmpKind"; wCmpKind k; e "lhs" a; e "rhs" b; fenv fe
  | .ptrAdd p i sz sub => do e "ptr" p; e "idx" i; nat "elemSize" sz; bool "subtract" sub
  | .ptrDiff a b sz => do e "lhs" a; e "rhs" b; nat "elemSize" sz
  | .vmPtrAdd p i sz sub => do e "ptr" p; e "idx" i; e "elemSize" sz; bool "subtract" sub
  | .vmPtrDiff a b sz => do e "lhs" a; e "rhs" b; e "elemSize" sz
  | .logAnd a b | .logOr a b | .comma a b | .assign a b => do e "lhs" a; e "rhs" b
  | .cond c t f => do e "c" c; e "t" t; e "e" f
  | .deref x sb => do e "e" x; if sb then bool "subscript" true
  | .addrOf x => e "e" x
  | .labelAddr f l => do key "function"; wStr f; key "label"; wStr l
  | .member x c i | .bitField x c i => do e "e" x; nat "composite" c; nat "index" i
  | .compoundAssign op k a b ct tc fc fe => do
    key "op"; wEnum op; key "arithKind"; wArithKind k; e "lhs" a; e "rhs" b
    key "computeType"; typeRef ct; key "toCompute"; wEnum tc; key "fromCompute"; wEnum fc; fenv fe
  | .ptrCompoundAssign a i sz sub => do e "lhs" a; e "idx" i; nat "elemSize" sz; bool "subtract" sub
  | .intPtrAddAssign a p sz fc => do e "lhs" a; e "ptr" p; nat "elemSize" sz; key "fromCompute"; wEnum fc
  | .incDec pre inc a k ct fe => do
    bool "pre" pre; bool "inc" inc; e "lhs" a; key "arithKind"; wArithKind k
    key "computeType"; typeRef ct; fenv fe
  | .ptrIncDec pre inc a sz => do bool "pre" pre; bool "inc" inc; e "lhs" a; nat "elemSize" sz
  | .vmPtrCompoundAssign a i sz sub => do e "lhs" a; e "idx" i; e "elemSize" sz; bool "subtract" sub
  | .vmPtrIncDec pre inc a sz => do bool "pre" pre; bool "inc" inc; e "lhs" a; e "elemSize" sz
  | .vlaBoundExpr b x r => do key "bound"; wStr b; e "size" x; e "rest" r
  | .call f args ft g => do
    e "fn" f; key "args"; wArr args wExpr; key "fnType"; funType ft
    -- Optional, written only when true (#228).
    if g then bool "generated" true
  | .builtin b args n fe => do key "b"; wBuiltin b; key "args"; wArr args wExpr; key "name"; wStr n; fenv fe
  | .vaArg ap => e "ap" ap
  | .compoundLit n init => do key "name"; wStr n; key "init"; wArr init wInitStep
  | .stmtExpr locals body v => do
    key "locals"; wStrs locals; key "body"; wArr body wStmt; key "value"; wOpt wExpr v
  | .atomicLoad x o bf => do e "obj" x; key "order"; wEnum o; buffer bf
  | .atomicStore x v o bf | .atomicExchange x v o bf => do
    e "obj" x; e "val" v; key "order"; wEnum o; buffer bf
  | .atomicRMW op x v old o => do
    key "op"; wRMWOp op; e "obj" x; e "val" v; bool "fetchOld" old; key "order"; wEnum o
  | .atomicCompareExchange x ex d w so fo bf wb => do
    e "obj" x; e "expected" ex; e "desired" d; bool "weak" w
    key "success"; wEnum so; key "failure"; wEnum fo; buffer bf
    if wb then bool "writeBack" true
  | .atomicFence o | .atomicSignalFence o => do key "order"; wEnum o

partial def wInitStep : InitStep → EncM Unit
  | .store p v => do kindObj "store"; key "path"; wPath p; key "value"; wExpr v; close
  | .zero p => do kindObj "zero"; key "path"; wPath p; close
  | .string p us n => do
    kindObj "string"; key "path"; wPath p; key "units"; wUnits us; key "count"; wNat n; close

partial def wStmt : Stmt → EncM Unit
  | .expr e => do kindObj "expr"; key "e"; wExpr e; close
  | .init n steps => do kindObj "init"; key "name"; wStr n; key "steps"; wArr steps wInitStep; close
  | .block locals body => do kindObj "block"; key "locals"; wStrs locals; key "body"; wArr body wStmt; close
  | .ite c t e => do kindObj "ite"; key "c"; wExpr c; key "t"; wStmt t; key "e"; wStmt e; close
  | .while c b => do kindObj "while"; key "c"; wExpr c; key "body"; wStmt b; close
  | .doWhile b c => do kindObj "doWhile"; key "body"; wStmt b; key "c"; wExpr c; close
  | .for c s b i => do
    kindObj "for"; key "cond"; wOpt wExpr c; key "step"; wOpt wExpr s; key "body"; wStmt b
    -- Optional, omitted when there is no first clause.
    match i with
    | .none => pure ()
    | .expr => do key "init"; kindOnly "expr"
    | .decl objs => do key "init"; kindObj "decl"; key "objects"; wStrs objs; close
    close
  | .switch e b => do kindObj "switch"; key "e"; wExpr e; key "body"; wStmt b; close
  | .case lo hi s => do kindObj "case"; key "lo"; wInt lo; key "hi"; wInt hi; key "s"; wStmt s; close
  | .default s => do kindObj "default"; key "s"; wStmt s; close
  | .label n s => do kindObj "label"; key "name"; wStr n; key "s"; wStmt s; close
  | .goto n => do kindObj "goto"; key "name"; wStr n; close
  | .computedGoto e => do kindObj "computedGoto"; key "target"; wExpr e; close
  | .break => kindOnly "break"
  | .continue => kindOnly "continue"
  | .ret e => do kindObj "ret"; key "e"; wOpt wExpr e; close
  | .null => kindOnly "null"
  | .vlaBound b e => do kindObj "vlaBound"; key "bound"; wStr b; key "size"; wExpr e; close
  | .vlaAlloc n e al => do
    kindObj "vlaAlloc"; key "name"; wStr n; key "size"; wExpr e; key "align"; wNat al; close
  | .vlaFree ns => do kindObj "vlaFree"; key "names"; wStrs ns; close
  | .vlaExit ns j => do kindObj "vlaExit"; key "names"; wStrs ns; key "jump"; wStmt j; close
  | .vmDecl n => do kindObj "vmDecl"; key "name"; wStr n; close
  | .vmStatic n t => do kindObj "vmStatic"; key "symbol"; wStr n; key "type"; typeRef t; close
  | .asm a outs ins => do
    kindObj "asm"; key "info"; wAsmInfo a; key "outputs"; wArr outs wExpr; key "inputs"; wArr ins wExpr
    close
  | .pragma p => do kindObj "pragma"; key "directive"; wPragma p; close
end

def wBitField (b : BitFieldLayout) : EncM Unit := do
  openObj "unitOffset"; wNat b.unitOffset; key "unitSize"; wNat b.unitSize
  key "bitPos"; wNat b.bitPos; key "width"; wNat b.width; key "signed"; wBool b.signed; close

def wMember (m : Member) : EncM Unit := do
  openObj "name"; wStrOpt m.name; key "type"; typeRef m.type; key "offset"; wNat m.offset
  key "bitField"; wOpt wBitField m.bitField; key "align"; wNat m.align
  -- Optional, omitted when absent (#117).
  if let some n := m.alignas then key "alignas"; wNat n
  if let some n := m.gnuAligned then key "gnuAligned"; wNat n
  -- Optional, omitted when absent.
  if let some r := m.declRange then key "declRange"; wRange r
  close

def wComposite (c : Composite) : EncM Unit := do
  openObj "tag"; wStrOpt c.tag; key "isUnion"; wBool c.isUnion
  key "members"; wArr c.members wMember; key "size"; wNat c.size; key "align"; wNat c.align
  key "complete"; wBool c.complete; key "hasFlexibleArray"; wBool c.hasFlexibleArray
  key "packed"; wBool c.packed; key "fileScope"; wBool c.fileScope
  key "inFunction"; wBool c.inFunction
  -- Optional, omitted when absent.
  if let some r := c.defRange then key "defRange"; wRange r
  if c.transparentUnion then key "transparentUnion"; wBool true
  if c.mayAlias then key "mayAlias"; wBool true
  if !c.linkedForward.isEmpty then key "linkedForward"; wArr c.linkedForward wNat
  if !c.linkedCompatible.isEmpty then key "linkedCompatible"; wArr c.linkedCompatible wNat
  close

def wEnumInfo (e : EnumInfo) : EncM Unit := do
  openObj "tag"; wStrOpt e.tag; key "compatible"; wIntKind "compatibleWidth" e.compatible
  key "fixedUnderlying"; wBool e.fixedUnderlying
  key "enumerators"; wArr e.enumerators fun (n, v) => do openObj "name"; wStr n; key "value"; wInt v; close
  key "constantsHaveEnumType"; wBool e.constantsHaveEnumType; key "complete"; wBool e.complete
  key "fileScope"; wBool e.fileScope; key "inFunction"; wBool e.inFunction
  -- Optional, omitted when absent.
  if let some r := e.defRange then key "defRange"; wRange r
  close

def wAttrs (a : SymbolAttrs) : EncM Unit := do
  openObj "sectionName"; wStrOpt a.sectionName; key "aliasOf"; wStrOpt a.aliasOf
  key "weak"; wBool a.weak; key "visibility"; wOpt wEnum a.visibility; key "used"; wBool a.used; close

partial def wStaticInit : StaticInit → EncM Unit
  | .scalar e => do kindObj "scalar"; key "e"; wExpr e; close
  | .array es => do kindObj "array"; key "elems"; wArr es wStaticInit; close
  | .string us => do kindObj "string"; key "units"; wUnits us; close
  | .struct ms => do kindObj "struct"; key "members"; wArr ms wStaticInit; close
  | .union i init => do kindObj "union"; key "index"; wNat i; key "init"; wStaticInit init; close
  | .zero => kindOnly "zero"

def wDataItem : DataItem → EncM Unit
  | .zeros n => do kindObj "zeros"; key "n"; wNat n; close
  | .int w v => do kindObj "int"; key "width"; wNat w; key "value"; wNat v; close
  | .float32 b => do kindObj "float32"; key "bits"; wHex 8 b.toNat; close
  | .float64 b => do kindObj "float64"; key "bits"; wHex 16 b.toNat; close
  | .float80 b => do kindObj "float80"; key "bits"; wHex 20 b.toNat; close
  | .float128 b => do kindObj "float128"; key "bits"; wHex 32 b.toNat; close
  | .addr s off => do kindObj "addr"; key "symbol"; wStr s; key "offset"; wInt off; close
  | .labelAddr f l => do kindObj "labelAddr"; key "function"; wStr f; key "label"; wStr l; close

def wGlobalInit (g : GlobalInit) : EncM Unit := do
  openObj "typed"; wStaticInit g.typed; key "flat"; wArr g.flat wDataItem
  -- Optional, omitted when absent.
  if let some l := g.freeFloat then key "freeFloat"; wPos l
  if g.flexCount != 0 then key "flexCount"; wNat g.flexCount
  close

/-- A declaration's typedef names (`DeclLoc.spelling`), not the empty
one: each member is omitted when absent (`params` when empty). -/
def wSpelling (sp : Spelling) : EncM Unit := do
  let ms : Array (String × EncM Unit) :=
    (match sp.type with | some n => #[("type", wStr n)] | none => #[]) ++
    (match sp.ret with | some n => #[("ret", wStr n)] | none => #[]) ++
    (if sp.params.isEmpty then #[] else #[("params", wArr sp.params wStrOpt)])
  for h : i in [0:ms.size] do
    if i == 0 then openObj ms[i].1 else key ms[i].1
    ms[i].2
  close

/-- A declaration's provenance (`DeclLoc.provenance`), its hash omitted
when absent. -/
def wDeclProvenance (pv : DeclProvenance) : EncM Unit := do
  openObj "system"; wBool pv.system; key "origin"; wEnum pv.origin
  if let some h := pv.sha256 then key "sha256"; wStr h
  close

def wDeclLoc (d : DeclLoc) : EncM Unit := do
  openObj "loc"; wPos d.loc; key "scope"; wEnum d.scope; key "status"; wEnum d.status
  key "storage"; wEnum d.storage
  if d.implicit then key "implicit"; wBool true
  -- Optional, omitted when absent (#111).
  if let some n := d.alignas then key "alignas"; wNat n
  if let some n := d.gnuAligned then key "gnuAligned"; wNat n
  -- Optional, omitted when it has no typedef name (#193).
  if d.spelling != {} then key "spelling"; wSpelling d.spelling
  -- Optional, omitted when absent (#194).
  if let some pv := d.provenance then key "provenance"; wDeclProvenance pv
  -- Optional, omitted when absent (#117).
  if let some e := d.scopeStart then key "scopeStart"; wPos e
  if let some e := d.scopeEnd then key "scopeEnd"; wPos e
  close

def wGlobal (g : GlobalVar) : EncM Unit := do
  openObj "name"; wStr g.name; key "symbol"; wStr g.symbol; key "type"; typeRef g.type
  key "linkage"; wEnum g.linkage; key "status"; wEnum g.status
  key "threadLocal"; wBool g.threadLocal; key "tlsModel"; wOpt wEnum g.tlsModel
  key "align"; wNat g.align; key "attrs"; wAttrs g.attrs; key "init"; wOpt wGlobalInit g.init
  key "readOnly"; wBool g.readOnly; key "loc"; wPos g.loc
  -- Optional, omitted when absent.
  if let some l := g.outputLoc then key "outputLoc"; wPos l
  if !g.declLocs.isEmpty then key "declLocs"; wArr g.declLocs wDeclLoc
  if let some n := g.explicitAlign then key "explicitAlign"; wNat n
  if g.common then key "common"; wBool true
  if g.nocommon then key "nocommon"; wBool true
  if let some a := g.ownAttrs then key "ownAttrs"; wAttrs a
  if let some n := g.labelOwner then key "labelOwner"; wStr n
  close

def wLocal (v : LocalVar) : EncM Unit := do
  openObj "name"; wStr v.name; key "source"; wStr v.source; key "type"; typeRef v.type
  key "align"; wNat v.align; key "loc"; wPos v.loc
  -- Optional, omitted when absent.
  if let some n := v.explicitAlign then key "explicitAlign"; wNat n
  if let some r := v.asmRegister then key "asmRegister"; wStr r
  if v.notRegisterable then key "notRegisterable"; wBool true
  close

def wBody (b : FunctionBody) : EncM Unit := do
  openObj "params"
  wArr b.params fun p => do
    openObj "var"; wLocal p.var; key "incoming"; typeRef p.incoming
    if p.fenvAccess then key "fenvAccess"; wBool true
    -- Optional, omitted when absent (#148); `static` omitted when false.
    if let some ob := p.outerBound then
      key "outerBound"; openObj "len"; wArrayLen ob.len
      if ob.static then key "static"; wBool true
      close
    close
  key "locals"; wArr b.locals wLocal; key "knr"; wBool b.knr; key "body"; wStmt b.body; close

def wFunction (f : FunctionDecl) : EncM Unit := do
  openObj "name"; wStr f.name; key "symbol"; wStr f.symbol; key "type"; funType f.type
  key "linkage"; wEnum f.linkage; key "definition"; wEnum f.definition
  key "isInline"; wBool f.isInline; key "noreturn"; wBool f.noreturn
  key "alwaysInline"; wBool f.alwaysInline; key "noinline"; wBool f.noinline
  key "attrs"; wAttrs f.attrs; key "align"; wOpt wNat f.align; key "body"; wOpt wBody f.body
  key "loc"; wPos f.loc
  -- Optional, omitted when absent.
  if let some l := f.outputLoc then key "outputLoc"; wPos l
  if !f.declLocs.isEmpty then key "declLocs"; wArr f.declLocs wDeclLoc
  if let some a := f.ownAttrs then key "ownAttrs"; wAttrs a
  if !f.typeQuals.isNone then key "typeQuals"; wQuals f.typeQuals
  close

def wStringData (s : StringData) : EncM Unit := do
  openObj "symbol"; wStr s.symbol; key "elem"; wIntKind "elemWidth" s.elem; key "units"; wUnits s.units
  -- Optional, written only when true.
  if s.func then key "func"; wBool true
  close

/-- The encoding of a program as text (compact, with a final newline), its
`textDepth`, and the first floating constant whose format is not its type's
(`EncState.badFloat`), or else the first integer kind of a width no
`bits` kind has (`EncState.badWidth`). `caps`: the capabilities the
document declares (`capabilities`, those of the encoder, unless `p` was
decoded from a document that declares fewer, `declaredCapabilities`). -/
def encodeStringAux (p : Program) (caps : Array String := capabilities) : String × Nat × Option String :=
  let body : EncM Unit := do
    key "composites"; wArr p.composites wComposite
    key "enums"; wArr p.enums wEnumInfo
    key "globals"; wArr p.globals wGlobal
    key "functions"; wArr p.functions wFunction
    key "strings"; wArr p.strings wStringData
    key "typedefs"; wArr p.typedefs fun (n, t) => do openObj "name"; wStr n; key "type"; typeRef t; close
    -- Optional, omitted when empty (a program without file-scope asm is
    -- encoded as before the member was added).
    if !p.fileAsms.isEmpty then
      key "fileAsms"; wArr p.fileAsms fun a => do
        openObj "template"; wStr a.template; key "loc"; wPos a.loc; wTemplateHex a.bytes; close
    -- Optional too, omitted when empty.
    if !p.builtins.isEmpty then
      noteBuiltinWidths p.builtins
      key "builtins"; wArr p.builtins fun d => raw (Json.render (builtinToJson d))
    -- Optional too, omitted when empty.
    if !p.pragmas.isEmpty then key "pragmas"; wArr p.pragmas wPragma
    -- Optional too, omitted when empty: the other names of the symbols.
    if !p.sharedGlobals.isEmpty then key "sharedGlobals"; wArr p.sharedGlobals wGlobal
    if !p.sharedFunctions.isEmpty then key "sharedFunctions"; wArr p.sharedFunctions wFunction
    -- Optional too, omitted when empty: the external symbols used.
    if !p.usedExternals.isEmpty then key "usedExternals"; wArr p.usedExternals wStr
    -- Optional too, omitted when empty (#402): the order of the positions
    -- of different files, each section as `[file, offset]`.
    if !p.sections.isEmpty then
      key "sections"; wArr p.sections fun (f, o) => do
        let i ← fileId f
        opened; raw "["; wNat i; raw ","; wNat o; closed; raw "]"
    close
  let ((), st) := body.run { cold := { ldFormat := ldFormatOf p.target } }
  let head := Json.renderString
    ("{\"format\":\"" ++ formatName ++ "\",\"version\":" ++ toString formatVersion ++ capabilitiesText caps ++
      ",\"target\":")
    p.target
  let head := Json.renderTo (head ++ ",\"files\":") (.arr (st.files.map .str))
  (head ++ ",\"types\":[" ++ st.types ++ "]" ++ st.out ++ "\n", st.deepest, st.badFloat <|> st.badWidth)

/-- The encoding of a program as text, compact, with a final newline, and
its `textDepth`. -/
def encodeWithDepth (p : Program) : String × Nat :=
  let (s, d, _) := encodeStringAux p
  (s, d)

/-- The encoding of a program as text: compact, with a final newline
(`encodeChecked` also refuses what the decoder cannot read back). -/
def encodeString (p : Program) : String := (encodeStringAux p).1

/-- The scan behind `textDepth`, from byte `i`: `depth` arrays and objects
are open, `deepest` is the most so far, `inStr` and `esc` the string state. -/
def textDepthAux (b : String) (i depth deepest : Nat) (inStr esc : Bool) : Nat :=
  if h : i < b.utf8ByteSize then
    let c := b.getUTF8Byte ⟨i⟩ h
    if inStr then
      if esc then textDepthAux b (i + 1) depth deepest true false
      else if c == 92 then textDepthAux b (i + 1) depth deepest true true      -- `\`
      else if c == 34 then textDepthAux b (i + 1) depth deepest false false   -- `"`
      else textDepthAux b (i + 1) depth deepest true false
    else if c == 34 then textDepthAux b (i + 1) depth deepest true false
    else if c == 91 || c == 123 then                                         -- `[`, `{`
      textDepthAux b (i + 1) (depth + 1) (max deepest (depth + 1)) false false
    else if c == 93 || c == 125 then textDepthAux b (i + 1) (depth - 1) deepest false false
    else textDepthAux b (i + 1) depth deepest false false
  else deepest
termination_by b.utf8ByteSize - i

/-- The deepest nesting of arrays and objects in a JSON text (brackets in
strings do not count). -/
def textDepth (s : String) : Nat := textDepthAux s 0 0 0 false false

/-- The start of `encodeChecked`'s error for a floating constant whose
format is not its type's. -/
def badFloatPrefix : String := "cannot encode a floating constant"
/-- The start of `encodeChecked`'s refusal of an integer kind of a width
no `bits` kind has (`EncState.badWidth`). -/
def badWidthPrefix : String := "cannot encode an integer kind"

/-- The encoding of a program as text, refused when it has a floating
constant whose bit pattern's format is not its type's (the decoder would
read it back in the type's format, `EncState.badFloat`), or an integer
kind of a width no `bits` kind has (which the decoder refuses,
`EncState.badWidth`), or when it nests
arrays and objects more deeply than the decoder accepts
(`Json.Limits.maxDepth`): then the document could not be read back.
Otherwise `decodeString` inverts it. -/
def encodeChecked (p : Program) (caps : Array String := capabilities) : Except String String :=
  let (s, d, bad) := encodeStringAux p caps
  if let some why := bad then .error s!"cannot encode {why}" else
  let lim : Json.Limits := {}
  if d > lim.maxDepth then
    .error s!"the JSON encoding nests {d} levels of arrays and objects, more than the {lim.maxDepth} the decoder accepts"
  else .ok s

/-- The encoding of a program as a JSON value; an error as for
`encodeChecked`. -/
def encode (p : Program) : Except String Json := do
  Json.parse (← encodeChecked p)

/-! ## Decoding -/

/-- A decoding error: where (a path from the document root, such as
`.functions[3].body`) and what. -/
structure DecError where
  /-- The diagnostic identifier: `json.format` (not an encoded AST),
  `json.version` (an unsupported version) or `json.decode`. -/
  id : String := "json.decode"
  path : List String := []
  msg : String

instance : ToString DecError where
  toString e := s!"AST JSON decode error at ${String.join e.path}: {e.msg}"

structure DecCtx where
  types : Array QualType
  files : Array String
  /-- The `long double` format of the program's target (`ldFormatOf`). -/
  ldFormat : FloatFormat := .binary64
  /-- The largest object size of the program's target (`objectMaxOf`). -/
  objectMax : Nat := 2 ^ 63 - 1
  /-- The order of the program's positions (`Program.sections`), for the
  checks of the declarations' scopes. -/
  order : SectionIndex := {}

abbrev DecM := ReaderT DecCtx (Except DecError)

def fail (msg : String) : DecM α := throw { msg }

/-- Run `m`, prefixing the path of any error with `seg`. -/
@[inline] def within (seg : String) (m : DecM α) : DecM α := fun ctx =>
  match m ctx with
  | .error e => .error { e with path := seg :: e.path }
  | ok => ok

def describe : Json → String
  | .null => "null" | .bool _ => "a boolean" | .num .. => "a number" | .str _ => "a string"
  | .arr _ => "an array" | .obj _ => "an object"

def decStr : Json → DecM String
  | .str s => pure s
  | j => fail s!"expected a string, found {describe j}"

def decBool : Json → DecM Bool
  | .bool b => pure b
  | j => fail s!"expected a boolean, found {describe j}"

def decArr : Json → DecM (Array Json)
  | .arr a => pure a
  | j => fail s!"expected an array, found {describe j}"

/-- The most digits accepted in an integer written as a string. -/
def maxDigits : Nat := 1000

/-- A canonical decimal integer string: an optional `-`, then `0` or
digits without a leading zero. -/
def parseDecimal (s : String) : Option Int :=
  let (neg, ds) := match s.toList with
    | '-' :: ds => (true, ds)
    | ds => (false, ds)
  if ds.isEmpty || ds.length > maxDigits || !ds.all Char.isDigit ||
      (ds.head? == some '0' && ds.length > 1) || (neg && ds == ['0']) then none
  else
    let n : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
    some (if neg then -(n : Int) else n)

def decInt : Json → DecM Int
  | j@(.num ..) => match j.int? with
    | some v => pure v
    | none => fail "expected an integer, found a number with a fraction"
  | .str s => match parseDecimal s with
    | some v => pure v
    | none => fail s!"expected an integer, found the string {Json.render (.str s)}"
  | j => fail s!"expected an integer, found {describe j}"

def decNat (j : Json) : DecM Nat := do
  let v ← decInt j
  if v < 0 then fail s!"expected a non-negative integer, found {v}"
  return v.toNat

def decHex : Json → DecM Nat
  | .str s =>
    match s.toList with
    | '0' :: 'x' :: ds =>
      if ds.isEmpty || ds.length > maxDigits then fail s!"invalid bit pattern {Json.render (.str s)}"
      else ds.foldlM (init := 0) fun n c =>
        if c.isDigit then pure (n * 16 + (c.toNat - 48))
        else if 'a' ≤ c && c ≤ 'f' then pure (n * 16 + (c.toNat - 87))
        else if 'A' ≤ c && c ≤ 'F' then pure (n * 16 + (c.toNat - 55))
        else fail s!"invalid bit pattern {Json.render (.str s)}"
    | _ => fail s!"expected a bit pattern (0x and hexadecimal digits), found {Json.render (.str s)}"
  | j => fail s!"expected a bit pattern (a string), found {describe j}"

/-- A bit pattern of `w` bits. -/
def decBits (w : Nat) (j : Json) : DecM (BitVec w) := do
  let n ← decHex j
  if n < 2 ^ w then return BitVec.ofNat w n
  fail s!"the bit pattern {Json.render j} does not fit in {w} bits"

/-- The bit pattern of a floating constant, or of a part of a complex
constant, of type `ty`: in the format of `float` (binary32), of `double`
(binary64), or of the program's target's `long double` (`DecCtx.ldFormat`:
x87 extended, 80 bits, binary128, or binary64; whether the target has
`long double` values is the checker's to check). -/
def decFloatBits (ty : QualType) (j : Json) : DecM FloatBits := do
  match ty.ty with
  | .float .float | .complex .float => return .binary32 (← decBits 32 j)
  | .float .double | .complex .double => return .binary64 (← decBits 64 j)
  | .float .longDouble =>
    match (← read).ldFormat with
    | .x87Extended => return .x87Extended (← decBits 80 j)
    | .binary128 => return .binary128 (← decBits 128 j)
    | .binary32 => return .binary32 (← decBits 32 j)
    | .binary64 => return .binary64 (← decBits 64 j)
  | _ => fail "a floating constant whose type is not float, double, long double or the complex types of the first two"

def decEnum [JsonEnum α] (what : String) (j : Json) : DecM α := do
  let s ← decStr j
  match (JsonEnum.all (α := α)).find? (JsonEnum.name · == s) with
  | some a => pure a
  | none => fail s!"unknown {what} {Json.render (.str s)}"

def decOpt (f : Json → DecM α) : Json → DecM (Option α)
  | .null => pure none
  | j => some <$> f j

def decArrayOf (f : Json → DecM α) (j : Json) : DecM (Array α) := do
  let a ← decArr j
  let mut out := Array.mkEmpty a.size
  for h : i in [0:a.size] do
    out := out.push (← within s!"[{i}]" (f a[i]))
  return out

/-- The members of an object: all of `keys`, and any of `_optional` (in any
order), each key at most once. Members that are neither are ignored: within
version 1, a later encoder may add optional members, which a decoder must
skip (docs/AST.md, *Versioning*). Since an optional member is then
checked only by its decoder (`fldD`), `_optional` names the members the
caller reads, for the reader of the call. -/
def fieldsOpt (j : Json) (what : String) (keys _optional : Array String) :
    DecM (Array (String × Json)) := do
  let .obj fs := j | fail s!"expected {what} (an object), found {describe j}"
  for k in keys do
    unless fs.any (·.1 == k) do fail s!"{what}: missing member \"{k}\""
  -- Every key at most once, the ignored ones included (RFC 8259 leaves a
  -- repeated name's meaning open, so the document is refused).
  if let some k := repeatedKey? fs then fail s!"{what}: duplicate member {Json.render (.str k)}"
  return fs

/-- The members of an object: all of `keys` (in any order), and any others,
which are ignored, each key at most once (`fieldsOpt`). -/
def fields (j : Json) (what : String) (keys : Array String) : DecM (Array (String × Json)) := do
  -- The common case: exactly `keys`, so no member is missing or repeated.
  if let .obj fs := j then
    if fs.size == keys.size && keys.all (fun k => fs.any (·.1 == k)) then return fs
  fieldsOpt j what keys #[]

/-- Decode member `k` of `fs` with `f`, or `d` when it is absent. -/
@[inline] def fldD (fs : Array (String × Json)) (k : String) (d : α) (f : Json → DecM α) : DecM α :=
  within s!".{k}" do
    match fs.find? (·.1 == k) with
    | some (_, v) => f v
    | none => pure d

/-- Decode member `k` of `fs` with `f`. -/
@[inline] def fld (fs : Array (String × Json)) (k : String) (f : Json → DecM α) : DecM α :=
  within s!".{k}" do
    match fs.find? (·.1 == k) with
    | some (_, v) => f v
    | none => fail s!"missing member \"{k}\""

/-- The `kind` of an object. -/
def kindOf (j : Json) (what : String) : DecM String :=
  match j with
  | .obj fs => match fs.find? (·.1 == "kind") with
    | some (_, .str k) => pure k
    | some _ => within ".kind" (fail "expected a string")
    | none => fail s!"expected {what}: missing member \"kind\""
  | j => fail s!"expected {what} (an object), found {describe j}"

def decTypeRef (j : Json) : DecM QualType := do
  let i ← decNat j
  match (← read).types[i]? with
  | some q => pure q
  | none => fail s!"type index {i} is not an earlier entry of the type table"

def decPos (j : Json) : DecM SrcPos := do
  let a ← decArr j
  let #[f, l, c, o] := a | fail "expected a position [file, line, col, offset]"
  let fi ← within "[0]" (decNat f)
  let some file := (← read).files[fi]? | within "[0]" (fail s!"file index {fi} is out of range")
  return { file, line := ← within "[1]" (decNat l), col := ← within "[2]" (decNat c),
           offset := ← within "[3]" (decNat o) }

/-- A section (`Program.sections`): `[file, offset]`. -/
def decSection (j : Json) : DecM (String × Nat) := do
  let #[f, o] ← decArr j | fail "expected a section [file, offset]"
  let fi ← within "[0]" (decNat f)
  let some file := (← read).files[fi]? | within "[0]" (fail s!"file index {fi} is out of range")
  return (file, ← within "[1]" (decNat o))

def decRange (j : Json) : DecM SrcRange := do
  let #[a, b] ← decArr j | fail "expected a range [start, stop]"
  return { start := ← within "[0]" (decPos a), stop := ← within "[1]" (decPos b) }

def decQuals (j : Json) : DecM Quals := do
  let fs ← fieldsOpt j "qualifiers" #["const", "volatile", "restrict"] #["align", "mayAlias"]
  -- An alignment is present only when it is not the type's own (0), and is
  -- a power of 2.
  let align ← fldD fs "align" 0 fun v => do
    let n ← decNat v
    unless n ≥ 2 && n &&& (n - 1) == 0 do fail "an alignment must be a power of 2, at least 2"
    pure n
  -- `mayAlias` is present only when it holds.
  let mayAlias ← fldD fs "mayAlias" false fun v => do
    unless (← decBool v) do fail "'mayAlias' is present only when true"
    pure true
  return { const := ← fld fs "const" decBool, volatile := ← fld fs "volatile" decBool,
           restrict := ← fld fs "restrict" decBool, align, mayAlias }

def decFunType (j : Json) : DecM FunType := do
  let fs ← fields j "a function type" #["ret", "params", "variadic", "prototyped"]
  return .mk (← fld fs "ret" decTypeRef) (← fld fs "params" (decArrayOf decTypeRef)).toList
    (← fld fs "variadic" decBool) (← fld fs "prototyped" decBool)

def decArrayLen (j : Json) : DecM ArrayLen := do
  match ← kindOf j "an array length" with
  | "fixed" => let fs ← fields j "an array length" #["kind", "n"]; return .fixed (← fld fs "n" decNat)
  | "incomplete" => let _ ← fields j "an array length" #["kind"]; return .incomplete
  | "variable" =>
    let fs ← fields j "an array length" #["kind", "bound"]; return .variable (← fld fs "bound" decStr)
  | "unspecified" => let _ ← fields j "an array length" #["kind"]; return .unspecified
  | k => fail s!"unknown array length kind \"{k}\""

/-- The integer kind `k` of the member `kk` of `fs`, and the width of the
member `w`, which GCC's type of a bit-field's width (`IntKind.bits`) has:
the kind of its carrier, and the width (`wIntKind`). -/
def decIntKind (fs : Array (String × Json)) (kk w : String) : DecM IntKind := do
  let k : IntKind ← fld fs kk (decEnum "integer kind")
  match ← fldD fs w none (fun v => some <$> decNat v) with
  | none => pure k
  | some n =>
    let b := IntKind.bits ([IntKind.schar, .short, .int, .long, .int128].contains k) n
    unless IntKind.bitsWidthOK n && b.carrier == k do
      within s!".{w}" (fail s!"no {n}-bit integer type is carried by \"{JsonEnum.name k}\"")
    pure b

/-- A type table entry. -/
def decTypeEntry (j : Json) : DecM QualType := do
  let k ← kindOf j "a type"
  let ks (extra : Array String) := #["kind"] ++ extra ++ #["quals", "written"]
  let (fs, ty) ← match k with
    | "void" => do let fs ← fields j "a type" (ks #[]); pure (fs, CType.void)
    | "int" => do
      let fs ← fieldsOpt j "a type" (ks #["k"]) #["width"]
      pure (fs, .int (← decIntKind fs "k" "width"))
    | "enum" => do let fs ← fields j "a type" (ks #["id"]); pure (fs, .enum (← fld fs "id" decNat))
    | "float" => do let fs ← fields j "a type" (ks #["k"]); pure (fs, .float (← fld fs "k" (decEnum "floating kind")))
    | "complex" => do let fs ← fields j "a type" (ks #["k"]); pure (fs, .complex (← fld fs "k" (decEnum "floating kind")))
    | "pointer" => do let fs ← fields j "a type" (ks #["pointee"]); pure (fs, .pointer (← fld fs "pointee" decTypeRef))
    | "array" => do
      let fs ← fields j "a type" (ks #["elem", "len"])
      pure (fs, .array (← fld fs "elem" decTypeRef) (← fld fs "len" decArrayLen))
    | "function" => do let fs ← fields j "a type" (ks #["f"]); pure (fs, .function (← fld fs "f" decFunType))
    | "composite" => do let fs ← fields j "a type" (ks #["id"]); pure (fs, .composite (← fld fs "id" decNat))
    | "nullptr" => do let fs ← fields j "a type" (ks #[]); pure (fs, .nullptr)
    | "atomic" => do
      let fs ← fields j "a type" (ks #["base", "size", "align"])
      let b ← fld fs "base" decTypeRef
      unless b.quals == {} && b.written.isNone do
        within ".base" (fail "the base of an atomic type must be an unqualified type without a typedef name")
      pure (fs, .atomic b.ty (← fld fs "size" decNat) (← fld fs "align" decNat))
    | k => within ".kind" (fail s!"unknown type kind \"{k}\"")
  return .mk ty (← fld fs "quals" decQuals) (← fld fs "written" (decOpt decStr))

def decWidthKind (j : Json) (what : String) (allowPointer : Bool) :
    DecM (Sum (Bool × Nat) String) := do
  match ← kindOf j what with
  | "signed" => let fs ← fields j what #["kind", "width"]; return .inl (true, ← fld fs "width" decNat)
  | "unsigned" => let fs ← fields j what #["kind", "width"]; return .inl (false, ← fld fs "width" decNat)
  | k@"float" | k@"double" | k@"longDouble" | k@"complexFloat" | k@"complexDouble" =>
    let _ ← fields j what #["kind"]; return .inr k
  | "pointer" =>
    if allowPointer then let _ ← fields j what #["kind"]; return .inr "pointer"
    else within ".kind" (fail s!"unknown {what} \"pointer\"")
  | k => within ".kind" (fail s!"unknown {what} \"{k}\"")

def decArithKind (j : Json) : DecM ArithKind := do
  match ← decWidthKind j "arithmetic kind" false with
  | .inl (true, w) => return .signed w
  | .inl (false, w) => return .unsigned w
  | .inr "float" => return .float
  | .inr "longDouble" => return .longDouble
  | .inr "complexFloat" => return .complexFloat
  | .inr "complexDouble" => return .complexDouble
  | .inr _ => return .double

def decCmpKind (j : Json) : DecM CmpKind := do
  match ← decWidthKind j "comparison kind" true with
  | .inl (true, w) => return .signed w
  | .inl (false, w) => return .unsigned w
  | .inr "float" => return .float
  | .inr "double" => return .double
  | .inr "longDouble" => return .longDouble
  | .inr "complexFloat" => return .complexFloat
  | .inr "complexDouble" => return .complexDouble
  | .inr _ => return .pointer

def decVarRef (j : Json) : DecM VarRef := do
  match ← kindOf j "a variable reference" with
  | "local" => let fs ← fields j "a variable reference" #["kind", "name"]; return .local (← fld fs "name" decStr)
  | "global" =>
    let fs ← fieldsOpt j "a variable reference" #["kind", "symbol"] #["name"]
    return .global (← fld fs "symbol" decStr) (← fldD fs "name" none (some <$> decStr ·))
  | k => within ".kind" (fail s!"unknown variable reference kind \"{k}\"")

def decStep (j : Json) : DecM SubobjectStep := do
  match ← kindOf j "a subobject step" with
  | "member" =>
    let fs ← fields j "a subobject step" #["kind", "composite", "index"]
    return .member (← fld fs "composite" decNat) (← fld fs "index" decNat)
  | "element" =>
    let fs ← fields j "a subobject step" #["kind", "index"]; return .element (← fld fs "index" decNat)
  | k => within ".kind" (fail s!"unknown subobject step kind \"{k}\"")

def decBuiltin (j : Json) : DecM Builtin := do
  let w (mk : Nat → Builtin) : DecM Builtin := do
    let fs ← fields j "a builtin" #["kind", "width"]; return mk (← fld fs "width" decNat)
  let plain (b : Builtin) : DecM Builtin := do let _ ← fields j "a builtin" #["kind"]; return b
  match ← kindOf j "a builtin" with
  | "vaStart" => plain .vaStart
  | "vaEnd" => plain .vaEnd
  | "vaCopy" => plain .vaCopy
  | "unreachable" => plain .unreachable
  | "trap" => plain .trap
  | "bswap" => w .bswap
  | "clz" => w .clz
  | "ctz" => w .ctz
  | "popcount" => w .popcount
  | "fabs" => plain .fabs
  | "sqrt" => plain .sqrt
  | "memcpy" => plain .memcpy
  | "complex" => plain .complex
  | "embedder" => plain .embedder
  | "overflow" =>
    let fs ← fields j "a builtin" #["kind", "op"]; return .overflow (← fld fs "op" (decEnum "overflow operation"))
  | "overflowP" =>
    let fs ← fields j "a builtin" #["kind", "op", "signed", "width"]
    return .overflowP (← fld fs "op" (decEnum "overflow operation")) (← fld fs "signed" decBool)
      (← fld fs "width" decNat)
  | "objectSize" =>
    let fs ← fieldsOpt j "a builtin" #["kind", "type"] #["dynamic"]
    return .objectSize (← fld fs "type" decNat) (← fldD fs "dynamic" false decBool)
  | "vaArgPack" => plain .vaArgPack
  | "vaArgPackLen" => plain .vaArgPackLen
  | "elementwise" =>
    let fs ← fields j "a builtin" #["kind", "op"]
    return .elementwise (← fld fs "op" (decEnum "elementwise operation"))
  | "toIntegral" =>
    let fs ← fields j "a builtin" #["kind", "op"]
    return .toIntegral (← fld fs "op" (decEnum "rounding to an integral value"))
  | "copysign" => plain .copysign
  | "alloca" =>
    let fs ← fieldsOpt j "a builtin" #["kind"] #["align", "max"]
    let a ← fldD fs "align" none (some <$> decNat ·)
    let m ← fldD fs "max" none (some <$> decNat ·)
    return .alloca a m
  | k => within ".kind" (fail s!"unknown builtin \"{k}\"")

def decRMWOp (j : Json) : DecM AtomicRMWOp := do
  let what := "an atomic read-modify-write operation"
  let conv (fs : Array (String × Json)) (key : String) : DecM ConvKind := fld fs key (decEnum "conversion kind")
  match ← kindOf j what with
  | "arith" =>
    let fs ← fieldsOpt j what #["kind", "op", "arithKind", "computeType", "toCompute", "fromCompute"]
      #["fenvAccess"]
    return .arith (← fld fs "op" (decEnum "arithmetic operator")) (← fld fs "arithKind" decArithKind)
      (← fld fs "computeType" decTypeRef) (← conv fs "toCompute") (← conv fs "fromCompute")
      (← fldD fs "fenvAccess" false decBool)
  | "nand" =>
    let fs ← fields j what #["kind", "arithKind", "computeType", "toCompute", "fromCompute"]
    return .nand (← fld fs "arithKind" decArithKind) (← fld fs "computeType" decTypeRef)
      (← conv fs "toCompute") (← conv fs "fromCompute")
  | "ptrAdd" =>
    let fs ← fieldsOpt j what #["kind", "elemSize", "subtract"] #["address"]
    return .ptrAdd (← fld fs "elemSize" decNat) (← fld fs "subtract" decBool)
      (← fldD fs "address" false decBool)
  | "intPtrAdd" =>
    let fs ← fields j what #["kind", "elemSize", "fromCompute"]
    return .intPtrAdd (← fld fs "elemSize" decNat) (← conv fs "fromCompute")
  | k => within ".kind" (fail s!"unknown atomic read-modify-write operation \"{k}\"")

def decAsmPlace (j : Json) : DecM AsmPlace := do
  let w := "an asm constraint place"
  match ← kindOf j w with
  | "reg" => let fs ← fields j w #["kind", "cls"]; return .reg (← fld fs "cls" (decEnum "a register class"))
  | "mem" => let _ ← fields j w #["kind"]; return .mem
  | "imm" => let _ ← fields j w #["kind"]; return .imm
  | "immNum" => let _ ← fields j w #["kind"]; return .immNum
  | "matching" => let fs ← fields j w #["kind", "n"]; return .matching (← fld fs "n" decNat)
  | k => within ".kind" (fail s!"unknown asm constraint place kind \"{k}\"")

def decAsmConstraint (j : Json) : DecM AsmConstraint := do
  let fs ← fields j "an asm constraint" #["places", "earlyClobber"]
  return { places := (← fld fs "places" (decArrayOf decAsmPlace)).toList,
           earlyClobber := ← fld fs "earlyClobber" decBool }

/-- Decode `templateHex`: an even number of hexadecimal digits. -/
def decHexBytes (j : Json) : DecM (Array UInt8) := do
  let s ← decStr j
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
  let rec go : List Char → Array UInt8 → Option (Array UInt8)
    | [], acc => some acc
    | a :: b :: rest, acc => do go rest (acc.push (16 * (← digit a) + (← digit b)).toUInt8)
    | [_], _ => none
  match go s.toList #[] with
  | some bs => return bs
  | none => fail "expected hexadecimal digits, two per byte"

def decAsmInfo (j : Json) : DecM AsmInfo := do
  let fs ← fieldsOpt j "an asm statement" #["template", "basic", "volatile", "outputs", "inputs", "clobbers", "loc"]
    #["templateHex", "percentClobbers"]
  -- `written` is present only when it differs from the rendering, and
  -- resolves to the constraint (`resolves`: x86-64's `N` resolved, as for
  -- an operand that it accepts or not, then parsed).
  let written (fs : Array (String × Json)) (rendered : String) (resolves : String → Bool) :
      DecM (Option String) :=
    fldD fs "written" none fun v => do
      let w ← decStr v
      if w == rendered then
        fail "'written' is present only when it is not the constraint's rendering"
      unless [true, false].any fun fits => resolves (AsmConstraint.resolveByteImm w fits) do
        fail s!"'written' \"{w}\" does not resolve to the constraint \"{rendered}\""
      pure (some w)
  let out (j : Json) : DecM AsmOutput := do
    let fs ← fieldsOpt j "an asm output" #["name", "mode", "constraint"] #["written"]
    let o : AsmOutput := { name := ← fld fs "name" (decOpt decStr),
                           mode := ← fld fs "mode" (decEnum "an asm output mode"),
                           constraint := ← fld fs "constraint" decAsmConstraint }
    return { o with written := ← written fs (o.constraint.renderOutput o.mode) fun r =>
      (AsmConstraint.parseOutput r).toOption == some (o.mode, o.constraint) }
  let inp (j : Json) : DecM AsmInput := do
    let fs ← fieldsOpt j "an asm input" #["name", "constraint"] #["written"]
    let i : AsmInput := { name := ← fld fs "name" (decOpt decStr), constraint := ← fld fs "constraint" decAsmConstraint }
    return { i with written := ← written fs i.constraint.renderInput fun r =>
      (AsmConstraint.parseInput r).toOption == some i.constraint }
  let a : AsmInfo := { template := ← fld fs "template" decStr, basic := ← fld fs "basic" decBool,
                        volatile := ← fld fs "volatile" decBool, outputs := ← fld fs "outputs" (decArrayOf out),
                        inputs := ← fld fs "inputs" (decArrayOf inp), clobbers := ← fld fs "clobbers" (decArrayOf decStr),
                        loc := ← fld fs "loc" decPos, bytes := ← fldD fs "templateHex" none (fun x => some <$> decHexBytes x),
                        percentClobbers := ← fldD fs "percentClobbers" #[] (decArrayOf decNat) }
  -- Indices of clobbers, increasing.
  let mut prev : Option Nat := none
  for i in a.percentClobbers do
    if i ≥ a.clobbers.size || prev.any (i ≤ ·) then
      within ".percentClobbers" (fail "the indices of the clobbers written with '%' are not increasing indices of clobbers")
    prev := some i
  return a

def decPragma (j : Json) : DecM Pragma := do
  let fs ← fields j "a pragma" #["text", "loc"]
  return { text := ← fld fs "text" decStr, loc := ← fld fs "loc" decPos }

def decFileAsm (j : Json) : DecM FileAsm := do
  let fs ← fieldsOpt j "a file-scope asm" #["template", "loc"] #["templateHex"]
  return { template := ← fld fs "template" decStr, loc := ← fld fs "loc" decPos,
           bytes := ← fldD fs "templateHex" none (some <$> decHexBytes ·) }

mutual
partial def decExpr (j : Json) : DecM Expr := do
  let k ← kindOf j "an expression"
  let ks (extra : Array String) := #["kind", "type", "cat", "loc"] ++ extra
  let fs ← match k with
    | "var" => fields j "an expression" (ks #["v"])
    | "intConst" => fields j "an expression" (ks #["value"])
    | "floatConst" => fields j "an expression" (ks #["bits"])
    | "complexConst" => fields j "an expression" (ks #["re", "im"])
    | "complexPart" => fields j "an expression" (ks #["imag", "e"])
    | "stringLit" => fields j "an expression" (ks #["symbol"])
    | "sizeofType" | "alignofType" => fieldsOpt j "an expression" (ks #["operand", "value"]) #["erasedVM"]
    | "vlaSizeof" => fields j "an expression" (ks #["operand", "size"])
    | "conv" => fieldsOpt j "an expression" (ks #["convKind", "e"]) #["fromCast", "fenvAccess", "replaced"]
    | "unary" => fields j "an expression" (ks #["op", "arithKind", "e"])
    | "deref" => fieldsOpt j "an expression" (ks #["e"]) #["subscript"]
    | "logNot" | "addrOf" => fields j "an expression" (ks #["e"])
    | "labelAddr" => fields j "an expression" (ks #["function", "label"])
    | "arith" => fieldsOpt j "an expression" (ks #["op", "arithKind", "lhs", "rhs"]) #["fenvAccess"]
    | "cmp" => fieldsOpt j "an expression" (ks #["op", "cmpKind", "lhs", "rhs"]) #["fenvAccess"]
    | "ptrAdd" => fields j "an expression" (ks #["ptr", "idx", "elemSize", "subtract"])
    | "ptrDiff" => fields j "an expression" (ks #["lhs", "rhs", "elemSize"])
    | "vmPtrAdd" => fields j "an expression" (ks #["ptr", "idx", "elemSize", "subtract"])
    | "vmPtrDiff" => fields j "an expression" (ks #["lhs", "rhs", "elemSize"])
    | "logAnd" | "logOr" | "comma" | "assign" => fields j "an expression" (ks #["lhs", "rhs"])
    | "cond" => fields j "an expression" (ks #["c", "t", "e"])
    | "member" | "bitField" => fields j "an expression" (ks #["e", "composite", "index"])
    | "compoundAssign" =>
      fieldsOpt j "an expression" (ks #["op", "arithKind", "lhs", "rhs", "computeType", "toCompute", "fromCompute"])
        #["fenvAccess"]
    | "ptrCompoundAssign" => fields j "an expression" (ks #["lhs", "idx", "elemSize", "subtract"])
    | "intPtrAddAssign" => fields j "an expression" (ks #["lhs", "ptr", "elemSize", "fromCompute"])
    | "incDec" => fieldsOpt j "an expression" (ks #["pre", "inc", "lhs", "arithKind", "computeType"]) #["fenvAccess"]
    | "ptrIncDec" => fields j "an expression" (ks #["pre", "inc", "lhs", "elemSize"])
    | "vmPtrCompoundAssign" => fields j "an expression" (ks #["lhs", "idx", "elemSize", "subtract"])
    | "vmPtrIncDec" => fields j "an expression" (ks #["pre", "inc", "lhs", "elemSize"])
    | "vlaBoundExpr" => fields j "an expression" (ks #["bound", "size", "rest"])
    | "call" => fieldsOpt j "an expression" (ks #["fn", "args", "fnType"]) #["generated"]
    | "builtin" => fieldsOpt j "an expression" (ks #["b", "args"]) #["name", "fenvAccess"]
    | "vaArg" => fields j "an expression" (ks #["ap"])
    | "compoundLit" => fields j "an expression" (ks #["name", "init"])
    | "stmtExpr" => fields j "an expression" (ks #["locals", "body", "value"])
    | "atomicLoad" => fieldsOpt j "an expression" (ks #["obj", "order"]) #["buffer"]
    | "atomicStore" | "atomicExchange" => fieldsOpt j "an expression" (ks #["obj", "val", "order"]) #["buffer"]
    | "atomicRMW" => fields j "an expression" (ks #["op", "obj", "val", "fetchOld", "order"])
    | "atomicCompareExchange" =>
      fieldsOpt j "an expression" (ks #["obj", "expected", "desired", "weak", "success", "failure"]) #["buffer", "writeBack"]
    | "atomicFence" | "atomicSignalFence" => fields j "an expression" (ks #["order"])
    | k => within ".kind" (fail s!"unknown expression kind \"{k}\"")
  let ty ← fld fs "type" decTypeRef
  let cat ← fld fs "cat" (decEnum "value category")
  let loc ← fld fs "loc" decPos
  let node ← decNode k fs ty
  return .mk node ty cat loc

/-- The node of an expression of kind `k` and type `ty`, from its members
`fs`. -/
partial def decNode (k : String) (fs : Array (String × Json)) (ty : QualType) : DecM ExprNode := do
  let e (key : String) : DecM Expr := fld fs key decExpr
  let nat (key : String) : DecM Nat := fld fs key decNat
  let bool (key : String) : DecM Bool := fld fs key decBool
  let ak : DecM ArithKind := fld fs "arithKind" decArithKind
  let aop : DecM ArithOp := fld fs "op" (decEnum "arithmetic operator")
  let conv (key : String) : DecM ConvKind := fld fs key (decEnum "conversion kind")
  let fenv : DecM Bool := fldD fs "fenvAccess" false decBool
  let ord (key : String) : DecM MemOrder := fld fs key (decEnum "memory order")
  match k with
  | "var" => return .var (← fld fs "v" decVarRef)
  | "intConst" => return .intConst (← fld fs "value" decInt)
  | "floatConst" => return .floatConst (← fld fs "bits" (decFloatBits ty))
  | "complexConst" => return .complexConst (← fld fs "re" (decFloatBits ty)) (← fld fs "im" (decFloatBits ty))
  | "complexPart" => return .complexPart (← bool "imag") (← e "e")
  | "stringLit" => return .stringLit (← fld fs "symbol" decStr)
  | "sizeofType" =>
    return .sizeofType (← fld fs "operand" decTypeRef) (← nat "value") (← fldD fs "erasedVM" false decBool)
  | "alignofType" =>
    return .alignofType (← fld fs "operand" decTypeRef) (← nat "value") (← fldD fs "erasedVM" false decBool)
  | "vlaSizeof" =>
    let t ← fld fs "operand" decTypeRef
    return .vlaSizeof t (← e "size")
  | "conv" =>
    return .conv (← conv "convKind") (← e "e") (← fldD fs "fromCast" false decBool) (← fenv)
      (← fldD fs "replaced" [] fun v => do
        let a ← decArrayOf (decEnum "conversion kind") v
        if a.isEmpty then fail "'replaced' is present only when not empty"
        pure a.toList)
  | "unary" =>
    let op ← fld fs "op" (decEnum "unary operator")
    return .unary op (← ak) (← e "e")
  | "logNot" => return .logNot (← e "e")
  | "arith" => return .arith (← aop) (← ak) (← e "lhs") (← e "rhs") (← fenv)
  | "cmp" =>
    let op ← fld fs "op" (decEnum "comparison operator")
    let ck ← fld fs "cmpKind" decCmpKind
    return .cmp op ck (← e "lhs") (← e "rhs") (← fenv)
  | "ptrAdd" => return .ptrAdd (← e "ptr") (← e "idx") (← nat "elemSize") (← bool "subtract")
  | "ptrDiff" => return .ptrDiff (← e "lhs") (← e "rhs") (← nat "elemSize")
  | "vmPtrAdd" =>
    let p ← e "ptr"
    let i ← e "idx"
    return .vmPtrAdd p i (← e "elemSize") (← bool "subtract")
  | "vmPtrDiff" =>
    let a ← e "lhs"
    let b ← e "rhs"
    return .vmPtrDiff a b (← e "elemSize")
  | "logAnd" => return .logAnd (← e "lhs") (← e "rhs")
  | "logOr" => return .logOr (← e "lhs") (← e "rhs")
  | "cond" => return .cond (← e "c") (← e "t") (← e "e")
  | "comma" => return .comma (← e "lhs") (← e "rhs")
  | "deref" => return .deref (← e "e") (← fldD fs "subscript" false decBool)
  | "addrOf" => return .addrOf (← e "e")
  | "labelAddr" => return .labelAddr (← fld fs "function" decStr) (← fld fs "label" decStr)
  | "member" => return .member (← e "e") (← nat "composite") (← nat "index")
  | "bitField" => return .bitField (← e "e") (← nat "composite") (← nat "index")
  | "assign" => return .assign (← e "lhs") (← e "rhs")
  | "compoundAssign" =>
    let op ← aop
    let k ← ak
    let lhs ← e "lhs"
    let rhs ← e "rhs"
    let ct ← fld fs "computeType" decTypeRef
    return .compoundAssign op k lhs rhs ct (← conv "toCompute") (← conv "fromCompute") (← fenv)
  | "ptrCompoundAssign" =>
    return .ptrCompoundAssign (← e "lhs") (← e "idx") (← nat "elemSize") (← bool "subtract")
  | "intPtrAddAssign" =>
    return .intPtrAddAssign (← e "lhs") (← e "ptr") (← nat "elemSize") (← conv "fromCompute")
  | "incDec" =>
    let pre ← bool "pre"
    let inc ← bool "inc"
    let lhs ← e "lhs"
    return .incDec pre inc lhs (← ak) (← fld fs "computeType" decTypeRef) (← fenv)
  | "ptrIncDec" => return .ptrIncDec (← bool "pre") (← bool "inc") (← e "lhs") (← nat "elemSize")
  | "vmPtrCompoundAssign" =>
    let lhs ← e "lhs"
    let i ← e "idx"
    return .vmPtrCompoundAssign lhs i (← e "elemSize") (← bool "subtract")
  | "vmPtrIncDec" =>
    let pre ← bool "pre"
    let inc ← bool "inc"
    let lhs ← e "lhs"
    return .vmPtrIncDec pre inc lhs (← e "elemSize")
  | "vlaBoundExpr" =>
    let b ← fld fs "bound" decStr
    let x ← e "size"
    return .vlaBoundExpr b x (← e "rest")
  | "call" =>
    let f ← e "fn"
    let args ← fld fs "args" (decArrayOf decExpr)
    let ft ← fld fs "fnType" decFunType
    return .call f args ft (← fldD fs "generated" false decBool)
  | "builtin" =>
    let b ← fld fs "b" decBuiltin
    -- Absent in the documents written before the spelling was kept.
    return .builtin b (← fld fs "args" (decArrayOf decExpr)) (← fldD fs "name" b.defaultName decStr) (← fenv)
  | "vaArg" => return .vaArg (← e "ap")
  | "compoundLit" =>
    return .compoundLit (← fld fs "name" decStr) (← fld fs "init" (decArrayOf decInitStep))
  | "atomicLoad" => return .atomicLoad (← e "obj") (← ord "order") (← fldD fs "buffer" false decBool)
  | "atomicStore" =>
    return .atomicStore (← e "obj") (← e "val") (← ord "order") (← fldD fs "buffer" false decBool)
  | "atomicExchange" =>
    return .atomicExchange (← e "obj") (← e "val") (← ord "order") (← fldD fs "buffer" false decBool)
  | "atomicRMW" =>
    let op ← fld fs "op" decRMWOp
    let x ← e "obj"
    let v ← e "val"
    return .atomicRMW op x v (← bool "fetchOld") (← ord "order")
  | "atomicCompareExchange" =>
    let x ← e "obj"
    let ex ← e "expected"
    let d ← e "desired"
    let w ← bool "weak"
    return .atomicCompareExchange x ex d w (← ord "success") (← ord "failure")
      (← fldD fs "buffer" false decBool) (← fldD fs "writeBack" false decBool)
  | "atomicFence" => return .atomicFence (← ord "order")
  | "atomicSignalFence" => return .atomicSignalFence (← ord "order")
  | _ =>
    let locals ← fld fs "locals" (decArrayOf decStr)
    let body ← fld fs "body" (decArrayOf decStmt)
    return .stmtExpr locals body (← fld fs "value" (decOpt decExpr))

partial def decInitStep (j : Json) : DecM InitStep := do
  match ← kindOf j "an initialisation step" with
  | "store" =>
    let fs ← fields j "an initialisation step" #["kind", "path", "value"]
    return .store (← fld fs "path" (decArrayOf decStep)) (← fld fs "value" decExpr)
  | "zero" =>
    let fs ← fields j "an initialisation step" #["kind", "path"]
    return .zero (← fld fs "path" (decArrayOf decStep))
  | "string" =>
    let fs ← fields j "an initialisation step" #["kind", "path", "units", "count"]
    return .string (← fld fs "path" (decArrayOf decStep)) (← fld fs "units" (decArrayOf decNat))
      (← fld fs "count" decNat)
  | k => within ".kind" (fail s!"unknown initialisation step kind \"{k}\"")

partial def decStmt (j : Json) : DecM Stmt := do
  let w := "a statement"
  let e (fs : Array (String × Json)) (k : String) := fld fs k decExpr
  let s (fs : Array (String × Json)) (k : String) := fld fs k decStmt
  match ← kindOf j w with
  | "expr" => let fs ← fields j w #["kind", "e"]; return .expr (← e fs "e")
  | "init" =>
    let fs ← fields j w #["kind", "name", "steps"]
    return .init (← fld fs "name" decStr) (← fld fs "steps" (decArrayOf decInitStep))
  | "block" =>
    let fs ← fields j w #["kind", "locals", "body"]
    return .block (← fld fs "locals" (decArrayOf decStr)) (← fld fs "body" (decArrayOf decStmt))
  | "ite" => let fs ← fields j w #["kind", "c", "t", "e"]; return .ite (← e fs "c") (← s fs "t") (← s fs "e")
  | "while" => let fs ← fields j w #["kind", "c", "body"]; return .while (← e fs "c") (← s fs "body")
  | "doWhile" => let fs ← fields j w #["kind", "body", "c"]; return .doWhile (← s fs "body") (← e fs "c")
  | "for" =>
    let fs ← fieldsOpt j w #["kind", "cond", "step", "body"] #["init"]
    let init (j : Json) : DecM ForInit := do
      match ← kindOf j "a for statement's first clause" with
      | "expr" => let _ ← fields j "a for statement's first clause" #["kind"]; return .expr
      | "decl" =>
        let fs ← fields j "a for statement's first clause" #["kind", "objects"]
        return .decl (← fld fs "objects" (decArrayOf decStr))
      | k => within ".kind" (fail s!"unknown first clause kind \"{k}\"")
    return .for (← fld fs "cond" (decOpt decExpr)) (← fld fs "step" (decOpt decExpr)) (← s fs "body")
      (← fldD fs "init" .none init)
  | "switch" => let fs ← fields j w #["kind", "e", "body"]; return .switch (← e fs "e") (← s fs "body")
  | "case" =>
    let fs ← fields j w #["kind", "lo", "hi", "s"]
    return .case (← fld fs "lo" decInt) (← fld fs "hi" decInt) (← s fs "s")
  | "default" => let fs ← fields j w #["kind", "s"]; return .default (← s fs "s")
  | "label" => let fs ← fields j w #["kind", "name", "s"]; return .label (← fld fs "name" decStr) (← s fs "s")
  | "goto" => let fs ← fields j w #["kind", "name"]; return .goto (← fld fs "name" decStr)
  | "computedGoto" => let fs ← fields j w #["kind", "target"]; return .computedGoto (← e fs "target")
  | "break" => let _ ← fields j w #["kind"]; return .break
  | "continue" => let _ ← fields j w #["kind"]; return .continue
  | "ret" => let fs ← fields j w #["kind", "e"]; return .ret (← fld fs "e" (decOpt decExpr))
  | "null" => let _ ← fields j w #["kind"]; return .null
  | "vlaBound" =>
    let fs ← fields j w #["kind", "bound", "size"]
    return .vlaBound (← fld fs "bound" decStr) (← e fs "size")
  | "vlaAlloc" =>
    let fs ← fields j w #["kind", "name", "size", "align"]
    return .vlaAlloc (← fld fs "name" decStr) (← e fs "size") (← fld fs "align" decNat)
  | "vlaFree" =>
    let fs ← fields j w #["kind", "names"]; return .vlaFree (← fld fs "names" (decArrayOf decStr))
  | "vlaExit" =>
    let fs ← fields j w #["kind", "names", "jump"]
    return .vlaExit (← fld fs "names" (decArrayOf decStr)) (← s fs "jump")
  | "vmDecl" => let fs ← fields j w #["kind", "name"]; return .vmDecl (← fld fs "name" decStr)
  | "vmStatic" =>
    let fs ← fields j w #["kind", "symbol", "type"]
    return .vmStatic (← fld fs "symbol" decStr) (← fld fs "type" decTypeRef)
  | "asm" =>
    let fs ← fields j w #["kind", "info", "outputs", "inputs"]
    return .asm (← fld fs "info" decAsmInfo) (← fld fs "outputs" (decArrayOf decExpr))
      (← fld fs "inputs" (decArrayOf decExpr))
  | "pragma" =>
    let fs ← fields j w #["kind", "directive"]
    return .pragma (← fld fs "directive" decPragma)
  | k => within ".kind" (fail s!"unknown statement kind \"{k}\"")
end

def decBitField (j : Json) : DecM BitFieldLayout := do
  let fs ← fields j "a bit-field layout" #["unitOffset", "unitSize", "bitPos", "width", "signed"]
  return { unitOffset := ← fld fs "unitOffset" decNat, unitSize := ← fld fs "unitSize" decNat,
           bitPos := ← fld fs "bitPos" decNat, width := ← fld fs "width" decNat,
           signed := ← fld fs "signed" decBool }

/-- An explicit alignment (`GlobalVar.explicitAlign`, `DeclLoc.alignas`,
`DeclLoc.gnuAligned`, `Member.alignas`, `Member.gnuAligned`): a power of 2. -/
def decExplicitAlign (v : Json) : DecM (Option Nat) := do
  let n ← decNat v
  unless n ≥ 1 && n &&& (n - 1) == 0 do fail "an alignment must be a power of 2"
  pure (some n)

/-- The alignment of a complete object type for target `t` with the
composite and enum tables `cs` and `es`, as the checker computes it
(`Check.alignOfTy`), raised by an aligned typedef's (`Quals.align`) at
each level; `none` for an incomplete type. For `Member.alignas`'s lower
bound (C11 6.7.5p4). -/
def qualAlignOf (t : Target) (cs : Array Composite) (es : Array EnumInfo) : QualType → Option Nat
  | .mk ty q _ => (tyAlignOf ty).map (max · q.align)
where
  tyAlignOf : CType → Option Nat
    | .void | .function _ => none
    | .int k => some (t.intLayout k).align
    | .enum id => (es[id]?).bind fun e => if e.complete then some (t.intLayout e.compatible).align else none
    | .float k => some (t.floatLayout k).align
    | .complex k => some (t.complexLayout k).align
    | .pointer _ | .nullptr => some t.pointer.align
    | .array (.mk e q _) (.fixed _) | .array (.mk e q _) (.variable _) => (tyAlignOf e).map (max · q.align)
    | .array _ _ => none
    | .composite id => (cs[id]?).bind fun c => if c.complete then some c.align else none
    | .atomic _ _ al => if al = 0 then none else some al

def decMember (j : Json) : DecM Member := do
  let fs ← fieldsOpt j "a member" #["name", "type", "offset", "bitField", "align"]
    #["alignas", "gnuAligned", "declRange"]
  let m : Member :=
    { name := ← fld fs "name" (decOpt decStr), type := ← fld fs "type" decTypeRef,
      offset := ← fld fs "offset" decNat, bitField := ← fld fs "bitField" (decOpt decBitField),
      align := ← fld fs "align" decNat,
      alignas := ← fldD fs "alignas" none decExplicitAlign,
      gnuAligned := ← fldD fs "gnuAligned" none decExplicitAlign,
      declRange := ← fldD fs "declRange" none (some <$> decRange ·) }
  -- C11 6.7.5p2: no alignment specifier on a bit-field. A member is placed
  -- at least as aligned as its specifiers ask, packed or not (#117).
  if m.bitField.isSome && m.alignas.isSome then fail "a bit-field has an alignment specifier (alignas)"
  for n in [m.alignas, m.gnuAligned].filterMap id do
    unless n ≤ m.align do
      fail s!"a member specifies the alignment {n}, above its alignment {m.align}"
  return m

def decComposite (j : Json) : DecM Composite := do
  let fs ← fieldsOpt j "a composite" #["tag", "isUnion", "members", "size", "align", "complete",
    "hasFlexibleArray", "packed", "fileScope", "inFunction"] #["defRange", "transparentUnion", "mayAlias", "linkedForward", "linkedCompatible"]
  let c : Composite :=
         { tag := ← fld fs "tag" (decOpt decStr), isUnion := ← fld fs "isUnion" decBool,
           members := ← fld fs "members" (decArrayOf decMember), size := ← fld fs "size" decNat,
           align := ← fld fs "align" decNat, complete := ← fld fs "complete" decBool,
           hasFlexibleArray := ← fld fs "hasFlexibleArray" decBool,
           packed := ← fld fs "packed" decBool,
           fileScope := ← fld fs "fileScope" decBool,
           inFunction := ← fld fs "inFunction" decBool,
           defRange := ← fldD fs "defRange" none (some <$> decRange ·),
           transparentUnion := ← fldD fs "transparentUnion" false decBool,
           mayAlias := ← fldD fs "mayAlias" false decBool,
           linkedForward := ← fldD fs "linkedForward" #[] (decArrayOf decNat),
           linkedCompatible := ← fldD fs "linkedCompatible" #[] (decArrayOf decNat) }
  -- Linking's entry of forward declarations is incomplete and tagged.
  if !c.linkedForward.isEmpty && (c.complete || c.tag.isNone) then
    fail "a composite with linkedForward entries is complete or untagged"
  -- Linking's compatible definitions are complete.
  if !c.linkedCompatible.isEmpty && !c.complete then
    fail "a composite with linkedCompatible entries is incomplete"
  return c

def decEnumerator (j : Json) : DecM (String × Int) := do
  let fs ← fields j "an enumerator" #["name", "value"]
  return (← fld fs "name" decStr, ← fld fs "value" decInt)

def decEnumInfo (j : Json) : DecM EnumInfo := do
  let fs ← fieldsOpt j "an enum" #["tag", "compatible", "fixedUnderlying", "enumerators",
    "constantsHaveEnumType", "complete", "fileScope", "inFunction"] #["compatibleWidth", "defRange"]
  return { tag := ← fld fs "tag" (decOpt decStr),
           compatible := ← decIntKind fs "compatible" "compatibleWidth",
           fixedUnderlying := ← fld fs "fixedUnderlying" decBool,
           enumerators := ← fld fs "enumerators" (decArrayOf decEnumerator),
           constantsHaveEnumType := ← fld fs "constantsHaveEnumType" decBool,
           complete := ← fld fs "complete" decBool,
           fileScope := ← fld fs "fileScope" decBool,
           inFunction := ← fld fs "inFunction" decBool,
           defRange := ← fldD fs "defRange" none (some <$> decRange ·) }

def decAttrs (j : Json) : DecM SymbolAttrs := do
  let fs ← fields j "symbol attributes" #["sectionName", "aliasOf", "weak", "visibility", "used"]
  return { sectionName := ← fld fs "sectionName" (decOpt decStr),
           aliasOf := ← fld fs "aliasOf" (decOpt decStr), weak := ← fld fs "weak" decBool,
           visibility := ← fld fs "visibility" (decOpt (decEnum "visibility")),
           used := ← fld fs "used" decBool }

partial def decStaticInit (j : Json) : DecM StaticInit := do
  let w := "a static initialiser"
  match ← kindOf j w with
  | "scalar" => let fs ← fields j w #["kind", "e"]; return .scalar (← fld fs "e" decExpr)
  | "array" => let fs ← fields j w #["kind", "elems"]; return .array (← fld fs "elems" (decArrayOf decStaticInit))
  | "string" => let fs ← fields j w #["kind", "units"]; return .string (← fld fs "units" (decArrayOf decNat))
  | "struct" => let fs ← fields j w #["kind", "members"]; return .struct (← fld fs "members" (decArrayOf decStaticInit))
  | "union" =>
    let fs ← fields j w #["kind", "index", "init"]
    return .union (← fld fs "index" decNat) (← fld fs "init" decStaticInit)
  | "zero" => let _ ← fields j w #["kind"]; return .zero
  | k => within ".kind" (fail s!"unknown static initialiser kind \"{k}\"")

def decDataItem (j : Json) : DecM DataItem := do
  let w := "a data item"
  match ← kindOf j w with
  | "zeros" => let fs ← fields j w #["kind", "n"]; return .zeros (← fld fs "n" decNat)
  | "int" => let fs ← fields j w #["kind", "width", "value"]; return .int (← fld fs "width" decNat) (← fld fs "value" decNat)
  | "float32" => let fs ← fields j w #["kind", "bits"]; return .float32 (← fld fs "bits" (decBits 32))
  | "float64" => let fs ← fields j w #["kind", "bits"]; return .float64 (← fld fs "bits" (decBits 64))
  | "float80" => let fs ← fields j w #["kind", "bits"]; return .float80 (← fld fs "bits" (decBits 80))
  | "float128" => let fs ← fields j w #["kind", "bits"]; return .float128 (← fld fs "bits" (decBits 128))
  | "addr" => let fs ← fields j w #["kind", "symbol", "offset"]; return .addr (← fld fs "symbol" decStr) (← fld fs "offset" decInt)
  | "labelAddr" =>
    let fs ← fields j w #["kind", "function", "label"]
    return .labelAddr (← fld fs "function" decStr) (← fld fs "label" decStr)
  | k => within ".kind" (fail s!"unknown data item kind \"{k}\"")

def decGlobalInit (j : Json) : DecM GlobalInit := do
  let fs ← fieldsOpt j "an initialiser" #["typed", "flat"] #["freeFloat", "flexCount"]
  let typed ← fld fs "typed" decStaticInit
  let flat ← fld fs "flat" (decArrayOf decDataItem)
  let freeFloat ← fldD fs "freeFloat" none (some <$> decPos ·)
  let flexCount ← fldD fs "flexCount" 0 fun v => do
    let n ← decNat v
    if n == 0 then fail "flexCount is omitted when 0"
    if n > (← read).objectMax then fail "flexCount exceeds the target's largest object size"
    pure n
  let gi : GlobalInit := { typed, flat, freeFloat, flexCount }
  -- The extent of an object whose flexible array member is initialised,
  -- which its flattened items cover (`docs/AST.md`, *Static and thread
  -- storage*), is an object size too.
  if gi.flexCount != 0 then
    let size := gi.flat.foldl (fun n it => n + match it with
      | .zeros k => k | .int w _ => w | .float32 _ => 4 | .float64 _ => 8
      | .float80 _ | .float128 _ => 16 | .addr .. | .labelAddr .. => 8) 0
    if size > (← read).objectMax then
      within ".flat" (fail s!"the object's extent, {size} bytes, exceeds the target's largest object size")
  return gi

/-- A declaration's typedef names (`wSpelling`): not empty, and `params`
not empty and not without a name. -/
def decSpelling (j : Json) : DecM Spelling := do
  let fs ← fieldsOpt j "a spelling" #[] #["type", "ret", "params"]
  let sp : Spelling :=
    { type := ← fldD fs "type" none (some <$> decStr ·), ret := ← fldD fs "ret" none (some <$> decStr ·),
      params := ← fldD fs "params" #[] (decArrayOf (decOpt decStr)) }
  if sp == {} then fail "an empty spelling is omitted"
  if (fs.any (·.1 == "params")) && sp.params.all (·.isNone) then
    fail "the parameters' typedef names (params) are omitted when none has one"
  return sp

/-- A SHA-256 digest: 64 lower-case hexadecimal digits. -/
def decSha256 (j : Json) : DecM String := do
  let h ← decStr j
  unless h.length == 64 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    fail "a SHA-256 digest is 64 lower-case hexadecimal digits"
  return h

/-- A declaration's provenance (`wDeclProvenance`). -/
def decDeclProvenance (j : Json) : DecM DeclProvenance := do
  let fs ← fieldsOpt j "a declaration's provenance" #["system", "origin"] #["sha256"]
  let pv : DeclProvenance :=
    { system := ← fld fs "system" decBool, origin := ← fld fs "origin" (decEnum "provenance origin"),
      sha256 := ← fldD fs "sha256" none (some <$> decSha256 ·) }
  if pv.origin == .marker && pv.sha256.isSome then
    fail "a declaration whose provenance comes from line markers has no file hash"
  return pv

def decDeclLoc (j : Json) : DecM DeclLoc := do
  let fs ← fieldsOpt j "a declaration" #["loc", "scope", "status", "storage"]
    #["implicit", "alignas", "gnuAligned", "spelling", "provenance", "scopeStart", "scopeEnd"]
  let d : DeclLoc :=
    { loc := ← fld fs "loc" decPos, scope := ← fld fs "scope" (decEnum "declaration scope"),
      status := ← fld fs "status" (decEnum "definition status"),
      storage := ← fld fs "storage" (decEnum "storage-class specifier"),
      implicit := ← fldD fs "implicit" false decBool,
      alignas := ← fldD fs "alignas" none decExplicitAlign,
      gnuAligned := ← fldD fs "gnuAligned" none decExplicitAlign,
      spelling := ← fldD fs "spelling" {} decSpelling,
      provenance := ← fldD fs "provenance" none (some <$> decDeclProvenance ·),
      scopeStart := ← fldD fs "scopeStart" none (some <$> decPos ·),
      scopeEnd := ← fldD fs "scopeEnd" none (some <$> decPos ·) }
  -- Both are positions of tokens: lines and columns count from 1.
  for (k, e) in [("scopeStart", d.scopeStart), ("scopeEnd", d.scopeEnd)] do
    if let some e := e then
      unless e.line ≥ 1 && e.col ≥ 1 do fail s!"{k} is not a token's position (line or column 0)"
  if d.scope == .file && d.scopeEnd.isSome then
    fail "a file-scope declaration has no scope end (scopeEnd)"
  if d.implicit && (d.scopeStart.isSome || d.scopeEnd.isSome) then
    fail "an implicit declaration has no scope start or end (scopeStart, scopeEnd)"
  -- In the order of the unit (`SectionIndex.key`; in one file, by offset).
  -- Positions of two files that the sections do not order, as after
  -- linking, are not checked.
  let x := (← read).order
  let le (a b : SrcPos) : Bool := !x.ordered a b || x.le a b
  let lt (a b : SrcPos) : Bool := !x.ordered a b || x.lt a b
  if let some st := d.scopeStart then
    unless le d.loc st do
      fail "a declaration's declarator ends (scopeStart) before its identifier"
  if let some e := d.scopeEnd then
    unless lt d.loc e && d.scopeStart.all (lt · e) do
      fail "a declaration's scope ends (scopeEnd) before its identifier or its declarator"
  if d.implicit && (d.status, d.storage) != (.declaration, .none) then
    fail "an implicit declaration is a declaration without a storage-class specifier"
  if d.implicit && (d.alignas.isSome || d.gnuAligned.isSome) then
    fail "an implicit declaration specifies no alignment"
  if d.status == .tentative && (d.scope != .file || d.storage == .extern) then
    fail "a tentative definition is at file scope, without 'extern'"
  return d

/-- The declarations of an object (`GlobalVar.declLocs`): none is an
implicit declaration (of a function), and one at block scope has a
storage-class specifier (`extern`, or `static` for a lifted object). -/
def checkObjectDecls (ds : Array DeclLoc) : DecM Unit := do
  for d in ds do
    if d.implicit then fail "an object's declaration is an implicit (function) declaration"
    if d.scope == .block && d.storage == .none then
      fail "an object's block-scope declaration has no 'extern' or 'static'"

/-- The declarations of a function (`FunctionDecl.declLocs`): none is a
tentative definition (of an object), and none at block scope is `static`. -/
def checkFunctionDecls (ds : Array DeclLoc) : DecM Unit := do
  for d in ds do
    if d.status == .tentative then fail "a function's declaration is a tentative definition"
    if d.alignas.isSome then fail "a function's declaration has an alignment specifier (alignas)"
    if d.scope == .block && d.storage == .static then
      fail "a function's block-scope declaration is 'static'"

/-- An object is at least as aligned as its declarations ask. -/
def checkExplicitAlign (e : Option Nat) (align : Nat) : DecM Unit := do
  if let some n := e then
    unless n ≤ align do fail s!"explicit alignment {n} exceeds the object's alignment {align}"

def decGlobal (j : Json) : DecM GlobalVar := do
  let fs ← fieldsOpt j "an object" #["name", "symbol", "type", "linkage", "status", "threadLocal",
    "tlsModel", "align", "attrs", "init", "readOnly", "loc"] #["outputLoc", "declLocs", "explicitAlign", "common",
    "nocommon", "ownAttrs", "labelOwner"]
  let g : GlobalVar :=
    { name := ← fld fs "name" decStr, symbol := ← fld fs "symbol" decStr,
      type := ← fld fs "type" decTypeRef, linkage := ← fld fs "linkage" (decEnum "linkage"),
      status := ← fld fs "status" (decEnum "definition status"),
      threadLocal := ← fld fs "threadLocal" decBool,
      tlsModel := ← fld fs "tlsModel" (decOpt (decEnum "TLS model")),
      align := ← fld fs "align" decNat, attrs := ← fld fs "attrs" decAttrs,
      init := ← fld fs "init" (decOpt decGlobalInit), readOnly := ← fld fs "readOnly" decBool,
      loc := ← fld fs "loc" decPos,
      outputLoc := ← fldD fs "outputLoc" none (some <$> decPos ·),
      declLocs := ← fldD fs "declLocs" #[] (decArrayOf decDeclLoc),
      explicitAlign := ← fldD fs "explicitAlign" none decExplicitAlign,
      common := ← fldD fs "common" false fun v => do
        unless ← decBool v do fail "'common' is present only when true"
        pure true,
      nocommon := ← fldD fs "nocommon" false fun v => do
        unless ← decBool v do fail "'nocommon' is present only when true"
        pure true,
      ownAttrs := ← fldD fs "ownAttrs" none (some <$> decAttrs ·),
      labelOwner := ← fldD fs "labelOwner" none (some <$> decStr ·) }
  checkExplicitAlign g.explicitAlign g.align
  within ".declLocs" (checkObjectDecls g.declLocs)
  -- `explicitAlign` is at least each declaration's own (#111).
  for d in g.declLocs do
    for n in [d.alignas, d.gnuAligned].filterMap id do
      unless g.explicitAlign.any (n ≤ ·) do
        within ".declLocs" (fail s!"a declaration specifies the alignment {n}, above the object's explicitAlign {g.explicitAlign}")
  if g.common && !(g.status == .tentative && g.linkage == .external && !g.threadLocal) then
    fail "a common object is an external tentative definition that is not thread-local"
  if g.nocommon && !(g.status == .tentative && g.linkage == .external && !g.threadLocal && !g.common) then
    fail "a nocommon object is an external tentative definition that is not thread-local or common"
  return g

def decLocal (j : Json) : DecM LocalVar := do
  let fs ← fieldsOpt j "a local variable" #["name", "source", "type", "align", "loc"]
    #["explicitAlign", "asmRegister", "notRegisterable"]
  let v : LocalVar :=
    { name := ← fld fs "name" decStr, source := ← fld fs "source" decStr,
      type := ← fld fs "type" decTypeRef, align := ← fld fs "align" decNat,
      loc := ← fld fs "loc" decPos,
      explicitAlign := ← fldD fs "explicitAlign" none decExplicitAlign,
      asmRegister := ← fldD fs "asmRegister" none (some <$> decStr ·),
      notRegisterable := ← fldD fs "notRegisterable" false fun j => do
        unless ← decBool j do fail "'notRegisterable' is present only when true"
        pure true }
  checkExplicitAlign v.explicitAlign v.align
  return v

def decOuterBound (j : Json) : DecM OuterBound := do
  let fs ← fieldsOpt j "an outer bound" #["len"] #["static"]
  return { len := ← fld fs "len" decArrayLen, static := ← fldD fs "static" false decBool }

def decParam (j : Json) : DecM Param := do
  let fs ← fieldsOpt j "a parameter" #["var", "incoming"] #["fenvAccess", "outerBound"]
  return { var := ← fld fs "var" decLocal, incoming := ← fld fs "incoming" decTypeRef,
           fenvAccess := ← fldD fs "fenvAccess" false decBool,
           outerBound := ← fldD fs "outerBound" none (some <$> decOuterBound ·) }

def decBody (j : Json) : DecM FunctionBody := do
  let fs ← fields j "a function body" #["params", "locals", "knr", "body"]
  return { params := ← fld fs "params" (decArrayOf decParam),
           locals := ← fld fs "locals" (decArrayOf decLocal), knr := ← fld fs "knr" decBool,
           body := ← fld fs "body" decStmt }

def decFunction (j : Json) : DecM FunctionDecl := do
  let fs ← fieldsOpt j "a function" #["name", "symbol", "type", "linkage", "definition", "isInline",
    "noreturn", "alwaysInline", "noinline", "attrs", "align", "body", "loc"] #["outputLoc", "declLocs",
    "ownAttrs", "typeQuals"]
  let f : FunctionDecl :=
    { name := ← fld fs "name" decStr, symbol := ← fld fs "symbol" decStr,
      type := ← fld fs "type" decFunType, linkage := ← fld fs "linkage" (decEnum "linkage"),
      definition := ← fld fs "definition" (decEnum "function definition"),
      isInline := ← fld fs "isInline" decBool, noreturn := ← fld fs "noreturn" decBool,
      alwaysInline := ← fld fs "alwaysInline" decBool,
      noinline := ← fld fs "noinline" decBool, attrs := ← fld fs "attrs" decAttrs,
      align := ← fld fs "align" (decOpt decNat),
      body := ← fld fs "body" (decOpt decBody), loc := ← fld fs "loc" decPos,
      outputLoc := ← fldD fs "outputLoc" none (some <$> decPos ·),
      declLocs := ← fldD fs "declLocs" #[] (decArrayOf decDeclLoc),
      ownAttrs := ← fldD fs "ownAttrs" none (some <$> decAttrs ·),
      typeQuals := ← fldD fs "typeQuals" {} decQuals }
  within ".declLocs" (checkFunctionDecls f.declLocs)
  return f

def decTypedef (j : Json) : DecM (String × QualType) := do
  let fs ← fields j "a typedef" #["name", "type"]
  return (← fld fs "name" decStr, ← fld fs "type" decTypeRef)

def decStringData (j : Json) : DecM StringData := do
  let fs ← fieldsOpt j "a string literal object" #["symbol", "elem", "units"] #["elemWidth", "func"]
  return { symbol := ← fld fs "symbol" decStr, elem := ← decIntKind fs "elem" "elemWidth",
           units := ← fld fs "units" (decArrayOf decNat), func := ← fldD fs "func" false decBool }

/-- Check the `"capabilities"` member of a document (`capabilities`): an
array of distinct strings. Those this decoder does not know are accepted
(each is a guarantee of the producer that the decoder does not rely on);
the member is optional, as in a document written before it existed. -/
def decCapabilities (j : Json) : DecM Unit := do
  let cs ← decArrayOf decStr j
  let mut seen : Std.HashSet String := {}
  for h : i in [0:cs.size] do
    if seen.contains cs[i] then
      within s!"[{i}]" (fail s!"duplicate capability {Json.render (.str cs[i])}")
    seen := seen.insert cs[i]

/-- The capabilities of this encoder (`capabilities`) that the document
`j` declares, in that order: those a program decoded from it keeps when it
is encoded again (`encodeStringAux`). None for a document without the
member, written before it existed, and none this decoder does not know
(their members, which it ignores, would be lost). -/
def declaredCapabilities (j : Json) : Array String :=
  match j with
  | .obj top => match top.find? (·.1 == "capabilities") with
    | some (_, .arr cs) => capabilities.filter fun c => cs.contains (.str c)
    | _ => #[]
  | _ => #[]

/-- The `usedExternals` member: strings, strictly increasing (each once,
sorted by code point, `Program.usedExternals`). -/
def decUsedExternals (j : Json) : DecM (Array String) := do
  let us ← decArrayOf decStr j
  for h : i in [1:us.size] do
    if !(us[i - 1]! < us[i]) then
      within s!"[{i}]" (fail s!"{Json.render (.str us[i])} is not after {Json.render (.str us[i - 1]!)}: the symbols are sorted, each once")
  return us

/-- Decode a program. The format and version are checked first, so a
document of another version is refused with that reason. -/
def decode (j : Json) : Except DecError Program := do
  let .obj top := j | throw { id := "json.format", msg := s!"expected an object, found {describe j}" }
  let get (k : String) : Option Json := (top.find? (·.1 == k)).map (·.2)
  match get "format" with
  | some (Json.str f) =>
    if f != formatName then
      throw { id := "json.format", path := [".format"], msg := s!"not an encoded AST: format {Json.render (.str f)}, expected \"{formatName}\"" }
  | _ => throw { id := "json.format", msg := s!"not an encoded AST: no \"format\": \"{formatName}\" member" }
  match get "version" with
  | some v =>
    match v.int? with
    | some n =>
      if n != formatVersion then
        throw { id := "json.version", path := [".version"],
                msg := s!"unsupported format version {n}; this decoder reads version {formatVersion} only" }
    | none => throw { id := "json.version", path := [".version"],
                      msg := "the format version must be an integer" }
  | none => throw { id := "json.version", msg := "no \"version\" member" }
  let m : DecM Program := do
    let fs ← fieldsOpt j "a program" #["format", "version", "target", "files", "types", "composites",
      "enums", "globals", "functions", "strings", "typedefs"] #["capabilities", "fileAsms", "builtins",
      "pragmas", "sharedGlobals", "sharedFunctions", "usedExternals", "sections"]
    fldD fs "capabilities" () decCapabilities
    let target ← fld fs "target" decStr
    let files ← fld fs "files" (decArrayOf decStr)
    let sections ← withReader (fun c => { c with files }) <|
      fldD fs "sections" #[] (decArrayOf decSection)
    if let some e := sectionsError? sections then fail s!"sections: {e}"
    let order := SectionIndex.of sections
    let entries ← fld fs "types" decArr
    -- Each entry may refer only to the entries before it.
    let mut types : Array QualType := Array.mkEmpty entries.size
    for h : i in [0:entries.size] do
      let q ← within s!".types[{i}]" fun _ => decTypeEntry entries[i] { types, files, ldFormat := ldFormatOf target, objectMax := objectMaxOf target }
      types := types.push q
    withReader (fun _ => { types, files, ldFormat := ldFormatOf target, objectMax := objectMaxOf target, order }) do
      let composites ← fld fs "composites" (decArrayOf decComposite)
      let enums ← fld fs "enums" (decArrayOf decEnumInfo)
      -- Every composite and enum a type entry names exists, whether or
      -- not the rest of the program uses the type (a typedef's may not).
      for h : i in [0:types.size] do
        match types[i].ty with
        | .composite id =>
          if id ≥ composites.size then
            within s!".types[{i}].id" (fail s!"composite index {id} is out of range")
        | .enum id =>
          if id ≥ enums.size then
            within s!".types[{i}].id" (fail s!"enum index {id} is out of range")
        | _ => pure ()
      -- The completions of a linked forward declaration (`linkedForward`)
      -- are other entries, complete, not local to a function, of its kind
      -- and tag.
      for h : i in [0:composites.size] do
        let c := composites[i]
        for j in c.linkedForward do
          let ok := match composites[j]? with
            | some d => j != i && d.complete && !d.inFunction && d.isUnion == c.isUnion && d.tag == c.tag
            | none => false
          if !ok then
            within s!".composites[{i}].linkedForward" (fail s!"entry {j} is not a completion of the composite's tag")
      -- The compatible definitions of other units (`linkedCompatible`) are
      -- other entries compatible with it as C11 6.2.7p1 requires of
      -- definitions in separate units, the composites their members reach
      -- related as the table relates them (`linkedPairError?`).
      let mut S : Squash (LinkedCompatMemo enums (linkedRel composites)) := default
      for h : i in [0:composites.size] do
        let c := composites[i]
        for j in c.linkedCompatible do
          let why ← match composites[j]? with
            | some d =>
              if j == i then pure (some "the composite itself")
              else if !d.linkedCompatible.contains i then pure (some s!"it does not list {i} in turn")
              else
                let (w, S') := linkedPairError? enums (linkedRel composites) S c d
                S := S'; pure w
            | none => pure (some "out of range")
          if let some w := why then
            within s!".composites[{i}].linkedCompatible"
              (fail s!"entry {j} is not a compatible definition of the composite's kind and tag: {w}")
      -- C11 6.7.5p4: a member's `_Alignas` does not reduce the alignment of
      -- its type (of its element type, for a flexible array member), on a
      -- target the decoder knows (the checker refuses the others).
      if let some t := Target.byName? target then
        for h : ci in [0:composites.size] do
          for h' : mi in [0:composites[ci].members.size] do
            let m := composites[ci].members[mi]
            let some n := m.alignas | continue
            let ty := match m.type with
              | .mk (.array e .incomplete) _ _ => e
              | q => q
            if let some a := qualAlignOf t composites enums ty then
              unless a ≤ n do
                within s!".composites[{ci}].members[{mi}]"
                  (fail s!"alignas {n} is below the alignment {a} of the member's type")
      return { target, composites, enums,
               globals := ← fld fs "globals" (decArrayOf decGlobal),
               functions := ← fld fs "functions" (decArrayOf decFunction),
               strings := ← fld fs "strings" (decArrayOf decStringData),
               typedefs := ← fld fs "typedefs" (decArrayOf decTypedef),
               fileAsms := ← fldD fs "fileAsms" #[] (decArrayOf decFileAsm),
               builtins := ← fldD fs "builtins" #[] (decArrayOf fun v =>
                 match builtinOfJson v (ignoreUnknown := true) with | .ok d => pure d | .error e => fail e),
               pragmas := ← fldD fs "pragmas" #[] (decArrayOf decPragma),
               sharedGlobals := ← fldD fs "sharedGlobals" #[] (decArrayOf decGlobal),
               sharedFunctions := ← fldD fs "sharedFunctions" #[] (decArrayOf decFunction),
               usedExternals := ← fldD fs "usedExternals" #[] decUsedExternals,
               sections }
  m { types := #[], files := #[] }

/-- Parse and decode a document. A syntax error has the identifier
`json.parse`. -/
def decodeBytes (bs : ByteArray) : Except DecError Program :=
  match Json.parseBytes bs with
  | .error e => .error { id := "json.parse", msg := e }
  | .ok j => decode j

def decodeString (s : String) : Except DecError Program := decodeBytes s.toUTF8

/-- `decodeBytes`, with the capabilities the document declares that the
program keeps (`declaredCapabilities`), to encode it again with. -/
def decodeBytesWithCapabilities (bs : ByteArray) : Except DecError (Program × Array String) :=
  match Json.parseBytes bs with
  | .error e => .error { id := "json.parse", msg := e }
  | .ok j => return (← decode j, declaredCapabilities j)

/-- Where two programs differ, roughly: the first table entry, object or
function that is not equal, for messages. -/
def firstDifference (p q : Program) : Option String :=
  let arr {α} [BEq α] (name : String) (a b : Array α) : Option String :=
    if a.size != b.size then some s!"{name}: {a.size} entries against {b.size}"
    else (List.range a.size).find? (fun i => a[i]? != b[i]?) |>.map (s!"{name}[{·}]")
  if p.target != q.target then some "target"
  else arr "composites" p.composites q.composites <|> arr "enums" p.enums q.enums <|>
    arr "globals" p.globals q.globals <|> arr "functions" p.functions q.functions <|>
    arr "strings" p.strings q.strings <|> arr "typedefs" p.typedefs q.typedefs <|>
    arr "fileAsms" p.fileAsms q.fileAsms <|> arr "builtins" p.builtins q.builtins <|>
    arr "pragmas" p.pragmas q.pragmas <|> arr "sharedGlobals" p.sharedGlobals q.sharedGlobals <|>
    arr "sharedFunctions" p.sharedFunctions q.sharedFunctions <|>
    arr "usedExternals" p.usedExternals q.usedExternals <|>
    arr "sections" p.sections q.sections

/-- Encode `p`, decode the text, and check that the result is `p`
(`ProgramEq.progEq`, which implies equality, `ProgramEq.progEq_sound`, in
time linear in the programs' sizes in memory: the decoded program shares
no type node with `p`, and the derived `BEq` compares types as trees,
issue #298). Returns the text. -/
def roundTrip (p : Program) : Except String String := do
  let s := encodeString p
  match decodeString s with
  | .error e => throw s!"the encoding does not decode: {e}"
  | .ok q =>
    if ProgramEq.progEq q p then return s
    throw s!"decoding the encoding gives a different program (at {(firstDifference p q).getD "?"})"

end LeanCFrontend.Ast.JsonCodec
