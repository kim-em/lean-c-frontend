/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Json
import LeanCFrontend.TypedSource.Basic
import LeanCFrontend.TypedSource.Same

/-!
# The JSON encoding of the typed source tree

`--emit=typed-json` writes a `TypedSource.Program` (PLAN.md, *Staged
elaboration*) as the AST's encoding (`Ast.JsonCodec`) writes an
`Ast.Program`, with these differences (`docs/AST.md`, *The typed source
tree*, and the JSON Schema `docs/typed-source.schema.json`):

* the `format` member is `"cfrontend/typed-source"` (version 1, which
  changes in place as the AST's does, decision 36), followed, as in the
  AST's, by `version` and `capabilities` (`Ast.JsonCodec.capabilities`);
* every expression has a `span` member after `loc`, its first and last
  token (`[first, last]`), and a `paren` node has the member `e`;
* `earlyAtomics` is written only when true;
* in the lowering (`value`) of an atomic compound assignment, which holds
  its operands as written again, an expression that is one of them is
  written as `{"kind":"compoundOperand","operand":"lhs"}` (or `"rhs"`),
  and decoded as that operand, the same value in memory (#660: written in
  full, they doubled the encoding at each nested assignment).

`decodeString` inverts `encodeString` (`roundTrip`; the test suite checks
it). A typed source tree's target is written by name and read back as the
`Target` of that name.
-/

namespace LeanCFrontend.TypedSource.JsonCodec

open Std
open LeanCFrontend.Ast hiding Expr ExprNode InitStep Stmt FunctionBody FunctionDecl Program
open LeanCFrontend.Ast.JsonCodec hiding formatName formatVersion nodeKind wExpr wNode wInitStep wStmt
  wBody wFunction encodeStringAux decExpr decNode decInitStep decStmt decBody decFunction decode
  decodeBytes decodeString roundTrip encodeChecked encode decodeBytesWithCapabilities
open LeanCFrontend.TypedSource

/-- The `format` member of an encoded typed source tree. -/
def formatName : String := "cfrontend/typed-source"

/-- The version of the encoding. -/
def formatVersion : Nat := 1

def wSpan (s : Span) : EncM Unit := do
  raw "["; wNat s.first; raw ","; wNat s.last; raw "]"

def decSpan (j : Json) : DecM Span := do
  let a ← decArr j
  if h : a.size = 2 then
    let first ← within "[0]" (decNat a[0])
    let last ← within "[1]" (decNat a[1])
    unless first < 2 ^ 32 && last < 2 ^ 32 do fail "a token index of a span is below 2^32"
    return Span.ofPair first last
  else fail s!"expected a span [first, last], found an array of {a.size} elements"

/-- The constructor name of a node. -/
def nodeKind : ExprNode → String
  | .paren .. => "paren" | .sizeofExpr .. => "sizeofExpr" | .offsetof .. => "offsetof"
  | .typesCompatible .. => "typesCompatible" | .alignofExpr .. => "alignofExpr" | .unevaluatedBounds .. => "unevaluatedBounds" | .folded .. => "folded" | .foldedArgs .. => "foldedArgs" | .extension .. => "extension" | .plus .. => "plus" | .calleeWrappers .. => "calleeWrappers" | .staticCompoundLit .. => "staticCompoundLit" | .realImag .. => "realImag" | .generic .. => "generic" | .builtinCall .. => "builtinCall" | .atomicCompound .. => "atomicCompound" | .atomicOp .. => "atomicOp" | .vlaSizeofExpr .. => "vlaSizeofExpr" | .var .. => "var" | .intConst .. => "intConst" | .enumConst .. => "enumConst" | .floatConst .. => "floatConst"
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
  | .vmTypeName .. => "vmTypeName"
  | .call .. => "call" | .builtin .. => "builtin"
  | .vaArg .. => "vaArg" | .compoundLit .. => "compoundLit" | .stmtExpr .. => "stmtExpr"
  | .stmtExprValue .. => "stmtExprValue" | .vaListCopy .. => "vaListCopy"
  | .atomicLoad .. => "atomicLoad" | .atomicStore .. => "atomicStore"
  | .atomicExchange .. => "atomicExchange" | .atomicRMW .. => "atomicRMW"
  | .atomicCompareExchange .. => "atomicCompareExchange" | .atomicFence .. => "atomicFence"
  | .atomicSignalFence .. => "atomicSignalFence"

/-- The declaration of an automatic object (`LocalDecl`): the object, its
index and, only when false, `inBlock`, and only when true, `vmScope`. -/
def wDecl (d : LocalDecl) : EncM Unit := do
  openObj "var"; wLocal d.var; key "index"; wNat d.index
  if !d.inBlock then key "inBlock"; wBool false
  if d.vmScope then key "vmScope"; wBool true
  close

/-- A pointer constant (`PtrConst`), as the data item that holds it. -/
def wPtrConst : PtrConst → EncM Unit
  | .int v => do kindObj "int"; key "value"; wInt v; close
  | .addr s off => do kindObj "addr"; key "symbol"; wStr s; key "offset"; wInt off; close
  | .label f l => do kindObj "labelAddr"; key "function"; wStr f; key "label"; wStr l; close

/-- The name of the operand at `i` of an atomic compound assignment, its
object `lhs` and its operand `rhs` (`ExprNode.atomicCompound`). -/
def operandName (i : Nat) : String := if i == 0 then "lhs" else "rhs"

mutual
/-- An expression; in the lowering of an atomic compound assignment, whose
operands as written are `ru` (`lhs`, then `rhs` if it has one), an
expression that is one of them, by address first and then exactly
(`sameExprC` with `wr`, as `Reuse.find?` finds them), is written as a
`compoundOperand` naming it (#660): the lowering holds the operands again,
the same values in memory (`Elab.Body.assignment`), and writing them out
in full there doubled the encoding at each nested assignment. -/
partial def wExpr (x : Expr) (ru : Array Expr := #[]) : EncM Unit := do
  if let some i := ru.findIdx? (fun o => (sameExprC true x o).1) then
    kindObj "compoundOperand"; key "operand"; wStr (operandName i); close
  else
  match x with
  | .mk node ty cat loc sp => do
    match node with
    | .floatConst v => noteFloat ty [v] loc
    | .complexConst re im => noteFloat ty [re, im] loc
    | .builtinCall _ _ _ (.floatConst v) => noteFloat ty [v] loc
    | _ => pure ()
    kindObj (nodeKind node); key "type"; typeRef ty; key "cat"; wEnum cat; key "loc"; wPos loc
    key "span"; wSpan sp
    match node with
    | .paren x inner => do key "e"; wExpr (x.nestParens sp inner) ru
    | _ => wNode node ru
    close

/-- The fields of a node, in the lowering of an atomic compound
assignment whose operands are `ru` (`wExpr`). -/
partial def wNode (n : ExprNode) (ru : Array Expr) : EncM Unit := do
  let e (k : String) (x : Expr) : EncM Unit := do key k; wExpr x ru
  let nat (k : String) (v : Nat) : EncM Unit := do key k; wNat v
  let bool (k : String) (v : Bool) : EncM Unit := do key k; wBool v
  -- `fenvAccess`, written only when set.
  let fenv (v : Bool) : EncM Unit := if v then bool "fenvAccess" true else pure ()
  let buffer (v : Bool) : EncM Unit := if v then bool "buffer" true else pure ()
  match n with
  | .paren x _ => e "e" x
  | .sizeofExpr o v => do e "operand" o; e "value" v
  | .offsetof t ds xs v => do
    key "operand"; typeRef t
    key "designators"; wArr ds fun d => match d with
      | .member n p sp => do
        kindObj "member"; key "name"; wStr n
        key "path"; wArr p fun (c, i) => do openObj "composite"; wNat c; key "index"; wNat i; close
        key "span"; wSpan sp; close
      | .index i sp => do kindObj "index"; key "value"; wInt i; key "span"; wSpan sp; close
    key "indices"; wArr xs (wExpr · ru); e "value" v
  | .typesCompatible a b ab bb v => do
    let bounds (k : String) (bs : Array (String × Expr)) : EncM Unit := do
      key k; wArr bs fun (n, x) => do openObj "bound"; wStr n; key "size"; wExpr x ru; close
    key "a"; typeRef a; key "b"; typeRef b; bounds "aBounds" ab; bounds "bBounds" bb; e "value" v
  | .alignofExpr o v => do e "operand" o; e "value" v
  | .unevaluatedBounds bs x => do
    key "bounds"; wArr bs fun (n, x) => do openObj "bound"; wStr n; key "size"; wExpr x ru; close
    e "e" x
  | .folded w v => do e "written" w; e "value" v
  | .foldedArgs as x => do key "args"; wArr as (wExpr · ru); e "e" x
  | .extension x | .plus x | .staticCompoundLit x => e "e" x
  | .calleeWrappers ws x => do
    key "wrappers"; wArr ws fun (k, s) => do kindObj k; key "span"; wSpan s; close
    e "e" x
  | .realImag i x => do key "imag"; wBool i; e "e" x
  | .generic c x ts os i => do
    e "control" c
    -- Each association in order, the selected one at `i`.
    let es := ((os.extract 0 i).push x) ++ os.extract i os.size
    key "associations"
    wArr (ts.zip es) fun (t, x) => do openObj "type"; wOpt typeRef t; key "e"; wExpr x ru; close
    nat "selected" i
  | .builtinCall name args un l => do
    key "name"; wStr name; key "args"; wArr args (wExpr · ru); key "unevaluated"; wArr un (wExpr · ru)
    key "lowering"
    match l with
    | .arg none => do kindObj "arg"; close
    | .arg (some (k, c, fe)) => do
      kindObj "conv"; key "convKind"; wEnum k; key "fromCast"; wBool c; key "fenvAccess"; wBool fe; close
    | .sequencedArg none none => do kindObj "sequencedArg"; close
    | .sequencedArg (some (k, c, fe)) none => do
      kindObj "sequencedConv"; key "convKind"; wEnum k; key "fromCast"; wBool c; key "fenvAccess"; wBool fe; close
    | .sequencedArg none (some d) => do kindObj "valueFirstArg"; key "temp"; wDecl d; close
    | .sequencedArg (some (k, c, fe)) (some d) => do
      kindObj "valueFirstConv"; key "convKind"; wEnum k; key "fromCast"; wBool c; key "fenvAccess"; wBool fe
      key "temp"; wDecl d; close
    | .intConst v => do kindObj "intConst"; key "value"; wInt v; close
    | .floatConst b => do kindObj "floatConst"; key "bits"; wFloatBits b; close
    | .libCall v d c => do
      kindObj "libCall"; key "fn"; wVarRef v; key "declared"; funType d; key "called"; funType c; close
    | .atomic a => do kindObj "atomic"; key "value"; wAtomic a ru; close
  -- (The operands, then the lowering, which holds them again: each
  -- written once, the lowering naming them, #660.)
  | .atomicCompound o l r a => do
    key "op"; wStr o; e "lhs" l; key "rhs"; wOpt (wExpr · ru) r
    key "value"; wAtomic a (#[l] ++ r.toArray)
  | .atomicOp a => do key "value"; wAtomic a ru
  | .vlaSizeofExpr o sz ev => do e "operand" o; e "size" sz; bool "evaluate" ev
  | .var v => do key "v"; wVarRef v
  | .intConst v => do key "value"; wInt v
  | .enumConst n v => do key "name"; wStr n; key "value"; wInt v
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
  | .vmTypeName pre x => do key "bounds"; wArr pre wStmt; e "e" x
  | .call f args ft g => do
    e "fn" f; key "args"; wArr args (wExpr · ru); key "fnType"; funType ft
    -- Optional, written only when true (#228).
    if g then bool "generated" true
  | .builtin b args n fe => do key "b"; wBuiltin b; key "args"; wArr args (wExpr · ru); key "name"; wStr n; fenv fe
  | .vaArg ap => e "ap" ap
  | .compoundLit n init d => do
    key "name"; wStr n; key "init"; wInit init
    -- Optional, omitted when absent.
    if let some d := d then key "decl"; wDecl d
  | .stmtExpr sc body v => do key "scope"; wNat sc; key "body"; wArr body wStmt; key "value"; wOpt (wExpr · ru) v
  | .stmtExprValue x d after => do e "e" x; key "temp"; wDecl d; key "after"; wArr after wStmt
  | .vaListCopy x d => do e "e" x; key "temp"; wDecl d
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

/-- An atomic operation as typing resolved it (`AtomicLowering`), in the
lowering of an atomic compound assignment whose operands are `ru`
(`wExpr`). -/
partial def wAtomic (a : AtomicLowering) (ru : Array Expr) : EncM Unit := do
  let e (k : String) (x : Expr) : EncM Unit := do key k; wExpr x ru
  let fn (k : String) (f : LibFn) : EncM Unit := do
    key k; openObj "fn"; wVarRef f.fn; key "declared"; funType f.declared; key "called"; funType f.called; key "generated"; wBool f.generated; close
  let ord (k : String) (o : AtomicOrder) : EncM Unit := do
    key k
    match o with
    | .const o => do kindObj "const"; key "order"; wEnum o; close
    | .runtime x => do kindObj "runtime"; key "e"; wExpr x ru; close
  let nat (k : String) (v : Nat) : EncM Unit := do key k; wNat v
  let str (k : String) (v : LocalDecl) : EncM Unit := do key k; wDecl v
  -- Written only when there is one.
  let optStr (k : String) (v : Option LocalDecl) : EncM Unit := match v with
    | some v => str k v
    | none => pure ()
  match a with
  | .native x => do kindObj "native"; e "e" x
  | .libCall f args => do kindObj "libCall"; fn "fn" f; key "args"; wArr args (wExpr · ru)
  | .load f p sz o t => do kindObj "load"; fn "fn" f; e "ptr" p; nat "size" sz; ord "order" o; str "tmp" t
  | .store f p v sz o t value => do
    kindObj "store"; fn "fn" f; e "ptr" p; e "val" v; nat "size" sz; ord "order" o; str "temp" t
    key "value"; wBool value
  | .exchange f p v sz o t1 t2 => do
    kindObj "exchange"; fn "fn" f; e "ptr" p; e "val" v; nat "size" sz; ord "order" o; str "temp" t1
    str "tmp" t2
  | .compareExchange f p x d sz so fo t => do
    kindObj "compareExchange"; fn "fn" f; e "ptr" p; e "expected" x; e "desired" d; nat "size" sz
    ord "success" so; ord "failure" fo; str "temp" t
  | .rmwLoop l c op obj v old o sz be ot pt vt t1 t2 => do
    kindObj "rmwLoop"; fn "load" l; fn "cas" c; key "op"; wRMWOp op; e "obj" obj; e "val" v
    key "fetchOld"; wBool old; ord "order" o; nat "size" sz; key "byElements"; wBool be
    optStr "orderTmp" ot; optStr "ptrTmp" pt; optStr "valTmp" vt; str "old" t1; str "new" t2
  | .syncCas obj old new wb t lib => do
    kindObj "syncCas"; e "obj" obj; e "old" old; e "new" new; key "writeBack"; wBool wb; str "temp" t
    if let some (f, sz, t2) := lib then
      key "lib"; openObj "size"; wNat sz; fn "fn" f; str "temp" t2; close
  | .syncValLoop l c p d sz dt v eq => do
    kindObj "syncValLoop"; fn "load" l; fn "cas" c; e "ptr" p; e "desired" d; nat "size" sz
    optStr "desiredTmp" dt; str "tmp" v; e "eq" eq
  | .unseq ops inner => do
    kindObj "unseq"
    key "ops"; wArr ops fun (x, t) => do openObj "e"; wExpr x ru; optStr "tmp" t; close
    key "inner"; wAtomic inner ru
  | .withPre pre inner => do kindObj "withPre"; e "pre" pre; key "inner"; wAtomic inner ru
  close

/-- An initialiser as written (`Init`): a list's items with their
designators, paths and initialisers, `overridden` and `noop` each
written only when true (`ItemUse`), a folded scalar's pointer constant
omitted when absent. -/
partial def wInit : Init → EncM Unit
  | .none => kindOnly "none"
  | .empty k l sp => do kindObj "empty"; key "key"; wNat k; key "loc"; wPos l; key "span"; wSpan sp; close
  | .compound t l sp i => do
    kindObj "compound"; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp
    key "init"; wInit i; close
  | .expr e k => do kindObj "expr"; key "e"; wExpr e; key "key"; wNat k; close
  | .scalar e v p k => do
    kindObj "scalar"; key "e"; wExpr e; key "value"; Ast.JsonCodec.wExpr v
    if let some p := p then key "pointer"; wPtrConst p
    key "key"; wNat k; close
  | .rangeValue t e k => do kindObj "rangeValue"; key "temp"; wDecl t; key "e"; wExpr e; key "key"; wNat k; close
  | .steps ss => do kindObj "steps"; key "steps"; wArr ss wInitStep; close
  | .string e us k => do kindObj "string"; key "e"; wExpr e; key "units"; wUnits us; key "key"; wNat k; close
  | .list items l sp => do
    kindObj "list"; key "loc"; wPos l; key "span"; wSpan sp; key "items"
    wArr items fun (.mk ds p x o isp dl) => do
      openObj "designators"
      wArr ds fun
        | .member n l sp => do
          kindObj "member"; key "name"; wStr n; key "loc"; wPos l; key "span"; wSpan sp; close
        | .index e v sp => do kindObj "index"; key "e"; wExpr e; key "value"; wNat v; key "span"; wSpan sp; close
        | .range lo hi a b sp => do
          kindObj "range"; key "lo"; wExpr lo; key "hi"; wExpr hi; key "loValue"; wNat a
          key "hiValue"; wNat b; key "span"; wSpan sp; close
      key "path"; wArr p fun (lo, hi) => do openObj "lo"; wNat lo; key "hi"; wNat hi; close
      key "init"; wInit x
      key "span"; wSpan isp
      if let some dl := dl then key "designatorList"; wSpan dl
      match o with
      | .live => pure ()
      | .overridden => key "overridden"; wBool true
      | .noop => key "noop"; wBool true
      close
    close

partial def wInitStep : InitStep → EncM Unit
  | .store p v => do kindObj "store"; key "path"; wPath p; key "value"; wExpr v; close
  | .zero p => do kindObj "zero"; key "path"; wPath p; close
  | .string p us n => do
    kindObj "string"; key "path"; wPath p; key "units"; wUnits us; key "count"; wNat n; close

partial def wStmt : Stmt → EncM Unit
  | .expr e => do kindObj "expr"; key "e"; wExpr e; close
  | .init n steps => do kindObj "init"; key "name"; wStr n; key "steps"; wArr steps wInitStep; close
  | .initObject n t i => do
    kindObj "initObject"; key "name"; wStr n; key "type"; typeRef t; key "init"; wInit i; close
  | .block sc body => do kindObj "block"; key "scope"; wNat sc; key "body"; wArr body wStmt; close
  | .seq body => do kindObj "seq"; key "body"; wArr body wStmt; close
  | .declare d => do kindObj "declare"; key "decl"; wDecl d; close
  | .ite c t e => do
    -- (`null` when no `else` is written, #527.)
    kindObj "ite"; key "c"; wExpr c; key "t"; wStmt t; key "e"; wOpt wStmt e; close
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
  | .vlaBound b e d => do
    kindObj "vlaBound"; key "bound"; wStr b; key "size"; wExpr e
    -- Optional, omitted when absent.
    if let some d := d then key "decl"; wDecl d
    close
  | .typeofOperand o v => do kindObj "typeofOperand"; key "operand"; wExpr o; key "value"; wExpr v; close
  | .vlaAlloc n e al => do
    kindObj "vlaAlloc"; key "name"; wStr n; key "size"; wExpr e; key "align"; wNat al; close
  | .vlaObject n t sz al l => do
    kindObj "vlaObject"; key "name"; wStr n; key "type"; typeRef t; key "elemSize"; wNat sz
    key "align"; wNat al; key "loc"; wPos l; close
  | .vmStatic n t => do kindObj "vmStatic"; key "symbol"; wStr n; key "type"; typeRef t; close
  | .typedef n t => do kindObj "typedef"; key "name"; wStr n; key "type"; typeRef t; close
  | .asm a outs ins => do
    kindObj "asm"; key "info"; wAsmInfo a; key "outputs"; wArr outs wExpr; key "inputs"; wArr ins wExpr
    close
  | .pragma p => do kindObj "pragma"; key "directive"; wPragma p; close
end

/-- The initialiser of an object with static storage (`StaticObjInit`):
`freeFloat` and `flexCount` are omitted when absent. -/
def wStaticObjInit (oi : StaticObjInit) : EncM Unit := do
  openObj "init"; wInit oi.init
  if let some l := oi.freeFloat then key "freeFloat"; wPos l
  if oi.flexCount != 0 then key "flexCount"; wNat oi.flexCount
  close

/-- The kind of a kept constant expression's site (`ConstSite`). -/
def constSiteKind : ConstSite → String
  | .enumerator .. => "enumerator" | .arrayBound => "arrayBound" | .bitWidth _ => "bitWidth"
  | .alignas => "alignas" | .alignasType => "alignasType" | .aligned => "aligned"
  | .staticAssert => "staticAssert"
  | .caseLabel => "caseLabel" | .caseLow => "caseLow" | .caseHigh => "caseHigh"

/-- A kept constant expression (`ConstExpr`): `kind`, its site's, then the
site's fields (`enum` and `name` of an enumerator, `member` of a bit-field,
`null` for an unnamed one), the expression `e` and its folded `value`. -/
def wConstExpr (c : ConstExpr) : EncM Unit := do
  kindObj (constSiteKind c.site)
  match c.site with
  | .enumerator id n => do key "enum"; wNat id; key "name"; wStr n
  | .bitWidth m => do key "member"; wStrOpt m
  | _ => pure ()
  key "e"; wExpr c.expr; key "value"; wInt c.value
  close

/-- A written part (`WrittenPart`): `kind` (`prototypeBound` with `bound`,
`size`, `scope`, a span, and `count`, `prototypeParams` with `span`,
`params`, each with `name` and `type`, and `outer`, `null` for none or
with `scope` and `count`, `attrExpr` with
`attribute`, `index`, `e` and `value`, `null` when it is not an integer
constant, `attrName` with `attribute`, `index`, `name`, `wrappers`,
each with `kind` and `span`, `loc` and `span`, `star` with `loc` and
`span`, `vlaDeclarator` with `bound`, `null` for `[*]`, `loc` and `span`,
`typeofType` with `unqual`, `type`, `loc` and `span`, `text`
with `owner`, `index`, `value`, `loc` and `span`, `boundSize`
with `bound` and `size`, `boundAssign` with `bound`, `written`, each
with `kind` and `span`, `loc` and `span`, `typeName` with `type`, `loc`
and `span`, `parens` with `spans`, `atomicBase`, `modeBase`,
`voidParam` or `declaredType` with `type`, `loc` and `span`, or `param`
with `name`, `null` for none, `type`, `adjusted`, `static`, `loc` and
`span`). -/
def wWrittenPart : WrittenPart → EncM Unit
  | .prototypeBound b x sc n => do
    kindObj "prototypeBound"; key "bound"; wStr b; key "size"; wExpr x
    key "scope"; wSpan sc; key "count"; wNat n; close
  | .prototypeParams sp ps o => do
    kindObj "prototypeParams"; key "span"; wSpan sp
    key "params"; wArr ps fun (n, t) => do openObj "name"; wStr n; key "type"; typeRef t; close
    key "outer"; wOpt (fun (sc, n) => do openObj "scope"; wSpan sc; key "count"; wNat n; close) o
    close
  | .attrExpr a i x v => do
    kindObj "attrExpr"; key "attribute"; wStr a; key "index"; wNat i; key "e"; wExpr x
    key "value"; wOpt wInt v; close
  | .attrName a i n ws l sp => do
    kindObj "attrName"; key "attribute"; wStr a; key "index"; wNat i; key "name"; wStr n
    key "wrappers"; wArr ws fun (k, s) => do kindObj k; key "span"; wSpan s; close
    key "loc"; wPos l; key "span"; wSpan sp; close
  | .star l sp => do
    kindObj "star"; key "loc"; wPos l; key "span"; wSpan sp; close
  | .vlaDeclarator b l sp => do
    kindObj "vlaDeclarator"; key "bound"; wStrOpt b; key "loc"; wPos l; key "span"; wSpan sp; close
  | .typeofType u t l sp => do
    kindObj "typeofType"; key "unqual"; wBool u; key "type"; typeRef t
    key "loc"; wPos l; key "span"; wSpan sp; close
  | .boundSize b x => do
    kindObj "boundSize"; key "bound"; wStr b; key "size"; wExpr x; close
  | .typeName n t l sp => do
    kindObj "typeName"; key "name"; wStrOpt n; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp
    close
  | .atomicBase t l sp => do
    kindObj "atomicBase"; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp; close
  | .modeBase t l sp => do
    kindObj "modeBase"; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp; close
  | .voidParam t l sp => do
    kindObj "voidParam"; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp; close
  | .declaredType t l sp => do
    kindObj "declaredType"; key "type"; typeRef t; key "loc"; wPos l; key "span"; wSpan sp; close
  | .param n t a st l sp => do
    kindObj "param"; key "name"; wStrOpt n; key "type"; typeRef t; key "adjusted"; typeRef a
    key "static"; wBool st; key "loc"; wPos l; key "span"; wSpan sp; close
  | .parens sps => do
    kindObj "parens"; key "spans"; wArr sps wSpan; close
  | .boundAssign b ws l sp => do
    kindObj "boundAssign"; key "bound"; wStr b
    key "written"; wArr ws fun (k, s) => do kindObj k; key "span"; wSpan s; close
    key "loc"; wPos l; key "span"; wSpan sp; close
  | .text o i v l sp => do
    kindObj "text"; key "owner"; wStr o; key "index"; wNat i; key "value"; wStr v
    key "loc"; wPos l; key "span"; wSpan sp; close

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
  key "knr"; wBool b.knr; key "body"; wStmt b.body; key "start"; wPos b.start; key "ret"; typeRef b.ret
  -- Optional, omitted when empty.
  if !b.addressTaken.isEmpty then key "addressTaken"; wStrs b.addressTaken
  if !b.typeofOperands.isEmpty then key "typeofOperands"; wArr b.typeofOperands wExpr
  if !b.constExprs.isEmpty then key "constExprs"; wArr b.constExprs wConstExpr
  if !b.writtenParts.isEmpty then key "writtenParts"; wArr b.writtenParts wWrittenPart
  close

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

/-- The encoding of a program as text (compact, with a final newline), its
`textDepth`, and the first floating constant whose format is not its type's
(`EncState.badFloat`). `caps`: the capabilities the document declares, as
for the AST's (`Ast.JsonCodec.encodeStringAux`). -/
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
    -- Optional too, omitted when no object has an initialiser.
    if p.globalInits.any (·.isSome) then key "globalInits"; wArr p.globalInits (wOpt wStaticObjInit)
    if p.sharedGlobalInits.any (·.isSome) then
      key "sharedGlobalInits"; wArr p.sharedGlobalInits (wOpt wStaticObjInit)
    -- Optional too, omitted when empty: the operands of `typeof` not
    -- evaluated.
    if !p.typeofOperands.isEmpty then key "typeofOperands"; wArr p.typeofOperands wExpr
    -- Optional too, omitted when empty: the integer constant expressions
    -- as written whose values the AST holds folded.
    if !p.constExprs.isEmpty then key "constExprs"; wArr p.constExprs wConstExpr
    -- Optional too, omitted when empty: the parts of declarations and type
    -- names as written that the AST does not hold.
    if !p.writtenParts.isEmpty then key "writtenParts"; wArr p.writtenParts wWrittenPart
    -- Optional too, omitted when empty: what typing made for expressions
    -- checked but not evaluated (`SourceOnly`).
    if !p.sourceOnly.isEmpty then
      let so := p.sourceOnly
      key "sourceOnly"
      openObj "composites"; wArr so.composites wComposite
      key "enums"; wArr so.enums wEnumInfo
      key "strings"; wArr so.strings wStringData
      key "globals"; wArr so.globals wGlobal
      key "globalInits"; wArr so.globalInits (wOpt wStaticObjInit)
      key "functions"; wArr so.functions wFunction
      key "locals"; wArr so.locals wLocal
      close
    if p.earlyAtomics then key "earlyAtomics"; wBool true
    -- Optional too, omitted when empty: the external symbols used.
    if !p.usedExternals.isEmpty then key "usedExternals"; wArr p.usedExternals wStr
    -- Optional too, omitted when empty: the order of the positions of
    -- different files (`Ast.Program.sections`).
    -- Optional too, omitted when empty: the `gnu_inline` definitions a
    -- later definition replaced.
    if !p.replacedFunctions.isEmpty then key "replacedFunctions"; wArr p.replacedFunctions wFunction
    if !p.sections.isEmpty then
      key "sections"; wArr p.sections fun (f, o) => do
        let i ← fileId f
        opened; raw "["; wNat i; raw ","; wNat o; closed; raw "]"
    close
  let ((), st) := body.run { cold := { ldFormat := p.target.floatFormat .longDouble } }
  let head := Json.renderString
    ("{\"format\":\"" ++ formatName ++ "\",\"version\":" ++ toString formatVersion ++ capabilitiesText caps ++
      ",\"target\":")
    p.target.name
  let head := Json.renderTo (head ++ ",\"files\":") (.arr (st.files.map .str))
  (head ++ ",\"types\":[" ++ st.types ++ "]" ++ st.out ++ "\n", st.deepest, st.badFloat <|> st.badWidth)


/-- The encoding of a typed source tree as text, refused as
`Ast.JsonCodec.encodeChecked` refuses a program, and refused as well when
the tree's target is not a built-in target in every fact
(`Target.sameFacts`, as `Env.toJson` checks): the target is written by
name, and decoding gives the built-in target of that name. -/
def encodeChecked (t : Program) (caps : Array String := capabilities) : Except String String :=
  match Target.byName? t.target.name with
  | none => .error s!"cannot encode the target '{t.target.name}', which is not a built-in target"
  | some b =>
  if !b.sameFacts t.target then
    .error s!"cannot encode the target '{t.target.name}', which differs from the built-in target of that name"
  else
  let (s, d, bad) := encodeStringAux t caps
  if let some why := bad then .error s!"cannot encode {why}" else
  let lim : Json.Limits := {}
  if d > lim.maxDepth then
    .error s!"the JSON encoding nests {d} levels of arrays and objects, more than the {lim.maxDepth} the decoder accepts"
  else .ok s

/-- The encoding of a typed source tree as text, compact, with a final
newline. -/
def encodeString (t : Program) : String := (encodeStringAux t).1

/-! ## Decoding -/

/-- The declaration of an automatic object (`wDecl`). -/
def decDecl (j : Json) : DecM LocalDecl := do
  let fs ← fieldsOpt j "a declaration" #["var", "index"] #["inBlock", "vmScope"]
  return { var := ← fld fs "var" decLocal, index := ← fld fs "index" decNat,
           inBlock := ← fldD fs "inBlock" true decBool, vmScope := ← fldD fs "vmScope" false decBool }

/-- A pointer constant (`wPtrConst`). -/
def decPtrConst (j : Json) : DecM PtrConst := do
  let w := "a pointer constant"
  match ← kindOf j w with
  | "int" => let fs ← fields j w #["kind", "value"]; return .int (← fld fs "value" decInt)
  | "addr" =>
    let fs ← fields j w #["kind", "symbol", "offset"]
    return .addr (← fld fs "symbol" decStr) (← fld fs "offset" decInt)
  | "labelAddr" =>
    let fs ← fields j w #["kind", "function", "label"]
    return .label (← fld fs "function" decStr) (← fld fs "label" decStr)
  | k => within ".kind" (fail s!"unknown pointer constant kind \"{k}\"")

mutual
/-- An expression (`wExpr`); in the lowering of an atomic compound
assignment whose operands, decoded, are `ru` (`lhs`, then `rhs` if it has
one), a `compoundOperand` is the operand it names, the same value in
memory, as typing shares it (#660). Elsewhere one is refused. -/
partial def decExpr (j : Json) (valueOk : Bool := false) (ru : Array Expr := #[]) : DecM Expr := do
  let k ← kindOf j "an expression"
  if k == "compoundOperand" then
    let fs ← fields j "an operand of an atomic compound assignment" #["kind", "operand"]
    let w ← fld fs "operand" decStr
    unless w == "lhs" || w == "rhs" do within ".operand" (fail s!"unknown operand \"{w}\"")
    if ru.isEmpty then
      within ".kind" (fail "a compoundOperand outside the lowering of an atomic compound assignment")
    let some x := ru[if w == "lhs" then 0 else 1]?
      | within ".operand" (fail "the operand rhs of an atomic compound assignment without one (an increment or decrement)")
    return x
  let ks (extra : Array String) := #["kind", "type", "cat", "loc", "span"] ++ extra
  let fs ← match k with
    | "paren" => fields j "an expression" (ks #["e"])
    | "sizeofExpr" => fields j "an expression" (ks #["operand", "value"])
    | "offsetof" => fields j "an expression" (ks #["operand", "designators", "indices", "value"])
    | "typesCompatible" => fields j "an expression" (ks #["a", "b", "aBounds", "bBounds", "value"])
    | "alignofExpr" => fields j "an expression" (ks #["operand", "value"])
    | "unevaluatedBounds" => fields j "an expression" (ks #["bounds", "e"])
    | "folded" => fields j "an expression" (ks #["written", "value"])
    | "foldedArgs" => fields j "an expression" (ks #["args", "e"])
    | "extension" | "plus" | "staticCompoundLit" => fields j "an expression" (ks #["e"])
    | "calleeWrappers" => fields j "an expression" (ks #["wrappers", "e"])
    | "realImag" => fields j "an expression" (ks #["imag", "e"])
    | "vlaSizeofExpr" => fields j "an expression" (ks #["operand", "size", "evaluate"])
    | "var" => fields j "an expression" (ks #["v"])
    | "intConst" => fields j "an expression" (ks #["value"])
    | "enumConst" => fields j "an expression" (ks #["name", "value"])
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
    | "vmTypeName" => fields j "an expression" (ks #["bounds", "e"])
    | "generic" => fields j "an expression" (ks #["control", "associations", "selected"])
    | "builtinCall" => fields j "an expression" (ks #["name", "args", "unevaluated", "lowering"])
    | "atomicCompound" => fields j "an expression" (ks #["op", "lhs", "rhs", "value"])
    | "atomicOp" => fields j "an expression" (ks #["value"])
    | "call" => fieldsOpt j "an expression" (ks #["fn", "args", "fnType"]) #["generated"]
    | "builtin" => fieldsOpt j "an expression" (ks #["b", "args"]) #["name", "fenvAccess"]
    | "vaArg" => fields j "an expression" (ks #["ap"])
    | "compoundLit" => fieldsOpt j "an expression" (ks #["name", "init"]) #["decl"]
    | "stmtExpr" => fields j "an expression" (ks #["body", "value"])
    | "stmtExprValue" => fields j "an expression" (ks #["e", "temp", "after"])
    | "vaListCopy" => fields j "an expression" (ks #["e", "temp"])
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
  let span ← fld fs "span" decSpan
  let node ← decNode k fs ty valueOk ru
  return .mk node ty cat loc span

/-- The node of an expression of kind `k` and type `ty`, from its members
`fs`, in the lowering of an atomic compound assignment whose operands are
`ru` (`decExpr`). -/
partial def decNode (k : String) (fs : Array (String × Json)) (ty : QualType) (valueOk : Bool := false)
    (ru : Array Expr := #[]) : DecM ExprNode := do
  let e (key : String) : DecM Expr := fld fs key (decExpr (ru := ru))
  let nat (key : String) : DecM Nat := fld fs key decNat
  let bool (key : String) : DecM Bool := fld fs key decBool
  let ak : DecM ArithKind := fld fs "arithKind" decArithKind
  let aop : DecM ArithOp := fld fs "op" (decEnum "arithmetic operator")
  let conv (key : String) : DecM ConvKind := fld fs key (decEnum "conversion kind")
  let fenv : DecM Bool := fldD fs "fenvAccess" false decBool
  let ord (key : String) : DecM MemOrder := fld fs key (decEnum "memory order")
  match k with
  | "paren" =>
    -- A run of parentheses is one node (`ExprNode.paren`): a pair directly
    -- inside this one, with its type, category and position, joins it.
    let x ← e "e"
    let span ← fld fs "span" decSpan
    match x with
    | .mk (.paren y inner) t c l s0 =>
      if s0.first == span.first + 1 && s0.last + 1 == span.last && t == ty &&
          c == (← fld fs "cat" (decEnum "value category")) && l == (← fld fs "loc" decPos) then
        return .paren y (inner + 1)
      else return .paren x 0
    | _ => return .paren x 0
  | "sizeofExpr" => return .sizeofExpr (← e "operand") (← e "value")
  | "offsetof" =>
    let step (j : Json) : DecM (Nat × Nat) := do
      let fs ← fields j "a member of a path" #["composite", "index"]
      return (← fld fs "composite" decNat, ← fld fs "index" decNat)
    let desig (j : Json) : DecM OffsetofDesignator := do
      match ← kindOf j "an offsetof designator" with
      | "member" =>
        let fs ← fields j "an offsetof designator" #["kind", "name", "path", "span"]
        return .member (← fld fs "name" decStr) (← fld fs "path" (decArrayOf step)) (← fld fs "span" decSpan)
      | "index" =>
        let fs ← fields j "an offsetof designator" #["kind", "value", "span"]
        return .index (← fld fs "value" decInt) (← fld fs "span" decSpan)
      | k => fail s!"unknown offsetof designator kind \"{k}\""
    let ds ← fld fs "designators" (decArrayOf desig)
    let xs ← fld fs "indices" (decArrayOf (decExpr (ru := ru)))
    if xs.size != (ds.filter (· matches .index ..)).size then
      within ".indices" (fail s!"{xs.size} index expressions for {(ds.filter (· matches .index ..)).size} index designators")
    return .offsetof (← fld fs "operand" decTypeRef) ds xs (← e "value")
  | "typesCompatible" =>
    let bound (j : Json) : DecM (String × Expr) := do
      let fs ← fields j "a hidden bound" #["bound", "size"]
      return (← fld fs "bound" decStr, ← fld fs "size" (decExpr (ru := ru)))
    return .typesCompatible (← fld fs "a" decTypeRef) (← fld fs "b" decTypeRef)
      (← fld fs "aBounds" (decArrayOf bound)) (← fld fs "bBounds" (decArrayOf bound)) (← e "value")
  | "alignofExpr" => return .alignofExpr (← e "operand") (← e "value")
  | "unevaluatedBounds" =>
    let bound (j : Json) : DecM (String × Expr) := do
      let fs ← fields j "a hidden bound" #["bound", "size"]
      return (← fld fs "bound" decStr, ← fld fs "size" (decExpr (ru := ru)))
    return .unevaluatedBounds (← fld fs "bounds" (decArrayOf bound)) (← e "e")
  | "folded" => return .folded (← e "written") (← e "value")
  | "foldedArgs" =>
    let as ← fld fs "args" (decArrayOf (decExpr (ru := ru)))
    -- (Typing makes none without an argument, `Elab.withFoldedArgs`.)
    if as.isEmpty then within ".args" (fail "a foldedArgs node without arguments")
    return .foldedArgs as (← e "e")
  | "extension" => return .extension (← e "e")
  | "plus" => return .plus (← e "e")
  | "staticCompoundLit" => return .staticCompoundLit (← e "e")
  | "realImag" => return .realImag (← bool "imag") (← e "e")
  | "calleeWrappers" =>
    let wrapper (j : Json) : DecM (String × Span) := do
      let k ← kindOf j "a wrapper"
      unless k == "paren" || k == "addrOf" || k == "deref" do
        within ".kind" (fail s!"unknown wrapper kind \"{k}\"")
      let fs ← fields j "a wrapper" #["kind", "span"]
      return (k, ← fld fs "span" decSpan)
    let ws ← fld fs "wrappers" (decArrayOf wrapper)
    -- (Typing makes none without a wrapper.)
    if ws.isEmpty then within ".wrappers" (fail "a calleeWrappers node without wrappers")
    return .calleeWrappers ws (← e "e")
  | "vlaSizeofExpr" => return .vlaSizeofExpr (← e "operand") (← e "size") (← bool "evaluate")
  | "var" => return .var (← fld fs "v" decVarRef)
  | "intConst" => return .intConst (← fld fs "value" decInt)
  | "enumConst" => return .enumConst (← fld fs "name" decStr) (← fld fs "value" decInt)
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
  | "atomicCompound" =>
    let o ← fld fs "op" decStr
    let l ← e "lhs"
    let r ← fld fs "rhs" (decOpt (decExpr (ru := ru)))
    -- (Its lowering names these operands, `wNode`, #660.)
    return .atomicCompound o l r (← fld fs "value" (decAtomic (ru := #[l] ++ r.toArray)))
  | "atomicOp" => return .atomicOp (← fld fs "value" (decAtomic (ru := ru)))
  | "builtinCall" =>
    let name ← fld fs "name" decStr
    let args ← fld fs "args" (decArrayOf (decExpr (ru := ru)))
    let un ← fld fs "unevaluated" (decArrayOf (decExpr (ru := ru)))
    let lowering (j : Json) : DecM BuiltinLowering := do
      let what := "a builtin call's lowering"
      match ← kindOf j what with
      | "arg" => let _ ← fields j what #["kind"]; return .arg none
      | "conv" =>
        let fs ← fields j what #["kind", "convKind", "fromCast", "fenvAccess"]
        return .arg (some (← fld fs "convKind" (decEnum "conversion kind"), ← fld fs "fromCast" decBool,
          ← fld fs "fenvAccess" decBool))
      | "sequencedArg" => let _ ← fields j what #["kind"]; return .sequencedArg none none
      | "sequencedConv" =>
        let fs ← fields j what #["kind", "convKind", "fromCast", "fenvAccess"]
        return .sequencedArg (some (← fld fs "convKind" (decEnum "conversion kind"), ← fld fs "fromCast" decBool,
          ← fld fs "fenvAccess" decBool)) none
      | "valueFirstArg" =>
        let fs ← fields j what #["kind", "temp"]; return .sequencedArg none (some (← fld fs "temp" decDecl))
      | "valueFirstConv" =>
        let fs ← fields j what #["kind", "convKind", "fromCast", "fenvAccess", "temp"]
        return .sequencedArg (some (← fld fs "convKind" (decEnum "conversion kind"), ← fld fs "fromCast" decBool,
          ← fld fs "fenvAccess" decBool)) (some (← fld fs "temp" decDecl))
      | "intConst" => let fs ← fields j what #["kind", "value"]; return .intConst (← fld fs "value" decInt)
      | "floatConst" =>
        let fs ← fields j what #["kind", "bits"]; return .floatConst (← fld fs "bits" (decFloatBits ty))
      | "libCall" =>
        let fs ← fields j what #["kind", "fn", "declared", "called"]
        return .libCall (← fld fs "fn" decVarRef) (← fld fs "declared" decFunType) (← fld fs "called" decFunType)
      | "atomic" => let fs ← fields j what #["kind", "value"]; return .atomic (← fld fs "value" (decAtomic (ru := ru)))
      | k => fail s!"unknown builtin lowering kind \"{k}\""
    return .builtinCall name args un (← fld fs "lowering" lowering)
  | "generic" =>
    let c ← e "control"
    let assoc (j : Json) : DecM (Option QualType × Expr) := do
      let fs ← fields j "a generic association" #["type", "e"]
      return (← fld fs "type" (decOpt decTypeRef), ← fld fs "e" (decExpr (ru := ru)))
    let as ← fld fs "associations" (decArrayOf assoc)
    let i ← fld fs "selected" decNat
    let some (_, x) := as[i]? | within ".selected" (fail "no such association")
    return .generic c x (as.map (·.1)) ((as.extract 0 i) ++ as.extract (i + 1) as.size |>.map (·.2)) i
  | "vmTypeName" =>
    let pre ← fld fs "bounds" (decArrayOf decStmt)
    return .vmTypeName pre (← e "e")
  | "call" =>
    let f ← e "fn"
    let args ← fld fs "args" (decArrayOf (decExpr (ru := ru)))
    let ft ← fld fs "fnType" decFunType
    return .call f args ft (← fldD fs "generated" false decBool)
  | "builtin" =>
    let b ← fld fs "b" decBuiltin
    -- Absent in the documents written before the spelling was kept.
    return .builtin b (← fld fs "args" (decArrayOf (decExpr (ru := ru)))) (← fldD fs "name" b.defaultName decStr) (← fenv)
  | "vaArg" => return .vaArg (← e "ap")
  | "compoundLit" =>
    return .compoundLit (← fld fs "name" decStr) (← fld fs "init" decInit)
      (← fldD fs "decl" none fun j => some <$> decDecl j)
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
  | "stmtExprValue" =>
    -- (Only as a statement expression's value, the one place lowering
    -- expands it.)
    if !valueOk then within ".kind" (fail "a stmtExprValue that is not a statement expression's value")
    return .stmtExprValue (← e "e") (← fld fs "temp" decDecl) (← fld fs "after" (decArrayOf decStmt))
  | "vaListCopy" => return .vaListCopy (← e "e") (← fld fs "temp" decDecl)
  | _ =>
    let sc ← fld fs "scope" decNat
    let body ← fld fs "body" (decArrayOf decStmt)
    return .stmtExpr sc body (← fld fs "value" (decOpt (decExpr (valueOk := true) (ru := ru))))

/-- An atomic operation as typing resolved it (`wAtomic`), in the lowering
of an atomic compound assignment whose operands are `ru` (`decExpr`). -/
partial def decAtomic (j : Json) (ru : Array Expr := #[]) : DecM AtomicLowering := do
  let w := "an atomic operation"
  let k ← kindOf j w
  let fs ← match k with
    | "native" => fields j w #["kind", "e"]
    | "libCall" => fields j w #["kind", "fn", "args"]
    | "load" => fields j w #["kind", "fn", "ptr", "size", "order", "tmp"]
    | "store" => fields j w #["kind", "fn", "ptr", "val", "size", "order", "temp", "value"]
    | "exchange" => fields j w #["kind", "fn", "ptr", "val", "size", "order", "temp", "tmp"]
    | "compareExchange" =>
      fields j w #["kind", "fn", "ptr", "expected", "desired", "size", "success", "failure", "temp"]
    | "rmwLoop" =>
      fieldsOpt j w #["kind", "load", "cas", "op", "obj", "val", "fetchOld", "order", "size", "byElements",
        "old", "new"] #["orderTmp", "ptrTmp", "valTmp"]
    | "syncCas" => fieldsOpt j w #["kind", "obj", "old", "new", "writeBack", "temp"] #["lib"]
    | "syncValLoop" =>
      fieldsOpt j w #["kind", "load", "cas", "ptr", "desired", "size", "tmp", "eq"] #["desiredTmp"]
    | "unseq" => fields j w #["kind", "ops", "inner"]
    | "withPre" => fields j w #["kind", "pre", "inner"]
    | k => within ".kind" (fail s!"unknown atomic operation kind \"{k}\"")
  let e (key : String) : DecM Expr := fld fs key (decExpr (ru := ru))
  let nat (key : String) : DecM Nat := fld fs key decNat
  let str (key : String) : DecM LocalDecl := fld fs key decDecl
  let optStr (fs : Array (String × Json)) (key : String) : DecM (Option LocalDecl) :=
    fldD fs key none fun j => some <$> decDecl j
  let libFn (j : Json) : DecM LibFn := do
    let fs ← fields j "a libatomic function" #["fn", "declared", "called", "generated"]
    return { fn := ← fld fs "fn" decVarRef, declared := ← fld fs "declared" decFunType,
             called := ← fld fs "called" decFunType, generated := ← fld fs "generated" decBool }
  let fn (key : String) : DecM LibFn := fld fs key libFn
  let ord (key : String) : DecM AtomicOrder := fld fs key fun j => do
    match ← kindOf j "a memory order operand" with
    | "const" =>
      let fs ← fields j "a memory order operand" #["kind", "order"]
      return .const (← fld fs "order" (decEnum "memory order"))
    | "runtime" =>
      let fs ← fields j "a memory order operand" #["kind", "e"]
      return .runtime (← fld fs "e" (decExpr (ru := ru)))
    | k => fail s!"unknown memory order operand kind \"{k}\""
  match k with
  | "native" => return .native (← e "e")
  | "libCall" => return .libCall (← fn "fn") (← fld fs "args" (decArrayOf (decExpr (ru := ru))))
  | "load" => return .load (← fn "fn") (← e "ptr") (← nat "size") (← ord "order") (← str "tmp")
  | "store" =>
    return .store (← fn "fn") (← e "ptr") (← e "val") (← nat "size") (← ord "order") (← str "temp")
      (← fld fs "value" decBool)
  | "exchange" =>
    return .exchange (← fn "fn") (← e "ptr") (← e "val") (← nat "size") (← ord "order") (← str "temp")
      (← str "tmp")
  | "compareExchange" =>
    return .compareExchange (← fn "fn") (← e "ptr") (← e "expected") (← e "desired") (← nat "size")
      (← ord "success") (← ord "failure") (← str "temp")
  | "rmwLoop" =>
    let o ← ord "order"
    let ot ← optStr fs "orderTmp"
    -- The order's temporary, exactly when the order is known only at run
    -- time (`LowerAtomic.rmwLoop` computes it once into `orderTmp`).
    match o, ot with
    | .runtime _, none => fail "a read-modify-write loop with a run-time order has no \"orderTmp\""
    | .const _, some _ => fail "a read-modify-write loop with a constant order has an \"orderTmp\""
    | _, _ => pure ()
    return .rmwLoop (← fn "load") (← fn "cas") (← fld fs "op" decRMWOp) (← e "obj") (← e "val")
      (← fld fs "fetchOld" decBool) o (← nat "size") (← fld fs "byElements" decBool)
      ot (← optStr fs "ptrTmp") (← optStr fs "valTmp") (← str "old") (← str "new")
  | "syncCas" =>
    let lib ← fldD fs "lib" none fun j => do
      let ls ← fields j "a libatomic compare-exchange" #["size", "fn", "temp"]
      return some (← fld ls "fn" libFn, ← fld ls "size" decNat, ← fld ls "temp" decDecl)
    return .syncCas (← e "obj") (← e "old") (← e "new") (← fld fs "writeBack" decBool) (← str "temp") lib
  | "syncValLoop" =>
    return .syncValLoop (← fn "load") (← fn "cas") (← e "ptr") (← e "desired") (← nat "size")
      (← optStr fs "desiredTmp") (← str "tmp") (← e "eq")
  | "unseq" =>
    let op (j : Json) : DecM (Expr × Option LocalDecl) := do
      let os ← fieldsOpt j "an unsequenced operand" #["e"] #["tmp"]
      return (← fld os "e" (decExpr (ru := ru)), ← optStr os "tmp")
    return .unseq (← fld fs "ops" (decArrayOf op)) (← fld fs "inner" (decAtomic (ru := ru)))
  | _ => return .withPre (← e "pre") (← fld fs "inner" (decAtomic (ru := ru)))

partial def decInit (j : Json) : DecM Init := do
  let w := "an initialiser"
  match ← kindOf j w with
  | "none" => let _ ← fields j w #["kind"]; return .none
  | "empty" =>
    let fs ← fields j w #["kind", "key", "loc", "span"]
    return .empty (← fld fs "key" decNat) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "compound" =>
    let fs ← fields j w #["kind", "type", "loc", "span", "init"]
    let i ← fld fs "init" decInit
    -- (Its braces: a list, or empty braces, `(T){}`, C23 6.7.10, #533.)
    if !(i matches .list .. | .empty ..) then
      within ".init" (fail "a compound literal as an initialiser whose initialiser is neither a list nor empty braces")
    return .compound (← fld fs "type" decTypeRef) (← fld fs "loc" decPos) (← fld fs "span" decSpan) i
  | "expr" =>
    let fs ← fields j w #["kind", "e", "key"]
    return .expr (← fld fs "e" decExpr) (← fld fs "key" decNat)
  | "scalar" =>
    let fs ← fieldsOpt j w #["kind", "e", "value", "key"] #["pointer"]
    let v ← fld fs "value" Ast.JsonCodec.decExpr
    let p ← fldD fs "pointer" none fun p => some <$> decPtrConst p
    -- A value that is not an arithmetic constant is an address constant,
    -- whose bytes are its pointer constant.
    match v.node, p with
    | .intConst _, _ | .floatConst _, _ | .complexConst .., _ | _, some _ => pure ()
    | _, none => fail "a scalar whose value is an address constant has no \"pointer\""
    return .scalar (← fld fs "e" decExpr) v p (← fld fs "key" decNat)
  | "rangeValue" =>
    let fs ← fields j w #["kind", "temp", "e", "key"]
    return .rangeValue (← fld fs "temp" decDecl) (← fld fs "e" decExpr) (← fld fs "key" decNat)
  | "steps" =>
    let fs ← fields j w #["kind", "steps"]
    return .steps (← fld fs "steps" (decArrayOf decInitStep))
  | "string" =>
    let fs ← fields j w #["kind", "e", "units", "key"]
    return .string (← fld fs "e" decExpr) (← fld fs "units" (decArrayOf decNat)) (← fld fs "key" decNat)
  | "list" =>
    let fs ← fields j w #["kind", "loc", "span", "items"]
    let desig (j : Json) : DecM Designator := do
      let w := "a designator"
      match ← kindOf j w with
      | "member" =>
        let fs ← fields j w #["kind", "name", "loc", "span"]
        return .member (← fld fs "name" decStr) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
      | "index" =>
        let fs ← fields j w #["kind", "e", "value", "span"]
        return .index (← fld fs "e" decExpr) (← fld fs "value" decNat) (← fld fs "span" decSpan)
      | "range" =>
        let fs ← fields j w #["kind", "lo", "hi", "loValue", "hiValue", "span"]
        let a ← fld fs "loValue" decNat
        let b ← fld fs "hiValue" decNat
        if b < a then fail "an empty range designator"
        return .range (← fld fs "lo" decExpr) (← fld fs "hi" decExpr) a b (← fld fs "span" decSpan)
      | k => within ".kind" (fail s!"unknown designator kind \"{k}\"")
    let step (j : Json) : DecM (Nat × Nat) := do
      let fs ← fields j "a step of an item's path" #["lo", "hi"]
      let lo ← fld fs "lo" decNat
      let hi ← fld fs "hi" decNat
      if hi < lo then fail "an empty range in an item's path"
      return (lo, hi)
    let item (j : Json) : DecM InitItem := do
      let fs ← fieldsOpt j "an initialiser list's item" #["designators", "path", "init", "span"]
        #["designatorList", "overridden", "noop"]
      let o ← fldD fs "overridden" false fun v => do
        if !(← decBool v) then fail "overridden is omitted when false"
        return true
      let n ← fldD fs "noop" false fun v => do
        if !(← decBool v) then fail "noop is omitted when false"
        return true
      if o && n then fail "an item both overridden and noop"
      let u : ItemUse := if o then .overridden else if n then .noop else .live
      let ds ← fld fs "designators" (decArrayOf desig)
      let dl ← fldD fs "designatorList" none fun v => some <$> decSpan v
      return .mk ds (← fld fs "path" (decArrayOf step)) (← fld fs "init" decInit) u (← fld fs "span" decSpan) dl
    let items ← fld fs "items" (decArrayOf item)
    if items.isEmpty then within ".items" (fail "an initialiser list without items (empty braces are \"empty\")")
    return .list items (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | k => within ".kind" (fail s!"unknown initialiser kind \"{k}\"")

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
  | "initObject" =>
    let fs ← fields j w #["kind", "name", "type", "init"]
    -- The temporaries of an initialiser that named its object, which the
    -- tree had before decision 56: refused, not ignored, since a document
    -- with them evaluates the values elsewhere.
    if fs.any (·.1 == "temps") then
      within ".temps" (fail "initObject has no temps: each initialiser value is evaluated at its own step (decision 56)")
    return .initObject (← fld fs "name" decStr) (← fld fs "type" decTypeRef) (← fld fs "init" decInit)
  | "block" =>
    let fs ← fields j w #["kind", "body"]
    return .block (← fld fs "scope" decNat) (← fld fs "body" (decArrayOf decStmt))
  | "seq" =>
    let fs ← fields j w #["kind", "body"]
    return .seq (← fld fs "body" (decArrayOf decStmt))
  | "declare" =>
    let fs ← fields j w #["kind", "decl"]
    return .declare (← fld fs "decl" decDecl)
  | "ite" =>
    let fs ← fields j w #["kind", "c", "t", "e"]
    return .ite (← e fs "c") (← s fs "t") (← fld fs "e" (decOpt decStmt))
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
    let fs ← fieldsOpt j w #["kind", "bound", "size"] #["decl"]
    return .vlaBound (← fld fs "bound" decStr) (← e fs "size") (← fldD fs "decl" none fun j => some <$> decDecl j)
  | "typeofOperand" =>
    let fs ← fields j w #["kind", "operand", "value"]
    return .typeofOperand (← e fs "operand") (← e fs "value")
  | "vlaAlloc" =>
    let fs ← fields j w #["kind", "name", "size", "align"]
    return .vlaAlloc (← fld fs "name" decStr) (← e fs "size") (← fld fs "align" decNat)
  | "vlaObject" =>
    let fs ← fields j w #["kind", "name", "type", "elemSize", "align", "loc"]
    return .vlaObject (← fld fs "name" decStr) (← fld fs "type" decTypeRef) (← fld fs "elemSize" decNat)
      (← fld fs "align" decNat) (← fld fs "loc" decPos)
  | "vmStatic" =>
    let fs ← fields j w #["kind", "symbol", "type"]
    return .vmStatic (← fld fs "symbol" decStr) (← fld fs "type" decTypeRef)
  | "typedef" =>
    let fs ← fields j w #["kind", "name", "type"]
    return .typedef (← fld fs "name" decStr) (← fld fs "type" decTypeRef)
  | "asm" =>
    let fs ← fields j w #["kind", "info", "outputs", "inputs"]
    return .asm (← fld fs "info" decAsmInfo) (← fld fs "outputs" (decArrayOf decExpr))
      (← fld fs "inputs" (decArrayOf decExpr))
  | "pragma" =>
    let fs ← fields j w #["kind", "directive"]
    return .pragma (← fld fs "directive" decPragma)
  | k => within ".kind" (fail s!"unknown statement kind \"{k}\"")
end

/-- An object of the tree (`Ast.GlobalVar`), whose initialiser is in
`globalInits` (`sharedGlobalInits`): its `init` is `null`. -/
def decTreeGlobal (j : Json) : DecM Ast.GlobalVar := do
  let g ← decGlobal j
  if g.init.isSome then
    within ".init" (fail "an object of the typed tree has its initialiser in globalInits; its init is null")
  return g

/-- The initialiser of an object with static storage (`wStaticObjInit`). -/
def decStaticObjInit (j : Json) : DecM StaticObjInit := do
  let fs ← fieldsOpt j "an object's initialiser" #["init"] #["freeFloat", "flexCount"]
  return { init := ← fld fs "init" decInit,
           freeFloat := ← fldD fs "freeFloat" none fun p => some <$> decPos p,
           flexCount := ← fldD fs "flexCount" 0 fun v => do
             let n ← decNat v
             if n == 0 then fail "flexCount is omitted when 0"
             return n }

/-- An optional initialiser of an object with static storage: `null` or
one. -/
def decOptStaticObjInit (j : Json) : DecM (Option StaticObjInit) :=
  match j with
  | .null => pure none
  | j => some <$> decStaticObjInit j

/-- A kept constant expression (`wConstExpr`). -/
def decConstExpr (j : Json) : DecM ConstExpr := do
  let w := "a constant expression"
  let k ← kindOf j w
  let simple (site : ConstSite) : DecM (Array (String × Json) × ConstSite) := do
    return (← fields j w #["kind", "e", "value"], site)
  let (fs, site) ← match k with
    | "enumerator" =>
      let fs ← fields j w #["kind", "enum", "name", "e", "value"]
      pure (fs, .enumerator (← fld fs "enum" decNat) (← fld fs "name" decStr))
    | "bitWidth" =>
      let fs ← fields j w #["kind", "member", "e", "value"]
      pure (fs, .bitWidth (← fld fs "member" (decOpt decStr)))
    | "arrayBound" => simple .arrayBound
    | "alignas" => simple .alignas
    | "alignasType" => simple .alignasType
    | "aligned" => simple .aligned
    | "staticAssert" => simple .staticAssert
    | "caseLabel" => simple .caseLabel
    | "caseLow" => simple .caseLow
    | "caseHigh" => simple .caseHigh
    | k => within ".kind" (fail s!"unknown constant expression kind \"{k}\"")
  return { site, expr := ← fld fs "e" decExpr, value := ← fld fs "value" decInt }

/-- A written part (`wWrittenPart`). -/
def decWrittenPart (j : Json) : DecM WrittenPart := do
  let w := "a written part"
  match ← kindOf j w with
  | "prototypeBound" =>
    let fs ← fields j w #["kind", "bound", "size", "scope", "count"]
    return .prototypeBound (← fld fs "bound" decStr) (← fld fs "size" decExpr) (← fld fs "scope" decSpan)
      (← fld fs "count" decNat)
  | "prototypeParams" =>
    let fs ← fields j w #["kind", "span", "params", "outer"]
    let param (j : Json) : DecM (String × QualType) := do
      let fs ← fields j "a prototype's parameter" #["name", "type"]
      return (← fld fs "name" decStr, ← fld fs "type" decTypeRef)
    let outer (j : Json) : DecM (Span × Nat) := do
      let fs ← fields j "a prototype's outer prototype" #["scope", "count"]
      return (← fld fs "scope" decSpan, ← fld fs "count" decNat)
    return .prototypeParams (← fld fs "span" decSpan) (← fld fs "params" (decArrayOf param))
      (← fld fs "outer" (decOpt outer))
  | "attrExpr" =>
    let fs ← fields j w #["kind", "attribute", "index", "e", "value"]
    return .attrExpr (← fld fs "attribute" decStr) (← fld fs "index" decNat) (← fld fs "e" decExpr)
      (← fld fs "value" (decOpt decInt))
  | "attrName" =>
    let fs ← fields j w #["kind", "attribute", "index", "name", "wrappers", "loc", "span"]
    let wrapper (j : Json) : DecM (String × Span) := do
      let k ← kindOf j "a wrapper"
      unless k == "paren" || k == "addrOf" || k == "deref" do
        within ".kind" (fail s!"unknown wrapper kind \"{k}\"")
      let fs ← fields j "a wrapper" #["kind", "span"]
      return (k, ← fld fs "span" decSpan)
    return .attrName (← fld fs "attribute" decStr) (← fld fs "index" decNat) (← fld fs "name" decStr)
      (← fld fs "wrappers" (decArrayOf wrapper))
      (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "star" =>
    let fs ← fields j w #["kind", "loc", "span"]
    return .star (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "vlaDeclarator" =>
    let fs ← fields j w #["kind", "bound", "loc", "span"]
    return .vlaDeclarator (← fld fs "bound" (decOpt decStr)) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "typeofType" =>
    let fs ← fields j w #["kind", "unqual", "type", "loc", "span"]
    return .typeofType (← fld fs "unqual" decBool) (← fld fs "type" decTypeRef)
      (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "boundSize" =>
    let fs ← fields j w #["kind", "bound", "size"]
    return .boundSize (← fld fs "bound" decStr) (← fld fs "size" decExpr)
  | "typeName" =>
    let fs ← fields j w #["kind", "name", "type", "loc", "span"]
    return .typeName (← fld fs "name" (decOpt decStr)) (← fld fs "type" decTypeRef) (← fld fs "loc" decPos)
      (← fld fs "span" decSpan)
  | "atomicBase" =>
    let fs ← fields j w #["kind", "type", "loc", "span"]
    return .atomicBase (← fld fs "type" decTypeRef) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "modeBase" =>
    let fs ← fields j w #["kind", "type", "loc", "span"]
    return .modeBase (← fld fs "type" decTypeRef) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "voidParam" =>
    let fs ← fields j w #["kind", "type", "loc", "span"]
    return .voidParam (← fld fs "type" decTypeRef) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "declaredType" =>
    let fs ← fields j w #["kind", "type", "loc", "span"]
    return .declaredType (← fld fs "type" decTypeRef) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "param" =>
    let fs ← fields j w #["kind", "name", "type", "adjusted", "static", "loc", "span"]
    return .param (← fld fs "name" (decOpt decStr)) (← fld fs "type" decTypeRef) (← fld fs "adjusted" decTypeRef)
      (← fld fs "static" decBool) (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "parens" =>
    let fs ← fields j w #["kind", "spans"]
    let sps ← fld fs "spans" (decArrayOf decSpan)
    if sps.isEmpty then within ".spans" (fail "an parens part without parentheses")
    return .parens sps
  | "boundAssign" =>
    let fs ← fields j w #["kind", "bound", "written", "loc", "span"]
    let part (j : Json) : DecM (String × Span) := do
      let k ← kindOf j "a written construct"
      unless k == "paren" || k == "assign" || k == "var" do
        within ".kind" (fail s!"unknown written construct kind \"{k}\"")
      let fs ← fields j "a written construct" #["kind", "span"]
      return (k, ← fld fs "span" decSpan)
    return .boundAssign (← fld fs "bound" decStr) (← fld fs "written" (decArrayOf part))
      (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | "text" =>
    let fs ← fields j w #["kind", "owner", "index", "value", "loc", "span"]
    return .text (← fld fs "owner" decStr) (← fld fs "index" decNat) (← fld fs "value" decStr)
      (← fld fs "loc" decPos) (← fld fs "span" decSpan)
  | k => within ".kind" (fail s!"unknown written part kind \"{k}\"")

/-- The written parts of a function body or of the program
(`decWrittenPart`): each prototype bound's parameters, and each
prototype's outer prototype's, are those of a `prototypeParams` part of
the same parts, which has that many at least (#546); two such parts with
one span are the same part (a prototype typed twice), so that a reference
has one target; and a prototype's outer prototype's span strictly
encloses its own, so that following `outer` ends (the Codex review of
#546). -/
def decWrittenParts (j : Json) : DecM (Array WrittenPart) := do
  let ps ← decArrayOf decWrittenPart j
  let mut recs : Std.HashMap Span WrittenPart := {}
  for p in ps do
    if let .prototypeParams sp _ _ := p then
      match recs[sp]? with
      | some q => unless q == p do fail "two prototypeParams parts of the same written parts have one span"
      | none => recs := recs.insert sp p
  let inScope (sc : Span) (n : Nat) : Bool := match recs[sc]? with
    | some (.prototypeParams _ params _) => n ≤ params.size
    | _ => false
  let encloses (o i : Span) : Bool :=
    o != i && o.first ≤ i.first && i.last ≤ o.last
  unless ps.all (fun p => match p with
      | .prototypeBound _ _ sc n => inScope sc n
      | .prototypeParams sp _ (some (sc, n)) => encloses sc sp && inScope sc n
      | _ => true) do
    fail "a prototype bound or prototype refers to parameters that no prototypeParams part of the same written parts has (or to its own or an unrelated prototype)"
  return ps

def decBody (j : Json) : DecM FunctionBody := do
  let fs ← fieldsOpt j "a function body" #["params", "knr", "body", "start", "ret"]
    #["typeofOperands", "constExprs", "writtenParts", "addressTaken"]
  return { params := ← fld fs "params" (decArrayOf decParam), knr := ← fld fs "knr" decBool,
           body := ← fld fs "body" decStmt, start := ← fld fs "start" decPos, ret := ← fld fs "ret" decTypeRef,
           addressTaken := ← fldD fs "addressTaken" #[] (decArrayOf decStr),
           typeofOperands := ← fldD fs "typeofOperands" #[] (decArrayOf decExpr),
           constExprs := ← fldD fs "constExprs" #[] (decArrayOf decConstExpr),
           writtenParts := ← fldD fs "writtenParts" #[] decWrittenParts }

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

/-- Decode a program. The format and version are checked first, so a
document of another version is refused with that reason. -/
def decode (j : Json) : Except DecError Program := do
  let .obj top := j | throw { id := "json.format", msg := s!"expected an object, found {describe j}" }
  let get (k : String) : Option Json := (top.find? (·.1 == k)).map (·.2)
  match get "format" with
  | some (Json.str f) =>
    if f != formatName then
      throw { id := "json.format", path := [".format"], msg := s!"not an encoded typed source tree: format {Json.render (.str f)}, expected \"{formatName}\"" }
  | _ => throw { id := "json.format", msg := s!"not an encoded typed source tree: no \"format\": \"{formatName}\" member" }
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
      "pragmas", "sharedGlobals", "sharedFunctions", "globalInits", "sharedGlobalInits", "earlyAtomics",
      "sourceOnly", "typeofOperands", "constExprs", "writtenParts", "usedExternals", "replacedFunctions",
      "sections"]
    fldD fs "capabilities" () decCapabilities
    let targetName ← fld fs "target" decStr
    let some target := Target.byName? targetName
      | within ".target" (fail s!"unknown target \"{targetName}\"")
    let ld := target.floatFormat .longDouble
    let files ← fld fs "files" (decArrayOf decStr)
    let sections ← withReader (fun c => { c with files }) <|
      fldD fs "sections" #[] (decArrayOf decSection)
    if let some e := Ast.sectionsError? sections then fail s!"sections: {e}"
    let order := Ast.SectionIndex.of sections
    let entries ← fld fs "types" decArr
    -- Each entry may refer only to the entries before it.
    let mut types : Array QualType := Array.mkEmpty entries.size
    for h : i in [0:entries.size] do
      let q ← within s!".types[{i}]" fun _ => decTypeEntry entries[i] { types, files, ldFormat := ld }
      types := types.push q
    withReader (fun _ => { types, files, ldFormat := ld, order }) do
      let composites ← fld fs "composites" (decArrayOf decComposite)
      let enums ← fld fs "enums" (decArrayOf decEnumInfo)
      let sourceOnly ← fldD fs "sourceOnly" {} fun j => within ".sourceOnly" do
        let fs ← fields j "the source-only storage"
          #["composites", "enums", "strings", "globals", "globalInits", "functions", "locals"]
        let globals ← fld fs "globals" (decArrayOf decTreeGlobal)
        let globalInits ← fld fs "globalInits" (decArrayOf decOptStaticObjInit)
        if globalInits.size != globals.size then
          within ".globalInits" (fail s!"{globalInits.size} initialisers for {globals.size} objects")
        return ({ composites := ← fld fs "composites" (decArrayOf decComposite),
                  enums := ← fld fs "enums" (decArrayOf decEnumInfo),
                  strings := ← fld fs "strings" (decArrayOf decStringData),
                  globals, globalInits,
                  functions := ← fld fs "functions" (decArrayOf decFunction),
                  locals := ← fld fs "locals" (decArrayOf decLocal) } : SourceOnly)
      -- Every composite and enum a type entry names exists, whether or
      -- not the rest of the program uses the type (a typedef's may not):
      -- in the program, or from `sourceIdBase` on in its source-only
      -- storage.
      -- Linking's relations of composites (`linkedForward`,
      -- `linkedCompatible`) are not those of a translation unit's tree.
      for (path, cs) in [(".composites", composites), (".sourceOnly.composites", sourceOnly.composites)] do
        for h : i in [0:cs.size] do
          if !cs[i].linkedForward.isEmpty || !cs[i].linkedCompatible.isEmpty then
            within s!"{path}[{i}]" (fail "a composite of a typed source lists linkedForward or linkedCompatible entries, which only linking sets")
      let inRange (id n m : Nat) : Bool := id < n || (sourceIdBase ≤ id && id - sourceIdBase < m)
      for h : i in [0:types.size] do
        match types[i].ty with
        | .composite id =>
          if !inRange id composites.size sourceOnly.composites.size then
            within s!".types[{i}].id" (fail s!"composite index {id} is out of range")
        | .enum id =>
          if !inRange id enums.size sourceOnly.enums.size then
            within s!".types[{i}].id" (fail s!"enum index {id} is out of range")
        | _ => pure ()
      let globals ← fld fs "globals" (decArrayOf decTreeGlobal)
      let sharedGlobals ← fldD fs "sharedGlobals" #[] (decArrayOf decTreeGlobal)
      -- One initialiser (or `null`) per object, or none at all when no
      -- object has one.
      let inits (k : String) (n : Nat) : DecM (Array (Option StaticObjInit)) := do
        let is ← fldD fs k #[] (decArrayOf decOptStaticObjInit)
        if is.isEmpty then return Array.replicate n none
        if is.size != n then within s!".{k}" (fail s!"{is.size} initialisers for {n} objects")
        return is
      let functions ← fld fs "functions" (decArrayOf decFunction)
      let sharedFunctions ← fldD fs "sharedFunctions" #[] (decArrayOf decFunction)
      let replacedFunctions ← fldD fs "replacedFunctions" #[] (decArrayOf decFunction)
      let constExprs ← fldD fs "constExprs" #[] (decArrayOf decConstExpr)
      -- Every enumeration an enumerator's kept value names exists too.
      let enumsOK (cs : Array ConstExpr) : Bool := cs.all fun c => match c.site with
        | .enumerator id _ => inRange id enums.size sourceOnly.enums.size
        | _ => true
      let bodyOK (f : FunctionDecl) : Bool := (f.body.map (enumsOK ·.constExprs)).getD true
      unless enumsOK constExprs && functions.all bodyOK && sharedFunctions.all bodyOK
          && sourceOnly.functions.all bodyOK && replacedFunctions.all bodyOK do
        fail "a kept enumerator value names an enum index out of range"
      return { target, composites, enums, globals, functions,
               strings := ← fld fs "strings" (decArrayOf decStringData),
               typedefs := ← fld fs "typedefs" (decArrayOf decTypedef),
               fileAsms := ← fldD fs "fileAsms" #[] (decArrayOf decFileAsm),
               builtins := ← fldD fs "builtins" #[] (decArrayOf fun v =>
                 match builtinOfJson v (ignoreUnknown := true) with | .ok d => pure d | .error e => fail e),
               pragmas := ← fldD fs "pragmas" #[] (decArrayOf decPragma),
               sharedGlobals,
               sharedFunctions,
               globalInits := ← inits "globalInits" globals.size,
               sharedGlobalInits := ← inits "sharedGlobalInits" sharedGlobals.size,
               earlyAtomics := ← fldD fs "earlyAtomics" false decBool, sourceOnly,
               typeofOperands := ← fldD fs "typeofOperands" #[] (decArrayOf decExpr),
               constExprs,
               writtenParts := ← fldD fs "writtenParts" #[] decWrittenParts,
               usedExternals := ← fldD fs "usedExternals" #[] decUsedExternals, replacedFunctions, sections }
  m { types := #[], files := #[] }


/-- Parse and decode a document. -/
def decodeBytes (bs : ByteArray) : Except DecError Program :=
  match Json.parseBytes bs with
  | .error e => .error { id := "json.parse", msg := e }
  | .ok j => decode j

def decodeString (s : String) : Except DecError Program := decodeBytes s.toUTF8

/-- `decodeBytes`, with the capabilities the document declares that the
tree keeps (`Ast.JsonCodec.declaredCapabilities`), to encode it again with. -/
def decodeBytesWithCapabilities (bs : ByteArray) : Except DecError (Program × Array String) :=
  match Json.parseBytes bs with
  | .error e => .error { id := "json.parse", msg := e }
  | .ok j => return (← decode j, declaredCapabilities j)

/-- Encode `t`, decode the text, and check that encoding the result gives
the same text (a typed source tree, which holds its `Target`, has no `BEq`;
the encoding is exact). Returns the text. -/
def roundTrip (t : Program) : Except String String := do
  let s ← encodeChecked t
  match decodeString s with
  | .error e => throw s!"the encoding does not decode: {e}"
  | .ok u =>
    if encodeString u == s then return s
    throw "decoding the encoding gives a different typed source tree"

end LeanCFrontend.TypedSource.JsonCodec
