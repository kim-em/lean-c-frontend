/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Elab.Types
import LeanCFrontend.Elab.Symbols
import LeanCFrontend.Float.Literal
import LeanCFrontend.Ast.LibcBuiltins
import LeanCFrontend.Ast.HelperSites

/-!
# Elaboration of expressions

Every node gets its type and value category, every implicit conversion
becomes a `conv` node, and every operator is resolved to a typed form.
`sizeof`, `_Alignof`, `offsetof`, enumeration constants and `_Generic` are
resolved here.

`elabRaw` gives an expression as written, without lvalue conversion or
decay; `elabRValue` applies them, which is what every operand context
except `sizeof`, `_Alignof`, `typeof`, `&`, the left of `.` and the
operands of `++`, `--` and assignment wants.
-/

namespace LeanCFrontend.Elab

open Syntax
open LeanCFrontend.TypedSource (ExprNode)
open LeanCFrontend.Ast (QualType CType FunType Quals ArrayLen Member Composite EnumInfo
  ConvKind ArithKind CmpKind ArithOp CmpOp UnaryArith VarRef ValueCat StringData
  CompositeId EnumId)

def mkE (node : ExprNode) (ty : QualType) (cat : ValueCat) (pos : SrcPos) (span : TypedSource.Span := {}) :
    AExpr :=
  .mk node ty cat pos span

/-- The local object and the member path a designator `x.m.n` names
(`FnCtx.freeConstants`). -/
partial def localMemberPath (x : AExpr) : Option (String × List Nat) :=
  match x.node with
  | .var (.local n) => some (n, [])
  | .member y _ i => (localMemberPath y).map fun (n, p) => (n, p ++ [i])
  | _ => none

def intConstE (v : Int) (k : IntKind) (pos : SrcPos) : AExpr :=
  mkE (.intConst v) (intType k) .rvalue pos

/-! ## Conversions -/

def isBitField (e : AExpr) : Bool :=
  match e.node with
  | .bitField .. => true
  | _ => false

/-- The conversion `k` of `e` to `t`; `fromCast` for the conversion of a cast
expression (`ExprNode.conv`). -/
def conv (k : ConvKind) (e : AExpr) (t : QualType) (fromCast := false) : AExpr :=
  mkE (.conv k e fromCast false []) t .rvalue e.loc e.span

/-! ## Atomic objects -/

/-- Whether an object of type `t` is accessed atomically by instructions
(`Target.isLockFreeObj`): its size is a lock-free size and the type is
aligned to it. Other objects go through the generic `libatomic`
functions. -/
def lockFreeType (s : State) (t : CType) : Bool :=
  match typeLayout s t with
  | some l => s.target.isLockFreeObj l.size l.align
  | none => false

mutual
/-- Whether the lvalue `x` may be less aligned than its type, as
`Check.underAligned` decides it: reached through a member less aligned in
its composite than its type (a packed member). -/
partial def underAligned (s : State) : Nat → AExpr → Bool
  | 0, _ => true
  | n + 1, e =>
    match e.node with
    | .member x c i =>
      (match s.composites[c]?.bind (·.members[i]?) with
       | some m =>
         match typeLayout s m.type.ty with
         | some l => decide (m.align < l.align)
         | none => true
       | none => true) || underAligned s n x
    | .deref q _ => ptrUnderAligned s n q
    | .complexPart _ x => underAligned s n x
    | _ => false
partial def ptrUnderAligned (s : State) : Nat → AExpr → Bool
  | 0, _ => true
  | n + 1, e =>
    match e.node with
    | .addrOf x | .conv .arrayDecay x _ _ _ => underAligned s n x
    | .conv .pointerToPointer q _ _ _ | .ptrAdd q _ _ _ => ptrUnderAligned s n q
    | _ => false
end

/-- The fuel of `underAligned`, as the checker's. -/
def underAlignedFuel : Nat := 64

/-- Whether the object `x` designates is accessed atomically by
instructions: its type is lock-free (`lockFreeType`) and it is not reached
through an under-aligned member (`underAligned`). -/
def lockFreeObj (s : State) (x : AExpr) : Bool :=
  lockFreeType s x.ty.ty && !underAligned s underAlignedFuel x


/-- The generic `libatomic` functions (`Ast.libatomicType`), with the
target's `size_t`. -/
def libatomicType (s : State) (name : String) : Option FunType :=
  Ast.libatomicType s.target.sizeT name

/-- A call of the external function `name` of type `ft`, which the
frontend calls on the program's behalf (a generic `libatomic` function, or
the libc function of a string or memory builtin, described as `what`).
With `byName` (the libc builtins, as GCC does), the program's own
declaration of the C name `name`, if it has one, is the callee, under its
assembler name; it must give a compatible type. Otherwise (and when there is
no such declaration) the callee is the program's function of the symbol
`name`, or, when there is none, a declaration made on first use, without
making `name` visible to the program; a symbol of an object is an error
(`inUseId`, an `unsupported.*` identifier: GCC accepts such a program and
emits the call regardless, #64). The prototype is recorded (`State.builtinProtos`), so that a
later declaration of `name` is checked against it. The call has the type
`ft`, even when the program declares the function without a prototype. The
arguments are already of the parameter types. The function is named by its
key (`linkKey`), as the program's references are, so that the reference
follows a later declaration that renames its symbol (`__asm__("l")`), and
one made on first use is the one the program's first declaration of `name`
declares (`State.madeFunctions`, #389). -/
def externFunction (name what : String) (ft : FunType) (pos : SrcPos)
    (inUseId : String := "unsupported.libatomic-name") (byName : Bool := false) : ElabM (String × FunType) := do
  let st ← get
  let conflict {α} : ElabM α :=
    fail pos "decl.conflicting-types" s!"'{name}' is declared with a type other than {what}'s"
  -- The program's visible declaration of the C name with linkage (a
  -- block-scope `static` object has no linkage). One that a local
  -- declaration hides does not count, as in GCC: the call is to the C
  -- library's function, by its symbol (#363 review).
  let byC : Option OrdBinding ← if !byName then pure none else
    match ← lookupOrdinary name with
    | some b@(.global idx) =>
      if (st.globals[idx]?.map (·.linkage)) == some .none then pure st.linked[name]? else pure (some b)
    | some b@(.function _) => pure (some b)
    | some _ => pure none
    | none => pure st.linked[name]?
  -- A function with internal linkage, of the C name or of the symbol, is
  -- not supported as a libc builtin's callee: GCC 14 calls it at `-O0` and
  -- the C library's function at `-O2`, or the library's at both when it
  -- has an assembler label (black-box tests, #372, #477), as for a later
  -- `static` declaration (`unsupported.builtin`, `Declare.lean`).
  let internal (idx : Nat) : ElabM Unit := do
    if byName && (st.functions[idx]?.map (·.linkage)) == some .internal then
      fail pos "unsupported.builtin"
        s!"a call of the {what} builtin of '{name}' where '{name}' is a function with internal linkage, or one has that symbol, is not supported (GCC 14 calls the C library's function or that one, depending on the optimisation level)"
  let idx ← match byC with
    | some (.function idx) =>
      internal idx
      if !compatibleFun st st.functions[idx]!.type ft then conflict
      pure idx
    | some _ =>
      fail pos inUseId s!"the {what} name '{name}' is declared as an object, which is not supported"
    | none =>
      match st.symbols[name]? with
      | some (.function idx) =>
        internal idx
        if !compatibleFun st st.functions[idx]!.type ft then conflict
        pure idx
      | some _ =>
        fail pos inUseId s!"the {what} name '{name}' is already in use, which is not supported"
      | none =>
        let idx := st.functions.size
        let fd : TypedSource.FunctionDecl :=
          { name, symbol := name, type := ft, linkage := .external, definition := .none,
            isInline := false, noreturn := false, loc := pos }
        modify fun s => { s with functions := s.functions.push fd,
                                 madeFunctions := s.madeFunctions.insert name (idx, what, inUseId) }
        if let some aux := builtinFunAux? (← dialect) name then
          modify fun s => { s with funAux := s.funAux.insert idx aux }
        addSymbol name (.function idx)
        pure idx
  if byName then modify fun s => { s with builtinProtos := s.builtinProtos.insert name ft }
  let f := (← get).functions[idx]!
  return (linkKey true idx, f.type)

/-- The type of a call of a function declared with the type `declared`
with the prototype `ft` (`TypedSource.BuiltinLowering.libCall`): through
a pointer to the prototype when the declaration has none, so that the
arguments are passed as the prototype's parameters. -/
def externCallType (declared ft : FunType) : FunType := if declared.prototyped then declared else ft

/-- A call of the external function `name` (declared, as `what`'s, with
the prototype `ft` if the program does not declare it,
`externFunction`), with the arguments `args`; `generated` is the call's
flag (`ExprNode.call`, #228). -/
def externCall (name what : String) (ft : FunType) (args : Array AExpr) (pos : SrcPos)
    (inUseId : String := "unsupported.libatomic-name") (byName : Bool := false)
    (generated : Bool := false) : ElabM AExpr := do
  let (sym, declared) ← externFunction name what ft pos inUseId byName
  return match TypedSource.Expr.builtinValue (.libCall (.global sym) declared ft) args
      (externCallType declared ft).ret .rvalue pos {} with
    | .mk (.call fe xs t _) ty c l s => .mk (.call fe xs t generated) ty c l s
    | v => v

/-- The generic `libatomic` function `name`, declared on first use
(`externFunction`), for an atomic operation that calls it
(`TypedSource.AtomicLowering`); its calls are generated
(`ExprNode.call`) when it is one of `Ast.generatedHelpers` (#228). -/
def libFn (name : String) (pos : SrcPos) : ElabM TypedSource.LibFn := do
  let some ft := libatomicType (← get) name | fail pos "internal.libatomic" s!"no libatomic function '{name}'"
  let (sym, declared) ← externFunction name "libatomic" ft pos
  return { fn := .global sym, declared, called := ft, generated := Ast.generatedHelpers.contains name }

/-- The type of a call of a `libatomic` function. -/
def libFnRet (f : TypedSource.LibFn) : QualType := (externCallType f.declared f.called).ret

/-- An atomic operation that lowering expands, of type `ty` at `pos`. -/
def atomicOpE (a : TypedSource.AtomicLowering) (ty : QualType) (pos : SrcPos) : AExpr :=
  mkE (.atomicOp a) ty .rvalue pos

/-- The atomic operation of an expression typing made of one: the one
lowering expands (`atomicOpE`), or the expression itself, native. -/
def atomicChoice : AExpr → TypedSource.AtomicLowering
  | .mk (.atomicOp a) .. => a
  | e => .native e

/-- A call of a generic `libatomic` function (`libFn`) with arguments of
its parameters' types. -/
def libatomicCall (name : String) (args : Array AExpr) (pos : SrcPos) : ElabM AExpr := do
  let f ← libFn name pos
  return atomicOpE (.libCall f args) (libFnRet f) pos

/-- Whether the temporaries of an atomic operation (`atomicTemp`,
`valueTemp`) have somewhere to go: inside a function. At file scope the
operation is not evaluated, or must be constant, and needs none
(`fileScopeObj` in `Body.lean`): false. In a parameter declarator
(prototype scope), whose size expressions a definition evaluates on entry
before its function exists, such an operation is not supported
(`unsupported.atomic-param-bound`, #62 review): its lock-free form, which
needs no temporaries, is. -/
def tempsAvailable (pos : SrcPos) : ElabM Bool := do
  if (← getFn).isSome then return true
  if (← currentScopeKind) == .prototype then
    fail pos "unsupported.atomic-param-bound"
      "an atomic operation that needs a temporary object (a libatomic call or the operands of a __sync compare-and-swap) is not supported in a parameter declaration"
  return false

/-- The declaration of a fresh automatic object of type `t`, uninitialised, for
the value a generic `libatomic` function reads or writes
(`TypedSource.AtomicLowering`), which lowering makes; the current
function must exist. -/
def reserveTemp (t : QualType) (pos : SrcPos) : ElabM TypedSource.LocalDecl := do
  let some lay ← qualLayoutOf? t | fail pos "expr.incomplete" "atomic access to an object of incomplete type"
  let name ← freshTemp .atomicTmp
  addLocal { name, type := t, align := lay.align, loc := pos }

/-- The declaration of a fresh automatic object initialised with the rvalue `v`,
for a value a generic `libatomic` function reads: a compound literal
lowering makes, so that `v` is evaluated as part of the call argument
`&literal`, unsequenced with the other arguments, as the operands of the
operation are (C11 6.5.2.2p10, 6.5.16p3). -/
def reserveVal (v : AExpr) (pos : SrcPos) : ElabM TypedSource.LocalDecl := do
  let t := v.ty
  let some lay ← qualLayoutOf? t | fail pos "expr.incomplete" "atomic access to an object of incomplete type"
  let name ← freshTemp .atomicVal
  addLocal { name, type := t, align := lay.align, loc := pos }

/-- `(void *)&x`, for an lvalue `x`. -/
def voidAddr (x : AExpr) : AExpr :=
  let a := mkE (.addrOf x) (.ofType (.pointer x.ty)) .rvalue x.loc
  conv .pointerToPointer a (.ofType (.pointer (.ofType .void)))

/-- `(void *)p`, for a pointer `p`. -/
def voidPtr (p : AExpr) : AExpr :=
  if p.ty.ty.same (.pointer (.ofType .void)) then p
  else conv .pointerToPointer p (.ofType (.pointer (.ofType .void)))

def sizeArg (n : Nat) (pos : SrcPos) : ElabM AExpr := return intConstE n (← target).sizeT pos

/-- The memory order argument of an atomic operation: a constant, or an
`int` expression evaluated at run time (which only the generic `libatomic`
functions take). -/
inductive OrderArg where
  | const (o : Ast.MemOrder)
  | runtime (e : AExpr)

def orderArg (o : Ast.MemOrder) (pos : SrcPos) : AExpr :=
  intConstE (match o with
    | .relaxed => 0 | .consume => 1 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5) .int pos

/-- An order argument as a `libatomic` call argument. -/
def OrderArg.expr (o : OrderArg) (pos : SrcPos) : AExpr :=
  match o with
  | .const o => orderArg o pos
  | .runtime e => e

/-- What is evaluated before an atomic operation: the operands bound
unsequenced with each other (`bindUnseq` in `Body.lean`; each with the
temporary it is stored in, if any), or an expression without temporaries,
already converted to `void`. -/
inductive AtomicPre where
  | unseq (ops : Array (AExpr × Option TypedSource.LocalDecl))
  | expr (e : AExpr)

/-- `pre, e`, with the value of `e`: when `e` is an atomic operation
lowering expands, or `pre` binds operands, an operation lowering expands
(`TypedSource.AtomicLowering.unseq`, `withPre`). -/
def withPre (pre : Option AtomicPre) (e : AExpr) : AExpr :=
  match pre with
  | none => e
  | some (.expr p) => match e with
    | .mk (.atomicOp a) t c l s => .mk (.atomicOp (.withPre p a)) t c l s
    | _ => mkE (.comma p e) e.ty .rvalue e.loc
  | some (.unseq ops) => atomicOpE (.unseq ops (atomicChoice e)) e.ty e.loc

/-- An order argument as an operand of an atomic operation lowering
expands. -/
def OrderArg.atomic : OrderArg → TypedSource.AtomicOrder
  | .const o => .const o
  | .runtime e => .runtime e

/-- The plain rvalue read of an lvalue of non-atomic type. -/
def readLvalue (x : AExpr) : AExpr := mkE (.conv .lvalue x false false []) (x.ty.unqual.withWritten x.ty.written) .rvalue x.loc x.span

/-- The read of the temporary `d` of type `t` (`reserveTemp`). -/
def tempRead (d : TypedSource.LocalDecl) (t : QualType) (pos : SrcPos) : AExpr :=
  readLvalue (mkE (.var (.local d.name)) t .lvalue pos)

/-- `&x`, for an lvalue `x`. -/
def addrOfE (x : AExpr) : AExpr := mkE (.addrOf x) (.ofType (.pointer x.ty)) .rvalue x.loc

/-- The decay `d` of a function designator of type `t`, as GCC types it:
for a qualified function type (`const` or `volatile`, which GCC reads as
`__attribute__((const))` and `__attribute__((noreturn))`), the decay to
the pointer to the unqualified type (which `functionDecay` gives),
converted (`pointerToPointer`) to the pointer to the qualified one. -/
def qualFnDecay (d : AExpr) (t : QualType) : AExpr :=
  let qs : Quals := { const := t.quals.const, volatile := t.quals.volatile }
  if qs.isNone then d
  else
    let pt : CType := .pointer (t.withQuals qs)
    if d.ty.ty.same pt then d else conv .pointerToPointer d (.ofType pt)

/-- The callee `f` of a call (a pointer to a function), as a pointer to
the unqualified function type: `qualFnDecay`'s conversion undone, or a
pointer to a qualified function type (`const FT *p`, `p(1)`) converted to
it, as GCC calls through it (the qualifiers are attributes, which do not
change the call). -/
def unqualCallee (f : AExpr) : AExpr :=
  match f.ty.ty with
  | .pointer p =>
    if p.quals.cvr.isNone || !p.ty.isFunction then f
    else match f.node with
      | .conv .pointerToPointer d false false _ =>
        if d.node matches .conv .functionDecay .. then d
        else conv .pointerToPointer f (.ofType (.pointer p.unqual))
      | _ => conv .pointerToPointer f (.ofType (.pointer p.unqual))
  | _ => f

/-- Lvalue conversion and decay (C11 6.3.2.1). The lvalue conversion of
an atomic object is an atomic load, sequentially consistent (6.3.2.1p2,
7.17.7.2); of a lock-free one, an `atomicLoad` node, and otherwise a call
of `__atomic_load` into a temporary, `(__atomic_load (n, &x, &tmp, 5), tmp)`.
Outside a function (where the value is never evaluated, or the expression
is not constant) there is no temporary, and the read stays a `conv .lvalue`
of the value type. -/
def lvalueConv (e : AExpr) : ElabM AExpr := do
  match e.ty.ty with
  | .array elem _ =>
    -- The decay takes the array's address (`LocalVar.notRegisterable`).
    noteAddress e.loc e true
    return mkE (.conv .arrayDecay e false false []) (.ofType (.pointer elem)) .rvalue e.loc e.span
  | .function _ =>
    let d := mkE (.conv .functionDecay e false false []) (.ofType (.pointer e.ty.unqual)) .rvalue e.loc e.span
    -- A designator of a qualified function type (`*p`, with `p` a `const
    -- FT *`; C17 6.7.3p9 leaves it undefined) decays, as in GCC, to a
    -- pointer to that qualified type: the decay to the unqualified one,
    -- converted (`qualFnDecay`; docs/AST.md, *Qualified function types*).
    return qualFnDecay d (fnDesignatorType (← get) e)
  | .atomic base _ _ =>
    if e.cat != .lvalue then return e
    let some lay ← layoutOf? e.ty.ty
      | fail e.loc "expr.incomplete" s!"use of a value of incomplete type '{← showType e.ty}'"
    let size := lay.size
    requireLongDouble e.loc base
    let vt := e.ty.valueType
    -- The load, and the expansion of a libatomic one, have the span of
    -- the object (`TypedSource.fillE`).
    if lockFreeObj (← get) e then
      return mkE (.atomicLoad e .seqCst false) vt .rvalue e.loc e.span
    if !(← tempsAvailable e.loc) then return mkE (.conv .lvalue e false false []) vt .rvalue e.loc e.span
    let tmp ← reserveTemp vt e.loc
    let f ← libFn "__atomic_load" e.loc
    return TypedSource.fillE e.span (atomicOpE (.load f (addrOfE e) size (.const .seqCst) tmp) vt e.loc)
  | ty =>
    if e.cat == .lvalue then
      -- (Only a `long double` type has something to check.)
      if ty matches .float .longDouble | .complex .longDouble then requireLongDouble e.loc ty
      if !(← isComplete ty) && !ty.isVoid then
        fail e.loc "expr.incomplete" s!"use of a value of incomplete type '{← showType e.ty}'"
      -- The value of a named constant of arithmetic or `nullptr_t` type (a
      -- C23 `constexpr` object, or a member of one) is its initialiser's:
      -- the read is that constant, so that the AST shows the constant
      -- expression it is part of (C23 6.6p6, p8) and does not depend on
      -- memory. A bit-field member's constant has GCC's type of the field
      -- (`bitFieldOwnType`: the declared type, a standard type of its width
      -- or an `IntKind.bits` type), which `_Generic`, `typeof` and `sizeof`
      -- see and which promotes by the field's width (6.3.1.1p2).
      let vt := e.ty.unqual.withWritten e.ty.written
      -- (Each with the read as written, `folded`, #508.)
      let folded (v : AExpr) : AExpr := .mk (.folded e v) v.ty v.cat v.loc e.span
      if let .bitField _ c i := e.node then
        let s ← get
        if let some ot := (s.composites[c]?.bind (·.members[i]?)).bind (bitFieldOwnType s) then
          let v? : Option Int := match namedConstantT s e with
            | some (.scalar (.mk (.intConst v) _ _ _)) => some v
            | some .zero => some 0
            | _ => none
          if let some v := v? then
            return folded (mkE (.intConst v) (if ot == ty then vt else .ofType ot) .rvalue e.loc e.span)
      if (ty.isArithmetic || ty matches .nullptr) && !(e.node matches .bitField ..) then
        let s ← get
        -- A constant whose folding had a free floating result: its
        -- initialiser, left for the run (`FnCtx.freeConstants`). (Looked
        -- up only in a function that has one.)
        if s.fn.any (!·.freeConstants.isEmpty) then
          if let some (n, p) := localMemberPath e then
            if let some leaves := s.fn.bind (·.freeConstants[n]?) then
              match leaves.find? (·.1 == p) with
              | some (_, .mk node _ _ loc span) => return folded (.mk node vt .rvalue loc span)
              | none => return mkE (.conv .lvalue e false false []) vt .rvalue e.loc e.span
        -- (No named constant to look up, in almost every program, when
        -- none is recorded.)
        let noConstants := s.constants.isEmpty && s.fn.all (·.constants.isEmpty)
        let n? : Option ExprNode := if noConstants then none else match namedConstantT s e with
          | some (.scalar (.mk n@(.intConst _) _ _ _))
          | some (.scalar (.mk n@(.floatConst _) _ _ _))
          | some (.scalar (.mk n@(.complexConst ..) _ _ _)) => some (TypedSource.ExprNode.ofAst n)
          | some .zero =>
            match ty with
            | .float fk => some (.floatConst (.zero (s.target.floatFormat fk)))
            | .complex fk =>
              some (.complexConst (.zero (s.target.floatFormat fk)) (.zero (s.target.floatFormat fk)))
            | _ => some (.intConst 0)
          | _ => none
        if let some n := n? then
          -- GCC gives the value of a named constant read whole the
          -- object's type, aligned types included (not that of one of its
          -- members, `s.m`).
          if e.ty.quals.align > 0 && e.node matches .var _ then
            modify fun s => { s with valueAligns := s.valueAligns.insert e.loc e.ty.quals.align }
          -- (With the read's span: the constant is where the object is
          -- named.)
          return folded (mkE n vt .rvalue e.loc e.span)
      return mkE (.conv .lvalue e false false []) vt .rvalue e.loc e.span
    else return e

/-- Store the rvalue `v` (of `x`'s value type) into the atomic object `x`,
sequentially consistent, as assignment does (6.5.16.1p2): an `atomicStore`
node whose value is the stored value, or for an object that is not
lock-free `(__atomic_store (n, &x, &(T){v}, 5), that literal's value)`, in
which `x` and `v` are evaluated unsequenced, as call arguments
(`valueTemp`). -/
def atomicAssign (x v : AExpr) (pos : SrcPos) : ElabM AExpr := do
  let vt := x.ty.valueType
  if lockFreeObj (← get) x then
    return mkE (.atomicStore x v .seqCst false) vt .rvalue pos
  let some lay ← layoutOf? x.ty.ty | fail pos "expr.incomplete" "assignment to an object of incomplete type"
  -- Outside a function, the node of a lock-free object (`fileScopeObj` in
  -- `Body.lean`, #62).
  if !(← tempsAvailable pos) then return mkE (.atomicStore x v .seqCst false) vt .rvalue pos
  let val ← reserveVal v pos
  let f ← libFn "__atomic_store" pos
  return atomicOpE (.store f (addrOfE x) v lay.size (.const .seqCst) val true) vt pos


/-- The arithmetic of an arithmetic type (after promotion). -/
def arithKind (t : CType) (pos : SrcPos) : ElabM ArithKind := do
  let s ← get
  match t with
  | .float .float => return .float
  | .float .double => return .double
  -- A binary64 `long double` computes as `double` does (`Target.longDouble64`);
  -- another `long double` format with the kind `longDouble`.
  | .float .longDouble =>
    requireLongDouble pos t "long double arithmetic is not supported"
    return if s.target.longDouble64 then .double else .longDouble
  | .complex .float => return .complexFloat
  | .complex .double => return .complexDouble
  | .complex .longDouble =>
    failUnsupported pos .longDouble "unsupported.long-double" "long double _Complex arithmetic is not supported"
  | _ =>
    match intKindOf? s t with
    | some k => return if s.target.isSigned k then .signed (s.target.intWidth k) else .unsigned (s.target.intWidth k)
    | none => fail pos "expr.type" "arithmetic on a non-arithmetic type"

def cmpKindOf : ArithKind → CmpKind
  | .signed w => .signed w
  | .unsigned w => .unsigned w
  | .float => .float
  | .double => .double
  | .longDouble => .longDouble
  | .complexFloat => .complexFloat
  | .complexDouble => .complexDouble

/-- The promoted type of a bit-field value (`bitFieldValue?`) whose
promotion by width is another type than its declared one; `none` for
anything else. -/
def bitFieldPromotion (s : State) (e : AExpr) : Option IntKind :=
  (bitFieldValue? s e).bind (bitFieldKind s)


/-- The promoted type of the value of `e` (an lvalue or rvalue of integer
type), taking bit-fields into account. -/
def promotedKind? (s : State) (e : AExpr) : Option IntKind :=
  match bitFieldPromotion s e with
  | some k => some k
  | none => (intKindOf? s e.ty.ty).map (promoteKind s.target)

/-- Whether `t` is the integer type of kind `k`: `t.same (.int k)`
(`CType.isIntOf_eq`), without making `.int k` (ledger 72). -/
def _root_.LeanCFrontend.Ast.CType.isIntOf (t : CType) (k : IntKind) : Bool :=
  match t with
  | .int k' => k' == k
  | _ => false

theorem _root_.LeanCFrontend.Ast.CType.isIntOf_eq (t : CType) (k : IntKind) :
    t.isIntOf k = t.same (.int k) := by
  cases t <;> rfl

/-- Integer promotion of an rvalue (C11 6.3.1.1p2). -/
def promote (e : AExpr) : ElabM AExpr := do
  let s ← get
  if let some k := bitFieldPromotion s e then
    if e.ty.ty.isIntOf k then return e
    return conv .intPromotion e (intType k)
  match intKindOf? s e.ty.ty with
  | some k =>
    let p := promoteKind s.target k
    if e.ty.ty.isIntOf p then return e
    return conv .intPromotion e (intType p)
  | none => return e

/-- The corresponding real type of a complex type (6.2.5p11); any other
type is its own. -/
def _root_.LeanCFrontend.Ast.CType.realPart : CType → CType
  | .complex k => .float k
  | t => t

/-- The complex type of a real floating type, or the type itself. -/
def _root_.LeanCFrontend.Ast.CType.toComplex : CType → CType
  | .float k => .complex k
  | t => t

/-- The common real type of the usual arithmetic conversions (6.3.1.8),
from the operands' real types (a complex operand contributes its
corresponding real type). -/
def commonReal (a b : CType) (pos : SrcPos) : ElabM CType := do
  let s ← get
  match a.realPart, b.realPart with
  | .float x, .float y =>
    if x == .longDouble || y == .longDouble then return .float .longDouble
    if x == .double || y == .double then return .float .double
    return .float .float
  | .float x, _ => return .float x
  | _, .float y => return .float y
  | _, _ =>
    match intKindOf? s a, intKindOf? s b with
    | some x, some y =>
      return .int (commonIntKind s.target (promoteKind s.target x) (promoteKind s.target y))
    | _, _ => fail pos "expr.type" "invalid operands to a binary operator"

/-- The common type of the usual arithmetic conversions: the common real
type, complex when either operand is (6.3.1.8p1). -/
def commonType (a b : CType) (pos : SrcPos) : ElabM CType := do
  let r ← commonReal a b pos
  return if a.isComplex || b.isComplex then r.toComplex else r

def convTo (k : ConvKind) (e : AExpr) (t : CType) : AExpr :=
  if e.ty.ty.same t then e else conv k e (.ofType t)

/-- Apply the usual arithmetic conversions to two rvalues, giving the
common type. With `split`, each operand converts to the common real type
in its own domain (6.3.1.8p1: a real operand of a complex operation stays
real), as for `+ - * /`; without, both convert to the common type. -/
def usualArith (a b : AExpr) (pos : SrcPos) (split : Bool := false) :
    ElabM (AExpr × AExpr × CType) := do
  -- Promote first, so that promotions appear as their own nodes, and so
  -- that a bit-field takes part with its promoted type.
  let a ← promote a
  let b ← promote b
  let t ← commonType a.ty.ty b.ty.ty pos
  -- `long double _Complex` (and, unless it is binary64, `long double`)
  -- values are unsupported, also when only the conversions produce them
  -- (`c ? 1.0L : 1.0i`).
  requireLongDouble pos t
  if split then
    let dom (x : AExpr) : CType := if x.ty.ty.isComplex then t else t.realPart
    return (convTo .usualArith a (dom a), convTo .usualArith b (dom b), t)
  return (convTo .usualArith a t, convTo .usualArith b t, t)

/-- Whether an rvalue is a null pointer constant (C17 6.3.2.3p3): an integer
constant expression with value 0, or one cast (once) to `void *`, a
typedef of it or `void * const` included, but not to `const void *`. A
cast of a null pointer constant, even to its own type, is not one
(`(void *)(void *)0`, `(void *)NULL`, `(V)(V)0`), as in GCC 14 (#494;
black-box `_Generic` and `sizeof` tests on `1 ? &x : e`). -/
def isNullPointerConstant (e : AExpr) : ElabM Bool := do
  let s ← get
  let isZero (x : AExpr) : Bool :=
    x.ty.ty.isInteger && (match (evalIntConstExpr s x.toAstConst).run false with
      | .ok (0, _) => true
      | _ => false)
  if isZero e then return true
  if e.ty.ty == .nullptr then return true
  match e.node, e.ty.ty with
  | .conv .nullToPointer x _ _ _, .pointer p => return p.ty.isVoid && p.quals.isNone && isZero x
  | _, _ => return false

/-- Whether `e` is a null pointer constant, or one converted (explicitly
or not) to pointer and integer types: what GCC 14 accepts silently as
`va_start`'s second argument before C23 (`0`, `(int *)0`, `(long)(int
*)0`; #389). -/
partial def isZeroScalarConstant (e : AExpr) : ElabM Bool := do
  if ← isNullPointerConstant e then return true
  let scalar (t : CType) : Bool := t.isInteger || t matches .pointer _
  match e.node with
  | .conv _ x _ _ _ => if scalar e.ty.ty && scalar x.ty.ty then isZeroScalarConstant x else return false
  | _ => return false

/-- The conversion of a null pointer constant `e` to the pointer type `t`
(6.3.2.3p3): none when it has that type already. -/
def nullTo (e : AExpr) (t : QualType) : AExpr :=
  if e.ty.ty.same t.ty then e else conv .nullToPointer e t

/-- Pointees of which one is `void` and the other an object type. -/
def voidAndObject (p q : QualType) : Bool :=
  (p.ty.isVoid && !q.ty.isFunction) || (q.ty.isVoid && !p.ty.isFunction)

/-- Pointees of which one is `void` and the other a function type. -/
def voidAndFunction (p q : QualType) : Bool :=
  (p.ty.isVoid && q.ty.isFunction) || (q.ty.isVoid && p.ty.isFunction)

def isVoidPointer (t : CType) : Bool :=
  match t with
  | .pointer p => p.ty.isVoid
  | _ => false

/-- Whether `p` and `q`, the pointees of two pointer types, are two
distinct types among `char`, `signed char` and `unsigned char` with the
same `const` and `volatile` qualifiers, neither `_Atomic`: the pointer
mismatch that `convertAssign` accepts with the warning
`conv.char-pointer-sign` where `charSign` asks it to (#418). -/
def charPointeeSignMismatch (p q : QualType) : Bool :=
  let charKind (t : CType) : Bool := t matches .int .char | .int .schar | .int .uchar
  charKind p.ty && charKind q.ty && !p.ty.same q.ty &&
    p.quals.const == q.quals.const && p.quals.volatile == q.quals.volatile

/-- Whether `p`, the pointee of the target of a conversion as if by
assignment, and `q`, that of its operand, are integer types that differ
only in signedness, with every qualifier of `q` on `p`: the mismatch GCC
14 reports with -Wpointer-sign alone (black-box tests, #473), not
-Wincompatible-pointer-types. The character types are one family;
`_Bool`, enumerated types, atomic types and the bit-precise types are in
none; `long` and `long long` are different families. -/
def signOnlyPointees (p q : QualType) : Bool :=
  let family : IntKind → Option Nat
    | .char | .schar | .uchar => some 0
    | .short | .ushort => some 1
    | .int | .uint => some 2
    | .long | .ulong => some 3
    | .llong | .ullong => some 4
    | .int128 | .uint128 => some 5
    | _ => none
  let same (a b : IntKind) := a != b && (family a).isSome && family a == family b
  match p.ty, q.ty with
  | .int a, .int b => same a b && p.quals.includes q.quals
  -- Also atomic ones (GCC 14: `_Atomic int *` to `_Atomic unsigned *`).
  | .atomic (.int a) _ _, .atomic (.int b) _ _ => same a b && p.quals.includes q.quals
  | _, _ => false

/-- Convert an rvalue as if by assignment to `target` (C11 6.5.16.1),
reporting constraint violations. `what` names the context. With
`charSign` (simple assignment, a fixed parameter of a prototyped call,
`return` and a scalar initialiser), pointers to two distinct character
types that 6.5.16.1p1 refuses (`char *` to `unsigned char *`, with the same
qualifiers) are accepted with the warning `conv.char-pointer-sign`, as
GCC's -Wpointer-sign, and converted as by a cast: the node is the
`pointerToPointer` conversion with `fromCast` that `(T *)e` gives (#418),
to the target type with the typedef name `castWritten` (the target's as
written, which callers that pass the unqualified target give apart) when
it names a typedef of the target's pointer type, as a cast to that name
gives, and otherwise none (a parameter declared with an array or function
typedef, adjusted to a pointer, has no such cast). -/
def convertAssign (e : AExpr) (target : QualType) (what : String) (charSign : Bool := false)
    (castWritten : Option String := target.written) : ElabM AExpr := do
  let s ← get
  -- The value stored in an atomic object has its non-atomic type.
  let target := if target.ty.isAtomic then target.valueType else target
  let tt := target.ty
  let et := e.ty.ty
  let pos := e.loc
  let t := target.unqual.withWritten target.written
  -- An argument for a parameter of an enumerated type not yet defined
  -- (GCC: "type of formal parameter is incomplete", #176).
  if isIncompleteEnum s tt then
    fail pos "conv.incomplete" s!"{what} converts to incomplete type '{← showType target}'"
  if tt.isArithmetic && et.isArithmetic then
    requireLongDouble pos tt
    requireLongDouble pos et
    if et.same tt then return e
    if tt == .int .bool then return conv .toBool e t
    return conv .assign e t
  match tt, et with
  | .composite x, .composite y =>
    if x == y then return e
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | .int .bool, .pointer _ | .int .bool, .nullptr => return conv .toBool e t
  | .nullptr, .nullptr => return e
  | .nullptr, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | .pointer p, .pointer q =>
    -- `(void *)0` is a null pointer constant, which converts to every
    -- pointer type, including function pointers (6.3.2.3p3).
    -- Also to a differently qualified `void *`: every conversion of a null
    -- pointer constant to another pointer type is `nullToPointer`.
    if !et.same tt then
      if ← isNullPointerConstant e then return conv .nullToPointer e t
    -- Between `void *` and a function pointer is a GNU extension (ISO C
    -- 6.5.16.1p1 allows `void *` only with object pointers).
    let gnuFn := s.dialect.gnu && ((p.ty.isVoid && q.ty.isFunction) || (q.ty.isVoid && p.ty.isFunction))
    let okPointee := compatibleType s p.ty q.ty || gnuFn ||
      (p.ty.isVoid && !q.ty.isFunction) || (q.ty.isVoid && !p.ty.isFunction)
    if !okPointee then
      if charSign && charPointeeSignMismatch p q then
        discard <| namedDiag .pointerSign false pos "conv.char-pointer-sign"
          s!"pointer targets in {what} from '{← showType e.ty}' to '{← showType target}' differ in signedness"
        let written ← match castWritten with
          | some n => do
            match ← lookupOrdinary n with
            | some (.typedef w) => pure (if w.ty.same tt then some n else none)
            | _ => pure none
          | none => pure none
        return conv .pointerToPointer e (t.withWritten written) (fromCast := true)
      if transparentParamsDiffer s p.ty q.ty then
        fail pos "unsupported.transparent-union"
          s!"{what} converts between function types that differ in a parameter of a transparent union type and one of a member's type (GCC treats them as compatible; not supported)"
      let msg := s!"incompatible pointer types in {what}: '{← showType e.ty}' to '{← showType target}'"
      -- Between `void *` and a function pointer (ISO C), GCC's -Wpedantic;
      -- otherwise -Wincompatible-pointer-types, but -Wpointer-sign alone
      -- where the pointees are integer types that differ only in
      -- signedness (`int *` to `unsigned *`), which GCC accepts by default:
      -- an error if either makes it one (#473).
      if voidAndFunction p q then permissiveError pos "conv.incompatible-pointer" msg
      else
        let ipt ← namedOutcome .incompatiblePointerTypes (!s.opts.permissive) pos
        let o ← if signOnlyPointees p q then
            pure (WarningState.worse ipt (← namedOutcome .pointerSign false pos))
          else pure ipt
        reportOutcome o (.warning "conv.incompatible-pointer" msg (rangeAt pos))
    else if p.ty.isFunction && q.ty.isFunction then
      -- Qualifiers of a function type (C17 6.7.3p9 leaves them undefined)
      -- are, to GCC, attributes the function has (`const`, and `volatile`
      -- for `noreturn`): dropping them is silent, and adding them is
      -- GCC's warning (-Wdiscarded-qualifiers) that the conversion makes
      -- a qualified function pointer from an unqualified one (#384).
      let added := (if p.quals.const && !q.quals.const then ["'const' (__attribute__((const)))"] else []) ++
        (if p.quals.volatile && !q.quals.volatile then ["'volatile' (__attribute__((noreturn)))"] else [])
      if !added.isEmpty then
        warn pos "conv.qualified-function-pointer"
          s!"{what} makes a pointer to a function type qualified {" and ".intercalate added} from a pointer to one not so qualified"
    else if gnuFn then
      -- Between `void *` and a function pointer, GCC compares no
      -- qualifiers (`const void *` to `FT *`, `const FT *` to `void *`).
      pure ()
    else if !p.quals.includes q.quals then
      error pos "conv.discards-qualifiers" s!"{what} discards qualifiers from the pointed-to type"
    if et.same tt then return e
    return conv .pointerToPointer e t
  | .pointer _, _ =>
    if ← isNullPointerConstant e then return conv .nullToPointer e t
    if et.isInteger then
      -- GCC's -Wint-conversion, but from a `_Bool` or an enumerated type,
      -- which GCC rejects in every mode.
      if (match et with | .int k => k != .bool | _ => false : Bool) then
        discard <| permerror .intConversion pos "conv.int-to-pointer"
          s!"{what} makes a pointer from an integer without a cast"
      else
        permissiveError pos "conv.int-to-pointer" s!"{what} makes a pointer from an integer without a cast"
      return conv .intToPointer e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | _, .pointer _ =>
    if tt.isInteger then
      -- GCC 14 and later make this an error, which `-fpermissive` makes a
      -- warning again (#78); the conversion is then that of a cast.
      -- GCC's -Wint-conversion, but to an enumerated type, which GCC
      -- rejects in every mode.
      if tt matches .int _ then
        discard <| permerror .intConversion pos "conv.pointer-to-int"
          s!"{what} makes an integer from a pointer without a cast"
      else
        permissiveError pos "conv.pointer-to-int" s!"{what} makes an integer from a pointer without a cast"
      return conv .pointerToInt e t
    fail pos "conv.incompatible" s!"incompatible types in {what}"
  | _, _ =>
    if tt.same et then return e
    fail pos "conv.incompatible"
      s!"incompatible types in {what}: '{← showType e.ty}' to '{← showType target}'"

/-- The type of the values a member of a transparent union receives as an
argument, as GCC types it (the main variant of the member's type): its
non-atomic type, or for a bit-field GCC's type of its values
(`bitFieldOwnType`: `unsigned x : 8` takes `unsigned char` values, `unsigned
y : 3` those of the 3-bit type). `Check.transparentMemberTy` is the
checker's. -/
def transparentMemberType (s : State) (m : Member) : Option CType :=
  if m.bitField.isSome then bitFieldOwnType s m else some m.type.ty.nonAtomic

/-- The type of an argument as GCC types it, for choosing the member of a
transparent union: for a bit-field's value, GCC's type of the field
(`bitFieldOwnType`). -/
def transparentArgType (s : State) (e : AExpr) : CType :=
  ((bitFieldValue? s e).bind (bitFieldOwnType s)).getD e.ty.ty

/-- The member of a transparent union that an argument of type `argTy`
(`transparentArgType`) converts to, as GCC chooses it (black-box tests of
GCC 13 and 15, and GCC's manual), with the type of the values it receives
(`transparentMemberType`): the first member whose type is compatible with
the argument's; or a pointer member, for a pointer argument, when either
pointee is `void` or the pointees are compatible, and the member's pointee
has all the qualifiers of the argument's (between function types, none
that the argument's lacks, #384); or the first pointer member, for a null
pointer constant (`null`). A pointer member that would need its
qualifiers dropped (between function types, added) is taken only if no
member fits better, and is then marked marginal (`true`; `convertAssign`
reports it, as GCC warns). -/
def transparentChoice (s : State) (c : Composite) (argTy : CType) (null : Bool) :
    Option (Member × CType × Bool) := Id.run do
  let mut marginal : Option (Member × CType × Bool) := none
  for m in c.members do
    let some mt := transparentMemberType s m | continue
    if compatibleType s mt argTy then return some (m, mt, false)
    let .pointer l := mt | continue
    if let .pointer r := argTy then
      if l.ty.isVoid || r.ty.isVoid || compatibleType s l.ty r.ty then
        -- Between function types, a member that adds no qualifier to the
        -- argument's (`convertAssign`, #384).
        let fits := if l.ty.isFunction && r.ty.isFunction then
            (!l.quals.const || r.quals.const) && (!l.quals.volatile || r.quals.volatile)
          else l.quals.includes r.quals
        if fits then return some (m, mt, false)
        if marginal.isNone then marginal := some (m, mt, true)
    if null then return some (m, mt, false)
  return marginal

/-- Convert an argument for a parameter of type `target` (C11 6.5.2.2p7):
as if by assignment, or, for a parameter of a transparent union type (or
an atomic one) and an argument of another type, to the type of the values
of the member `transparentChoice` chooses and then into the union
(`ConvKind.toTransparentUnion`). `what` names the argument. -/
def convertArgument (e : AExpr) (target : QualType) (what : String) (charSign : Bool := false) :
    ElabM AExpr := do
  if let .composite id := target.ty.nonAtomic then
    let c ← getComposite id
    let same := match e.ty.ty with
      | .composite d => d == id
      | _ => false
    if c.transparentUnion && !same then
      let s ← get
      match transparentChoice s c (transparentArgType s e) (← isNullPointerConstant e) with
      | some (m, mt, _) =>
        if let .int (.bits ..) := mt then
          -- An argument of GCC's type of a bit-field's width, for a member
          -- of that type: not representable as a value of a standard type.
          fail e.loc "unsupported.transparent-union"
            s!"an argument for the bit-field member '{m.name.getD ""}' of a transparent union, of GCC's type of its width, is not supported"
        let mty := if m.bitField.isNone && !m.type.ty.isAtomic then m.type.unqual else .ofType mt
        let x ← convertAssign e mty what
        return conv .toTransparentUnion x target.valueType
      | none =>
        fail e.loc "conv.incompatible"
          s!"incompatible type for {what}: '{← showType e.ty}' is not the type of a member of the transparent union '{← showType target}'"
  convertAssign e target what charSign

/-- Default argument promotions (C11 6.5.2.2p6). -/
def defaultArgPromote (e : AExpr) : ElabM AExpr := do
  match e.ty.ty with
  | .float .float => return conv .defaultArgPromotion e (.ofType (.float .double))
  | .float .longDouble =>
    requireLongDouble e.loc e.ty.ty
    return e
  | _ =>
    let s ← get
    match promotedKind? s e with
    | some p =>
      -- GCC passes a value of a bit-field's type of its width
      -- (`IntKind.bits`) as one of the standard type that carries it.
      if p.isBits then return conv .defaultArgPromotion (← promote e) (intType p.carrier)
      if e.ty.ty.isIntOf p then return e
      return conv .defaultArgPromotion e (intType p)
    | none => return e

/-- Whether a composite has a const member, recursively (6.3.2.1p1). -/
partial def hasConstMember (id : CompositeId) : ElabM Bool := do
  let c ← getComposite id
  for m in c.members do
    if m.type.quals.const then return true
    if let .composite cid := m.type.ty.nonAtomic then
      if ← hasConstMember cid then return true
    if let .array e _ := m.type.ty then
      if e.quals.const then return true
  return false

/-- Whether `e` is, through parentheses, generic selections, members and
`__real__` or `__imag__`, a statement expression that GCC folds to an
lvalue past a `sizeof` or `_Alignof` marked `erasedVM`, which the frontend
keeps as a value (`State.erasedVMLvalues`), or a statement expression that
is the lvalue of one. -/
partial def erasedVMLvalue (s : State) (e : AExpr) : Bool :=
  match e.rawNode with
  | .paren x _ | .generic _ x _ _ _ | .complexPart _ x | .member x _ _ | .bitField x _ _ =>
    erasedVMLvalue s x
  | .stmtExpr _ _ v =>
    if e.cat == .lvalue then (v.map (erasedVMLvalue s)).getD false
    else s.erasedVMLvalues.contains e.loc
  | _ => false

/-- Refuse, where an lvalue is required (`what`), one that GCC makes and
the frontend does not (`erasedVMLvalue`): `({ (sizeof (int (*)[++n]), x);
}) = 1` (#447). -/
def erasedVMLvalueUse (e : AExpr) (what : String) : ElabM Unit := do
  if erasedVMLvalue (← get) e then
    fail e.loc "unsupported.stmt-expr-lvalue-erased-vm"
      (s!"a statement expression that GCC folds to an lvalue past a 'sizeof' or '_Alignof' of a " ++
       s!"variably modified type that is not evaluated, as {what}, is not supported (its value " ++
       "keeps the dropped size expression's marker, and is not an lvalue)")

/-- Check that an expression is a modifiable lvalue. -/
def checkModifiable (e : AExpr) (what : String) : ElabM Unit := do
  erasedVMLvalueUse e what
  if e.cat != .lvalue || e.ty.ty.isFunction then
    fail e.loc "expr.not-lvalue" s!"lvalue required as {what}"
  if e.ty.ty.isArray then fail e.loc "expr.not-modifiable" s!"{what} of an array"
  if e.ty.quals.const then fail e.loc "expr.read-only" s!"{what} of a read-only object"
  if !(← isComplete e.ty.ty) then fail e.loc "expr.incomplete" s!"{what} of an incomplete type"
  if let .composite id := e.ty.ty.nonAtomic then
    if ← hasConstMember id then fail e.loc "expr.read-only" s!"{what} of an object with a const member"

/-! ## Members -/

/-- Find a member by name, through anonymous members: the path of member
indices from the outer composite. -/
partial def findMember (id : CompositeId) (name : String) : ElabM (Option (List (CompositeId × Nat))) := do
  let c ← getComposite id
  for h : i in [0:c.members.size] do
    let m := c.members[i]
    match m.name with
    | some n => if n == name then return some [(id, i)]
    | none =>
      if let .composite cid := m.type.ty then
        if let some p ← findMember cid name then return some ((id, i) :: p)
  return none

/-- Apply a member path to an object expression. -/
def memberAccess (obj : AExpr) (path : List (CompositeId × Nat)) (pos : SrcPos) : ElabM AExpr := do
  let mut e := obj
  for (cid, i) in path do
    let c ← getComposite cid
    let m := c.members[i]!
    -- The member's own alignment (`Quals.align`) stays; the object's is
    -- not the member's.
    let ty := (← qualifyShared m.type e.ty.quals.cvr).withWritten m.type.written
    let node := if m.bitField.isSome then ExprNode.bitField e cid i else .member e cid i
    e := mkE node ty e.cat pos
  return e

/-! ## Literals -/

def floatConstant (pos : SrcPos) (lit : FloatLit) : ElabM AExpr := do
  -- The type and bits are `Float.literalConst`'s (`Float.literalConst_f`:
  -- an `f` literal rounds directly to binary32).
  -- A `long double` constant needs `long double` values on the target, and
  -- is rounded directly to its format (`Float.literalConst_l_binary128`).
  let (fk, v, flags) := Float.literalConst ((← target).floatFormat .longDouble) lit
  requireLongDouble pos (.float fk) "long double constants are not supported"
  if !floatSupported (← target) fk then
    fail pos "unsupported.float-format" "unsupported floating format"
  if flags.overflow then warn pos "const.float-overflow" "floating constant exceeds the range of its type"
  else if lit.mantissa != 0 && v.isZero then
    warn pos "const.float-underflow" "floating constant truncated to zero"
  if lit.imaginary then
    profileCheck pos .complex "an imaginary constant"
    return mkE (.complexConst (.zero v.format) v) (.ofType (.complex fk)) .rvalue pos
  return mkE (.floatConst v) (.ofType (.float fk)) .rvalue pos

/-- A string literal at `pos`, as an object of static storage; a
diagnostic about its escapes is at `escAt` (`litDiagPos`), or at `pos`. -/
def stringLiteral (pos : SrcPos) (lit : StrLit) (escAt : Option SrcPos := none) : ElabM AExpr := do
  let (units, ek) ← stringUnits (escAt.getD pos) lit
  let sym ← freshOwned ".str"
  modify fun s => { s with strings := s.strings.push { symbol := sym, elem := ek, units } }
  addSymbol sym .string
  let elemTy := intType ek
  return mkE (.stringLit sym) (.ofType (.array elemTy (.fixed units.size))) .lvalue pos

/-! ## Expressions -/

def sizeOfType (t : QualType) (pos : SrcPos) (what : String) : ElabM Nat := do
  match t.ty with
  | .function _ =>
    if ← gnuOk pos then return 1
    fail pos "expr.sizeof-function" s!"{what} applied to a function type"
  | .void =>
    if ← gnuOk pos then return 1
    fail pos "expr.sizeof-incomplete" s!"{what} applied to void"
  | ty =>
    match ← layoutOf? ty with
    | some l => return l.size
    | none =>
      if ty.isVLA then
        fail pos "expr.vla-size" s!"{what} needs a constant size, but '{← showType t}' is a variable length array type"
      fail pos "expr.sizeof-incomplete" s!"{what} applied to an incomplete type '{← showType t}'"

/-- The size of a variable length array type (C11 6.5.3.4p2), computed at
run time from its saved bounds: `len * size(elem)` in `size_t`, where `len`
is the value of the hidden bound (or the constant length) and `size(elem)`
the element's size, constant or computed in the same way
(`docs/AST.md`, *Variably modified types*). `none` for a type whose size is
constant. -/
partial def vmSizeOf? (t : QualType) (pos : SrcPos) : ElabM (Option AExpr) := do
  if !t.ty.isVLA then return none
  let .array e n := t.ty | return none
  let tg ← target
  let st := intType tg.sizeT
  let len : AExpr ← match n with
    | .variable b => pure (readLvalue (mkE (.var (.local b)) st .lvalue pos))
    | .fixed k => pure (intConstE k tg.sizeT pos)
    | .unspecified =>
      -- Only in function prototype scope (6.7.6.2p4), where a size that
      -- is not an integer constant expression is treated as `*`
      -- (6.7.6.2p5) and never evaluated: GCC takes the length as 0 (#63).
      if (← currentScopeKind) == .prototype then pure (intConstE 0 tg.sizeT pos)
      else fail pos "unsupported.vla-unspecified" "use of the size of a variable length array of unspecified size '[*]' is not supported"
    | .incomplete => fail pos "expr.sizeof-incomplete" s!"the size of an incomplete type '{← showType t}'"
  let el ← match ← vmSizeOf? e pos with
    | some x => pure x
    | none => pure (intConstE (← sizeOfType e pos "sizeof") tg.sizeT pos)
  return some (mkE (.arith .mul (.unsigned (tg.intWidth tg.sizeT)) len el false) st .rvalue pos)

/-- The size of the innermost element of a variable length array type
`t` that is not one (`Stmt.vlaObject`, whose size lowering computes as
`vmSizeOf?` does), with the checks `vmSizeOf?` makes. -/
partial def vlaElemSize (t : QualType) (pos : SrcPos) : ElabM Nat := do
  let .array e n := t.ty | sizeOfType t pos "sizeof"
  match n with
  | .unspecified =>
    if (← currentScopeKind) != .prototype then
      fail pos "unsupported.vla-unspecified" "use of the size of a variable length array of unspecified size '[*]' is not supported"
  | .incomplete => fail pos "expr.sizeof-incomplete" s!"the size of an incomplete type '{← showType t}'"
  | _ => pure ()
  if e.ty.isVLA then vlaElemSize e pos else sizeOfType e pos "sizeof"

/-- A constant `sizeof` or `_Alignof` node (`ExprNode.sizeofType`,
`alignofType`) of the operand type `t` and value `n`, of type `size_t`. The
bounds of a variably modified operand are not evaluated, nor need they be in
scope, so they are recorded as `[*]`. -/
def sizeConstE (mk : QualType → Nat → ExprNode) (t : QualType) (n : Nat) (pos : SrcPos) :
    ElabM AExpr := do
  let t := if (← isVMM t.ty) then eraseBounds t else t
  return mkE (mk t n) (intType (← target).sizeT) .rvalue pos

def alignOfType (t : QualType) (pos : SrcPos) : ElabM Nat := do
  match t.ty with
  | .function _ | .void =>
    if ← gnuOk pos then
      let fa := (← target).functionAlign
      return (if t.ty matches .function _ then fa else 1)
    fail pos "expr.alignof-incomplete" "_Alignof applied to an incomplete type"
  | _ =>
    -- With the alignment of an aligned typedef (`Quals.align`).
    match qualAlign? (← get) t with
    | some a => return a
    | none => fail pos "expr.alignof-incomplete" s!"_Alignof applied to an incomplete type '{← showType t}'"

/-- The symbol of a global, as used in `VarRef.global`. -/
def globalRef (idx : Nat) : ElabM (VarRef × QualType) := do
  let g := (← get).globals[idx]!
  -- By key: a later declaration can still rename it (`Elab/Symbols.lean`).
  return (.global (linkKey false idx), g.type)

def functionRef (idx : Nat) : ElabM (VarRef × QualType) := do
  let f := (← get).functions[idx]!
  return (.global (linkKey true idx), .ofType (.function f.type))

/-- The function designator for function `idx`, of its type. (A function
whose assembler name makes it share its symbol with another entity is
designated by that symbol and its own name by `resolveSymbols`.) -/
def functionDesignator (idx : Nat) (pos : SrcPos) : ElabM AExpr := do
  let f := (← get).functions[idx]!
  return mkE (.var (.global (linkKey true idx))) (.ofType (.function f.type)) .lvalue pos

def arithBinop : BinaryOp → Option ArithOp
  | .mul => some .mul | .div => some .div | .mod => some .rem | .add => some .add
  | .sub => some .sub | .shl => some .shl | .shr => some .shr | .bitAnd => some .bitAnd
  | .bitXor => some .bitXor | .bitOr => some .bitOr
  | _ => none

def cmpBinop : BinaryOp → Option CmpOp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- The element size for pointer arithmetic on `p`. -/
def pointeeSize (t : CType) (pos : SrcPos) : ElabM Nat := do
  match t with
  | .pointer p =>
    match p.ty with
    | .void | .function _ =>
      if ← gnuOk pos then return 1
      fail pos "expr.pointer-arith" "arithmetic on a pointer to void or to a function"
    | ty =>
      match ← layoutOf? ty with
      | some l => return l.size
      | none =>
        if ty.isVLA then
          fail pos "unsupported.vla-pointer-update" "this operation on a pointer to a variable length array is not supported"
        fail pos "expr.pointer-arith" "arithmetic on a pointer to an incomplete type"
  | _ => fail pos "expr.type" "expected a pointer"

/-- `p + n` or `p - n` for a pointer rvalue `p` and an integer rvalue `n`
(promoted here), scaling by the pointee's size: constant, or for a
variable length array pointee computed from its bounds (`vmPtrAdd`). -/
def ptrAddE (p n : AExpr) (sub : Bool) (pos : SrcPos) : ElabM AExpr := do
  let n ← promote n
  if let .pointer q := p.ty.ty then
    if let some sz ← vmSizeOf? q pos then
      return mkE (.vmPtrAdd p n sz sub) p.ty.unqual .rvalue pos
  let sz ← pointeeSize p.ty.ty pos
  return mkE (.ptrAdd p n sz sub) p.ty.unqual .rvalue pos

/-- Arithmetic and pointer arithmetic for `+` and `-`, and the other
arithmetic operators, on rvalues. -/
def arithmetic (op : ArithOp) (a b : AExpr) (pos : SrcPos) : ElabM AExpr := do
  let at_ := a.ty.ty
  let bt := b.ty.ty
  if op == .add || op == .sub then
    if at_.isPointer && bt.isInteger then
      return ← ptrAddE a b (op == .sub) pos
    if op == .add && at_.isInteger && bt.isPointer then
      return ← ptrAddE b a false pos
    if op == .sub && at_.isPointer && bt.isPointer then
      let (.pointer p, .pointer q) := (at_, bt) | unreachable!
      if !compatibleType (← get) p.ty q.ty then
        fail pos "expr.pointer-diff" "subtraction of pointers to incompatible types"
      if p.ty.isVLA || q.ty.isVLA then
        -- The sizes agree when the program is defined (6.5.6p9, 6.7.6.2p6).
        let some sz ← vmSizeOf? (if p.ty.isVLA then p else q) pos | unreachable!
        -- The other pointee is complete too (6.5.6p3).
        if !p.ty.isVLA then let _ ← pointeeSize at_ pos
        if !q.ty.isVLA then let _ ← pointeeSize bt pos
        return mkE (.vmPtrDiff a b sz) (intType (← target).ptrdiffT) .rvalue pos
      let sz ← pointeeSize at_ pos
      -- Both pointees are complete (6.5.6p3): `int (*)[1]` and `int (*)[]`
      -- are compatible, but the second cannot be subtracted.
      let _ ← pointeeSize bt pos
      if sz == 0 then fail pos "expr.pointer-diff" "subtraction of pointers to a zero-size type"
      return mkE (.ptrDiff a b sz) (intType (← target).ptrdiffT) .rvalue pos
  if op == .shl || op == .shr then
    if !at_.isInteger || !bt.isInteger then
      fail pos "expr.type" "shift operands must have integer type"
    let a ← promote a
    let b ← promote b
    let k ← arithKind a.ty.ty pos
    return mkE (.arith op k a b false) a.ty .rvalue pos
  let needInt := op == .rem || op == .bitAnd || op == .bitOr || op == .bitXor
  if needInt && (!at_.isInteger || !bt.isInteger) then
    fail pos "expr.type" "operands must have integer type"
  if !at_.isArithmetic || !bt.isArithmetic then
    fail pos "expr.type" s!"invalid operands to a binary operator ('{← showType a.ty}' and '{← showType b.ty}')"
  let (a, b, t) ← usualArith a b pos (split := true)
  let k ← arithKind t pos
  return mkE (.arith op k a b false) (.ofType t) .rvalue pos

def comparison (op : CmpOp) (a b : AExpr) (pos : SrcPos) : ElabM AExpr := do
  let at_ := a.ty.ty
  let bt := b.ty.ty
  let res := intType .int
  if at_.isArithmetic && bt.isArithmetic then
    if (at_.isComplex || bt.isComplex) && op != .eq && op != .ne then
      fail pos "expr.type" "ordered comparison of complex values"
    let (a, b, t) ← usualArith a b pos
    let k ← arithKind t pos
    return mkE (.cmp op (cmpKindOf k) a b false) res .rvalue pos
  let eq := op == .eq || op == .ne
  match at_, bt with
  | .pointer p, .pointer q =>
    let s ← get
    -- C11 6.5.9p2: `void *` against a pointer to an object, or a null
    -- pointer constant against any pointer. `void *` against a function
    -- pointer is a GNU extension.
    let ok := compatibleType s p.ty q.ty ||
      (eq && (voidAndObject p q || (← isNullPointerConstant a) || (← isNullPointerConstant b) ||
        (voidAndFunction p q && (← gnuOk pos))))
    -- `-fpermissive` downgrades incompatible pointer *assignment* only.
    if !ok then
      error pos "conv.incompatible-pointer" "comparison of distinct pointer types"
    if !eq && (p.ty.isFunction || q.ty.isFunction) then
      error pos "expr.type" "ordered comparison of function pointers"
    -- A null pointer constant converts to the other operand's type
    -- (6.3.2.3p3), which is not converted: so a function pointer compared
    -- with `(void *)0` stays one (C17 has no conversion between function
    -- pointers and `void *`, #327).
    if ← isNullPointerConstant b then
      return mkE (.cmp op .pointer a (nullTo b a.ty.unqual) false) res .rvalue pos
    if ← isNullPointerConstant a then
      return mkE (.cmp op .pointer (nullTo a b.ty.unqual) b false) res .rvalue pos
    -- An object pointer compared with a `void *` converts to the `void *`
    -- (6.5.9p5), not the other way round: so `(void *)(void *)0`, which
    -- is not a null pointer constant (#494), never converts to a pointer
    -- to a variable length array. Otherwise both convert to the left
    -- operand's type when they differ.
    if q.ty.isVoid && !p.ty.isVoid && !p.ty.isFunction then
      return mkE (.cmp op .pointer (conv .pointerToPointer a b.ty.unqual) b false) res .rvalue pos
    let b := if bt.same at_ then b else conv .pointerToPointer b a.ty.unqual
    return mkE (.cmp op .pointer a b false) res .rvalue pos
  | .pointer _, _ =>
    if ← isNullPointerConstant b then
      if !eq then error pos "expr.type" "ordered comparison of a pointer with a null pointer constant"
      return mkE (.cmp op .pointer a (conv .nullToPointer b a.ty.unqual) false) res .rvalue pos
    if bt.isInteger then
      permissiveError pos "conv.int-to-pointer" "comparison between a pointer and an integer"
      return mkE (.cmp op .pointer a (conv .intToPointer b a.ty.unqual) false) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, .pointer _ =>
    if ← isNullPointerConstant a then
      if !eq then error pos "expr.type" "ordered comparison of a pointer with a null pointer constant"
      return mkE (.cmp op .pointer (conv .nullToPointer a b.ty.unqual) b false) res .rvalue pos
    if at_.isInteger then
      permissiveError pos "conv.int-to-pointer" "comparison between a pointer and an integer"
      return mkE (.cmp op .pointer (conv .intToPointer a b.ty.unqual) b false) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  -- C23 6.5.9p2: two `nullptr_t` operands, or one and a null pointer
  -- constant, compare equal.
  | .nullptr, .nullptr =>
    if !eq then fail pos "expr.type" "ordered comparison of nullptr_t values"
    return mkE (.cmp op .pointer a b false) res .rvalue pos
  | .nullptr, _ =>
    if eq && (← isNullPointerConstant b) then
      return mkE (.cmp op .pointer a (conv .nullToPointer b a.ty.unqual) false) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, .nullptr =>
    if eq && (← isNullPointerConstant a) then
      return mkE (.cmp op .pointer (conv .nullToPointer a b.ty.unqual) b false) res .rvalue pos
    fail pos "expr.type" "invalid operands to a comparison"
  | _, _ => fail pos "expr.type" "invalid operands to a comparison"

def requireScalar (e : AExpr) (what : String) : ElabM Unit := do
  if !e.ty.ty.isScalar then fail e.loc "expr.type" s!"{what} must have scalar type"
  requireLongDouble e.loc e.ty.ty

end LeanCFrontend.Elab
