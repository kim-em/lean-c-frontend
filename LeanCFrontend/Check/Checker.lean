/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.WellTyped
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeSet

/-!
# The checker

`checkWellTyped t p` decides `WellTyped t p` (`LeanCFrontend.Check.WellTyped`)
in one pass over the program, and `LeanCFrontend.Check.Soundness` proves that
it is sound. It never uses the elaborator: each fact is re-derived from the
rules in the specification.

Symbols, the local objects of a function, the names in scope and the
visible labels live in hash maps and sets, so each reference is checked in
constant time; `switch` labels are checked for overlap by sorting. Local
conditions of nodes are decided by the `Decidable` instances of their
specification predicates.

Statements carry no source positions in the AST, so an error in a statement
names the enclosing function and the nearest expression's position.
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-! ## Decidability of the local conditions -/

section
variable {Γ : Env}

instance : Decidable (Common Γ T cat) := by unfold Common; infer_instance
instance : Decidable (IntConstOK Γ v T cat) := by
  unfold IntConstOK; repeat' (first | infer_instance | split)
instance : Decidable (FloatConstOK bits T cat) := by
  unfold FloatConstOK; repeat' (first | infer_instance | split)
instance : Decidable (ConvPairOK Γ k s d) := by
  unfold ConvPairOK; repeat' (first | infer_instance | split)
instance : Decidable (ConvOK Γ k x T) := by
  unfold ConvOK; repeat' (first | infer_instance | split)
instance : Decidable (UnaryOK Γ op k x T cat) := by unfold UnaryOK; infer_instance
instance : Decidable (LogNotOK Γ x T cat) := by unfold LogNotOK; infer_instance
instance : Decidable (ArithOK Γ op k l r T cat) := by unfold ArithOK; infer_instance
instance : Decidable (CmpOK Γ op k l r T cat) := by
  unfold CmpOK; repeat' (first | infer_instance | split)
instance : Decidable (PtrAddOK Γ p i sz T cat) := by unfold PtrAddOK; infer_instance
instance : Decidable (LogicOK Γ l r T cat) := by unfold LogicOK; infer_instance
instance : Decidable (CondOK Γ c a b T cat) := by unfold CondOK; infer_instance
instance : Decidable (CommaOK r T cat) := by unfold CommaOK; infer_instance
instance : Decidable (DerefOK x T cat) := by
  unfold DerefOK; repeat' (first | infer_instance | split)
instance : Decidable (AddrOfOK x T cat) := by unfold AddrOfOK; infer_instance
instance : Decidable (MemberOK Γ bit x c i T cat) := by
  unfold MemberOK; repeat' (first | infer_instance | split)
instance : Decidable (LvalueShapeOK Γ l) := by unfold LvalueShapeOK; infer_instance
instance : Decidable (AssignOK Γ l r T cat) := by unfold AssignOK; infer_instance
instance : Decidable (CompoundAssignOK Γ op k l r ct a b T cat) := by
  unfold CompoundAssignOK; infer_instance
instance : Decidable (PtrCompoundAssignOK Γ l i sz T cat) := by
  unfold PtrCompoundAssignOK; infer_instance
instance : Decidable (IncDecOK Γ l k ct T cat) := by unfold IncDecOK; infer_instance
instance : Decidable (PtrIncDecOK Γ l sz T cat) := by unfold PtrIncDecOK; infer_instance
instance : Decidable (CallOK Γ fn args ft T cat) := by unfold CallOK; infer_instance
instance : Decidable (BuiltinOK Γ b args T cat) := by
  unfold BuiltinOK; repeat' (first | infer_instance | split)
instance : Decidable (VaArgOK Γ ap T cat) := by unfold VaArgOK; infer_instance
instance : Decidable (AtomicObjOK Γ x) := by
  unfold AtomicObjOK; repeat' (first | infer_instance | split)
instance : Decidable (AtomicLoadOK Γ x o T cat) := by unfold AtomicLoadOK; infer_instance
instance : Decidable (AtomicStoreOK Γ x v o T cat) := by unfold AtomicStoreOK; infer_instance
instance : Decidable (AtomicExchangeOK Γ x v T cat) := by unfold AtomicExchangeOK; infer_instance
instance : Decidable (RMWOpOK Γ op A v) := by
  unfold RMWOpOK; repeat' (first | infer_instance | split)
instance : Decidable (AtomicRMWOK Γ op x v T cat) := by unfold AtomicRMWOK; infer_instance
instance : Decidable (AtomicCmpxchgOK Γ x e d s f T cat) := by unfold AtomicCmpxchgOK; infer_instance
instance : Decidable (FenceOK T cat) := by unfold FenceOK; infer_instance
instance : Decidable (StmtExprValueOK v T cat) := by
  unfold StmtExprValueOK; repeat' (first | infer_instance | split)
instance : Decidable (StoreOK Γ O path v) := by
  unfold StoreOK; repeat' (first | infer_instance | split)
instance : Decidable (StringStepOK Γ O path units count) := by
  unfold StringStepOK; repeat' (first | infer_instance | split)
instance : Decidable (CondExprOK Γ c) := by unfold CondExprOK; infer_instance
instance : Decidable (CompositeWF t p C) := by unfold CompositeWF; infer_instance
instance : Decidable (EnumWF t e) := by unfold EnumWF; infer_instance
instance : Decidable (StringWF t s) := by unfold StringWF; infer_instance
instance : Decidable (ParamsOK t p f b) := by unfold ParamsOK; infer_instance

end

/-! ## Errors -/

/-- A checker failure: what failed, and where. A failure on elaborator output
is a frontend bug. -/
structure CheckError where
  loc : Option SrcPos
  msg : String
  deriving Repr, Inhabited, BEq

instance : ToString CheckError where
  toString e := match e.loc with
    | some l => s!"{l}: internal error (checker): {e.msg}"
    | none => s!"internal error (checker): {e.msg}"

abbrev Check := Except CheckError Unit

def failAt (loc : Option SrcPos) (msg : String) : Check := .error ⟨loc, msg⟩

/-- Require a condition. -/
def req (b : Bool) (loc : Option SrcPos) (msg : String) : Check :=
  if b then .ok () else failAt loc msg

/-- `req` with a message computed only on failure. -/
def reqL (b : Bool) (loc : Option SrcPos) (msg : Unit → String) : Check :=
  if b then .ok () else failAt loc (msg ())

/-! ## Helpers -/

/-- Insert names into a set, failing on a name already present (or
repeated). -/
def insertFresh (s : Std.HashSet String) : List String → Option (Std.HashSet String)
  | [] => some s
  | x :: xs => if s.contains x then none else insertFresh (s.insert x) xs

/-- The first element of a list that occurs earlier in it (or in `s`). -/
def firstDup (s : Std.HashSet String) : List String → Option String
  | [] => none
  | x :: xs => if s.contains x then some x else firstDup (s.insert x) xs

/-- `insertFresh` for the persistent sets of names in scope. -/
def insertFreshT (s : Std.TreeSet String compare) : List String → Option (Std.TreeSet String compare)
  | [] => some s
  | x :: xs => if s.contains x then none else insertFreshT (s.insert x) xs

/-- Check every element of a list. -/
def forAllL (f : α → Check) : List α → Check
  | [] => .ok ()
  | x :: xs => do f x; forAllL f xs

mutual
/-- Whether some part of a type is `const` (`ConstWithin`), given for each
composite whether some part of one of its members is (`T`; `true` for a
composite out of its range). -/
def constTyB (T : Array Bool) : QualType → Bool
  | .mk ty q _ => q.const || constCTyB T ty
/-- `constTyB` of an unqualified type. -/
def constCTyB (T : Array Bool) : CType → Bool
  | .array e _ => constTyB T e
  | .composite c => T[c]?.getD true
  | .atomic b _ _ => constCTyB T b
  | _ => false
end

/-- One round of computing the composites with a `const` part. -/
def constStep (p : Program) (T : Array Bool) : Array Bool :=
  p.composites.map fun C => C.members.any fun m => constTyB T m.type

/-- Iterate `constStep` from `T` until nothing changes, at most `k` times.
From all `false`, the table only grows, so the nesting depth of composites
bounds the number of rounds. -/
def constIter (p : Program) : Nat → Array Bool → Array Bool
  | 0, T => T
  | k + 1, T =>
    let T' := constStep p T
    if T' == T then T else constIter p k T'

/-- Whether `T` marks every composite with a member with a `const` part
(sound: `stableB_sound`). -/
def stableB (p : Program) (T : Array Bool) : Bool :=
  (List.range p.composites.size).all fun c =>
    match p.composites[c]? with
    | some C => !(C.members.toList.any fun m => constTyB T m.type) || T[c]? == some true
    | none => true

/-- For each composite, whether some part of it is `const`: the least fixed
point of `constStep`, checked by `stableB`; if the check fails, every
composite (which only makes the checker stricter). Linear in the size of
the composite table times its nesting depth. -/
def constTable (p : Program) : Array Bool :=
  let n := p.composites.size
  let T := constIter p (n + 1) (Array.replicate n false)
  if stableB p T then T else Array.replicate n true

mutual
/-- Decide `Compatible` (sound: `compatB_sound`). -/
def compatB (t : Target) (p : Program) : CType → CType → Bool
  | a, b =>
    decide (a.erase = b.erase) ||
    match a, b with
    | .enum e, .int k => decide (intKindOf p (.enum e) = some k)
    | .int k, .enum e => decide (intKindOf p (.enum e) = some k)
    | .pointer (.mk x xq _), .pointer (.mk y yq _) => decide (xq = yq) && compatB t p x y
    | .array (.mk x xq _) n, .array (.mk y yq _) m =>
      decide (xq = yq) && compatB t p x y && decide (n = m ∨ n = .incomplete ∨ m = .incomplete)
    | .atomic x xs xa, .atomic y ys ya => decide (xs = ys ∧ xa = ya) && compatB t p x y
    | .function (.mk (.mk r rq _) ps v pr), .function (.mk (.mk r' rq' _) qs v' pr') =>
      decide (rq = rq') && compatB t p r r' &&
      match pr, pr' with
      | true, true => decide (v = v') && compatParamsB t p ps qs
      | false, false => true
      | true, false => !v && ps.all fun q => decide (SelfPromoting t p q.ty)
      | false, true => !v' && qs.all fun q => decide (SelfPromoting t p q.ty)
    | _, _ => false

/-- Decide `ParamsCompatible`. -/
def compatParamsB (t : Target) (p : Program) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk a _ _ :: as, .mk b _ _ :: bs => compatB t p a b && compatParamsB t p as bs
  | _, _ => false
end

/-- Decide `PointeesCompatible`. -/
def ptrPairCompat (t : Target) (p : Program) : CType → CType → Bool
  | .pointer a, .pointer b => compatB t p a.ty b.ty
  | _, _ => false

/-- No two of the ranges overlap: each has `lo ≤ hi`, and sorted by `lo`
each ends before the next begins. -/
def chainB : List (Int × Int) → Bool
  | a :: b :: rest => decide (a.2 < b.1) && chainB (b :: rest)
  | _ => true

def rangesDisjointB (rs : List (Int × Int)) : Bool :=
  rs.all (fun r => decide (r.1 ≤ r.2)) && chainB (rs.mergeSort fun a b => decide (a.1 ≤ b.1))

/-! ## Contexts -/

/-- What a symbol names. -/
inductive Sym where
  | global (g : GlobalVar)
  | function (f : FunctionDecl)
  | string (s : StringData)

/-- The checker's environment: the specification's `Env`, plus indexes. -/
structure Ctx where
  env : Env
  syms : Std.HashMap String Sym
  vars : Std.HashMap String LocalVar := {}
  /-- A persistent set: blocks extend it without copying the enclosing
  block's. -/
  scope : Std.TreeSet String compare := ∅
  labels : Std.HashSet String := {}
  /-- The enclosing function, for messages. -/
  fnName : String := ""
  /-- `constTable` of the program. -/
  consts : Array Bool := #[]

def Ctx.fnMsg (C : Ctx) (m : String) : String :=
  if C.fnName.isEmpty then m else s!"in function '{C.fnName}': {m}"

def buildSyms (p : Program) : Std.HashMap String Sym :=
  let m := p.globals.toList.foldl (fun m g => m.insert g.symbol (.global g)) {}
  let m := p.functions.toList.foldl (fun m f => m.insert f.symbol (.function f)) m
  p.strings.toList.foldl (fun m s => m.insert s.symbol (.string s)) m

def buildVars (vs : List LocalVar) : Std.HashMap String LocalVar :=
  vs.foldl (fun m v => m.insert v.name v) {}

/-- The locals of a block or statement expression: fresh in scope, distinct,
and objects of the function. Returns the new scope set. -/
def localsFresh (C : Ctx) (locals : Array String) : Option (Std.TreeSet String compare) :=
  if locals.toList.all (fun x => (C.vars[x]?).isSome) then insertFreshT C.scope locals.toList
  else none

/-! ## Expressions and statements -/

section
variable (C : Ctx)

def common (T : QualType) (cat : ValueCat) (loc : SrcPos) : Check :=
  req (decide (Common C.env T cat)) loc
    (C.fnMsg "type refers to a missing composite or enum, or a long double value")

end

mutual

def checkExpr (C : Ctx) : Expr → Check
  | .mk (.var (.local n)) T cat loc => do
    common C T cat loc
    match C.vars[n]? with
    | some v =>
      req (decide (cat = .lvalue ∧ v.name = n ∧ T.erase = v.type.erase) && C.scope.contains n) loc
        (C.fnMsg s!"local '{n}': not in scope, not an lvalue, or wrong type (6.5.1)")
    | none => failAt loc (C.fnMsg s!"reference to an unknown local '{n}'")
  | .mk (.var (.global s)) T cat loc => do
    common C T cat loc
    match C.syms[s]? with
    | some (.global g) =>
      req (decide (cat = .lvalue ∧ g.symbol = s ∧ T.quals = g.type.quals) &&
          compatB C.env.target C.env.prog T.ty g.type.ty) loc
        (C.fnMsg s!"object '{s}': not an lvalue of a type compatible with its declared type (6.5.1, 6.2.7)")
    | some (.function f) =>
      req (decide (cat = .lvalue ∧ f.symbol = s ∧ T.quals = {}) &&
          compatB C.env.target C.env.prog T.ty (.function f.type)) loc
        (C.fnMsg s!"function designator '{s}' does not have a type compatible with the function's (6.5.1, 6.2.7)")
    | _ => failAt loc (C.fnMsg s!"reference to an unknown symbol '{s}'")
  | .mk (.intConst v) T cat loc => do
    common C T cat loc
    req (decide (IntConstOK C.env v T cat)) loc
      (C.fnMsg s!"integer constant {v} is not a representable rvalue of its type (6.4.4.1)")
  | .mk (.floatConst bits) T cat loc => do
    common C T cat loc
    req (decide (FloatConstOK bits T cat)) loc (C.fnMsg "malformed floating constant (6.4.4.2)")
  | .mk (.stringLit s) T cat loc => do
    common C T cat loc
    match C.syms[s]? with
    | some (.string sd) =>
      req (decide (cat = .lvalue ∧ sd.symbol = s ∧ StringTypeOK sd T)) loc
        (C.fnMsg s!"string literal '{s}' does not have its array type (6.4.5)")
    | _ => failAt loc (C.fnMsg s!"unknown string literal '{s}'")
  | .mk (.conv k x) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ ConvOK C.env k x T)) loc
      (C.fnMsg s!"conversion {repr k}: the source and target types are not an allowed pair (6.3)")
    checkExpr C x
  | .mk (.unary op k x) T cat loc => do
    common C T cat loc
    req (decide (UnaryOK C.env op k x T cat)) loc
      (C.fnMsg "unary operator: operand, result type and arithmetic disagree (6.5.3.3)")
    checkExpr C x
  | .mk (.logNot x) T cat loc => do
    common C T cat loc
    req (decide (LogNotOK C.env x T cat)) loc (C.fnMsg "'!' needs a scalar rvalue (6.5.3.3)")
    checkExpr C x
  | .mk (.arith op k l r) T cat loc => do
    common C T cat loc
    req (decide (ArithOK C.env op k l r T cat)) loc
      (C.fnMsg s!"arithmetic {repr op} at {repr k}: operand types do not match (6.5.5-6.5.12)")
    checkExpr C l
    checkExpr C r
  | .mk (.cmp op k l r) T cat loc => do
    common C T cat loc
    req (decide (CmpOK C.env op k l r T cat)) loc
      (C.fnMsg s!"comparison at {repr k}: operand types do not match (6.5.8, 6.5.9)")
    checkExpr C l
    checkExpr C r
  | .mk (.ptrAdd ptr idx sz _) T cat loc => do
    common C T cat loc
    req (decide (PtrAddOK C.env ptr idx sz T cat)) loc
      (C.fnMsg "pointer arithmetic: operand types or element size wrong (6.5.6)")
    checkExpr C ptr
    checkExpr C idx
  | .mk (.ptrDiff l r sz) T cat loc => do
    common C T cat loc
    req (decide (cat = .rvalue ∧ l.cat = .rvalue ∧ r.cat = .rvalue ∧
        T.ty = .int C.env.target.ptrdiffT ∧ ptrElemSize C.env.target C.env.prog l.ty.ty = some sz ∧
        sz > 0) &&
      ptrPairCompat C.env.target C.env.prog l.ty.ty r.ty.ty) loc
      (C.fnMsg "pointer subtraction: incompatible pointers or wrong element size (6.5.6)")
    checkExpr C l
    checkExpr C r
  | .mk (.logAnd l r) T cat loc => do
    common C T cat loc
    req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'&&' needs scalar rvalues (6.5.13)")
    checkExpr C l
    checkExpr C r
  | .mk (.logOr l r) T cat loc => do
    common C T cat loc
    req (decide (LogicOK C.env l r T cat)) loc (C.fnMsg "'||' needs scalar rvalues (6.5.14)")
    checkExpr C l
    checkExpr C r
  | .mk (.cond c a b) T cat loc => do
    common C T cat loc
    req (decide (CondOK C.env c a b T cat)) loc
      (C.fnMsg "conditional: arms do not have the result type (6.5.15)")
    checkExpr C c
    checkExpr C a
    checkExpr C b
  | .mk (.comma l r) T cat loc => do
    common C T cat loc
    req (decide (CommaOK r T cat)) loc (C.fnMsg "comma: result type is not the right operand's (6.5.17)")
    checkExpr C l
    checkExpr C r
  | .mk (.deref x) T cat loc => do
    common C T cat loc
    req (decide (DerefOK x T cat)) loc (C.fnMsg "'*' needs a pointer rvalue, gives its pointee lvalue (6.5.3.2)")
    checkExpr C x
  | .mk (.addrOf x) T cat loc => do
    common C T cat loc
    req (decide (AddrOfOK x T cat)) loc
      (C.fnMsg "'&' needs a non-bit-field lvalue, gives a pointer to its type (6.5.3.2)")
    checkExpr C x
  | .mk (.member x c i) T cat loc => do
    common C T cat loc
    req (decide (MemberOK C.env false x c i T cat)) loc
      (C.fnMsg s!"member {i} of composite {c}: out of range, a bit-field, or wrong type (6.5.2.3)")
    checkExpr C x
  | .mk (.bitField x c i) T cat loc => do
    common C T cat loc
    req (decide (MemberOK C.env true x c i T cat)) loc
      (C.fnMsg s!"bit-field {i} of composite {c}: out of range, not a bit-field, or wrong type (6.5.2.3)")
    checkExpr C x
  | .mk (.assign l r) T cat loc => do
    common C T cat loc
    req (decide (AssignOK C.env l r T cat) && !constTyB C.consts l.ty)
      loc (C.fnMsg "assignment: not a modifiable lvalue, or operand types differ (6.5.16.1)")
    checkExpr C l
    checkExpr C r
  | .mk (.compoundAssign op k l r ct toC fromC) T cat loc => do
    common C T cat loc
    req (decide (CompoundAssignOK C.env op k l r ct toC fromC T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "compound assignment: operands, computation type or conversions wrong (6.5.16.2)")
    checkExpr C l
    checkExpr C r
  | .mk (.ptrCompoundAssign l idx sz _) T cat loc => do
    common C T cat loc
    req (decide (PtrCompoundAssignOK C.env l idx sz T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer compound assignment: operands or element size wrong (6.5.16.2)")
    checkExpr C l
    checkExpr C idx
  | .mk (.incDec _ _ l k ct) T cat loc => do
    common C T cat loc
    req (decide (IncDecOK C.env l k ct T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "increment/decrement: not a modifiable arithmetic lvalue, or wrong arithmetic (6.5.2.4)")
    checkExpr C l
  | .mk (.ptrIncDec _ _ l sz) T cat loc => do
    common C T cat loc
    req (decide (PtrIncDecOK C.env l sz T cat) &&
        !constTyB C.consts l.ty)
      loc (C.fnMsg "pointer increment/decrement: not a modifiable lvalue or wrong element size (6.5.2.4)")
    checkExpr C l
  | .mk (.call fn ⟨args⟩ ft) T cat loc => do
    common C T cat loc
    req (decide (CallOK C.env fn ⟨args⟩ ft T cat)) loc
      (C.fnMsg "call: callee type, argument count or argument types wrong (6.5.2.2)")
    checkExpr C fn
    checkExprs C args
  | .mk (.builtin b ⟨args⟩) T cat loc => do
    common C T cat loc
    req (decide (BuiltinOK C.env b ⟨args⟩ T cat)) loc
      (C.fnMsg s!"builtin {repr b}: wrong operands or result type")
    checkExprs C args
  | .mk (.vaArg ap) T cat loc => do
    common C T cat loc
    req (decide (VaArgOK C.env ap T cat)) loc (C.fnMsg "va_arg: wrong operand or type (7.16.1.1)")
    checkExpr C ap
  | .mk (.compoundLit n ⟨init⟩) T cat loc => do
    common C T cat loc
    match C.vars[n]? with
    | some v => do
      req (decide (cat = .lvalue ∧ v.name = n ∧ T.erase = v.type.erase) && C.scope.contains n) loc
        (C.fnMsg s!"compound literal '{n}': not in scope or wrong type (6.5.2.5)")
      checkSteps C v.type.ty loc init
    | none => failAt loc (C.fnMsg s!"compound literal '{n}' is not an object of the function")
  | .mk (.atomicLoad x o) T cat loc => do
    common C T cat loc
    req (decide (AtomicLoadOK C.env x o T cat)) loc
      (C.fnMsg s!"atomic load ({o.name}): not a lock-free object, a load order, or its value type (7.17.7.2)")
    checkExpr C x
  | .mk (.atomicStore x v o) T cat loc => do
    common C T cat loc
    req (decide (AtomicStoreOK C.env x v o T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg s!"atomic store ({o.name}): not a modifiable lock-free object, a store order, or the value type (7.17.7.1)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicExchange x v _) T cat loc => do
    common C T cat loc
    req (decide (AtomicExchangeOK C.env x v T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg "atomic exchange: not a modifiable lock-free object, or the value type (7.17.7.3)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicRMW op x v _ _) T cat loc => do
    common C T cat loc
    req (decide (AtomicRMWOK C.env op x v T cat) && !constTyB C.consts x.ty) loc
      (C.fnMsg "atomic read-modify-write: not a modifiable lock-free object, or the operation, operand or computation type is wrong (7.17.7.5)")
    checkExpr C x
    checkExpr C v
  | .mk (.atomicCompareExchange x e d _ s f) T cat loc => do
    common C T cat loc
    req (decide (AtomicCmpxchgOK C.env x e d s f T cat) && !constTyB C.consts x.ty &&
        !constTyB C.consts e.ty) loc
      (C.fnMsg s!"atomic compare-exchange ({s.name}, {f.name}): the objects, value types or orders are wrong (7.17.7.4)")
    checkExpr C x
    checkExpr C e
    checkExpr C d
  | .mk (.atomicFence _) T cat loc => do
    common C T cat loc
    req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_thread_fence is a void rvalue (7.17.4)")
  | .mk (.atomicSignalFence _) T cat loc => do
    common C T cat loc
    req (decide (FenceOK T cat)) loc (C.fnMsg "atomic_signal_fence is a void rvalue (7.17.4)")
  | .mk (.stmtExpr locals ⟨body⟩ value) T cat loc => do
    common C T cat loc
    req (decide (StmtExprValueOK value T cat)) loc
      (C.fnMsg "statement expression: result type is not the value's")
    match localsFresh C locals with
    | some sc =>
      let sc' := locals.toList ++ C.env.scope
      let newLabels := labelsOf sc' body
      match insertFresh C.labels (newLabels.map Prod.fst) with
      | some ls =>
        let C' : Ctx := { C with env := C.env.enterStmtExpr locals ⟨body⟩, scope := sc, labels := ls }
        checkStmts C' loc body
        checkOptExpr C' value
      | none => failAt loc (C.fnMsg "statement expression: duplicate label (6.8.1)")
    | none => failAt loc (C.fnMsg "statement expression: its locals are unknown, repeated or already in scope")

def checkExprs (C : Ctx) : List Expr → Check
  | [] => .ok ()
  | e :: es => do checkExpr C e; checkExprs C es

def checkOptExpr (C : Ctx) : Option Expr → Check
  | none => .ok ()
  | some e => checkExpr C e

def checkOptCond (C : Ctx) : Option Expr → Check
  | none => .ok ()
  | some c => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "for: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c

def checkStep (C : Ctx) (O : CType) (loc : SrcPos) : InitStep → Check
  | .store path v => do
    req (decide (StoreOK C.env O path v)) v.loc
      (C.fnMsg "initialisation: the path does not resolve, or the value has the wrong type (6.7.9)")
    checkExpr C v
  | .zero path =>
    req (pathType C.env.prog O path.toList).isSome loc
      (C.fnMsg "zero initialisation: the path does not resolve (6.7.9)")
  | .string path units count =>
    req (decide (StringStepOK C.env O path units count)) loc
      (C.fnMsg "string initialisation: not a character array, or too many units (6.7.9p14)")

def checkSteps (C : Ctx) (O : CType) (loc : SrcPos) : List InitStep → Check
  | [] => .ok ()
  | s :: ss => do checkStep C O loc s; checkSteps C O loc ss

/-- Check a statement. `loc` is the position of the nearest enclosing
expression, for messages. -/
def checkStmt (C : Ctx) (loc : SrcPos) : Stmt → Check
  | .expr e => checkExpr C e
  | .init n ⟨steps⟩ =>
    match C.vars[n]? with
    | some v => do
      req (decide (v.name = n) && C.scope.contains n) loc
        (C.fnMsg s!"initialisation of '{n}', which is not in scope")
      checkSteps C v.type.ty loc steps
    | none => failAt loc (C.fnMsg s!"initialisation of an unknown object '{n}'")
  | .block locals ⟨body⟩ =>
    match localsFresh C locals with
    | some sc => checkStmts { C with env := C.env.enterBlock locals, scope := sc } loc body
    | none => failAt loc (C.fnMsg "block: its locals are unknown, repeated or already in scope")
  | .ite c a b => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "if: the condition is not a scalar rvalue (6.8.4.1)")
    checkExpr C c
    checkStmt C c.loc a
    checkStmt C c.loc b
  | .while c s => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "while: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c
    checkStmt { C with env := C.env.enterLoop } c.loc s
  | .doWhile s c => do
    req (decide (CondExprOK C.env c)) c.loc (C.fnMsg "do: the condition is not a scalar rvalue (6.8.5)")
    checkExpr C c
    checkStmt { C with env := C.env.enterLoop } c.loc s
  | .for cnd step s => do
    checkOptCond C cnd
    checkOptExpr C step
    checkStmt { C with env := C.env.enterLoop } loc s
  | .switch e s =>
    match switchKindOf C.env.target e.ty.ty with
    | some k => do
      req (decide (e.cat = .rvalue)) e.loc (C.fnMsg "switch: the controlling expression is not an rvalue")
      checkExpr C e
      let cs := casesAcc C.env.scope [] s
      req (rangesDisjointB (cs.filterMap (·.1.range?)) &&
          decide ((cs.filter (·.1 = .dflt)).length ≤ 1)) e.loc
        (C.fnMsg "switch: duplicate case value or default label (6.8.4.2p3)")
      checkStmt { C with env := C.env.enterSwitch k } e.loc s
    | none => failAt e.loc (C.fnMsg "switch: the controlling expression is not of a promoted integer type (6.8.4.2)")
  | .case lo hi s =>
    match C.env.switchKind with
    | some k => do
      req (decide (Representable C.env.target k lo ∧ Representable C.env.target k hi ∧ lo ≤ hi)) loc
        (C.fnMsg s!"case {lo}: not a value of the controlling type (6.8.4.2p5)")
      checkStmt C loc s
    | none => failAt loc (C.fnMsg "case label outside a switch (6.8.1p2)")
  | .default s => do
    req C.env.switchKind.isSome loc (C.fnMsg "default label outside a switch (6.8.1p2)")
    checkStmt C loc s
  | .label _ s => checkStmt C loc s
  | .goto n => req (C.labels.contains n) loc (C.fnMsg s!"goto to an undefined label '{n}' (6.8.6.1)")
  | .break => req C.env.canBreak loc (C.fnMsg "break outside a loop or switch (6.8.6.3)")
  | .continue => req C.env.canContinue loc (C.fnMsg "continue outside a loop (6.8.6.2)")
  | .ret none => req (decide (C.env.ret.ty = .void)) loc
      (C.fnMsg "return without a value in a function not returning void (6.8.6.4)")
  | .ret (some e) => do
    req (decide (e.cat = .rvalue ∧ e.ty.ty.erase = C.env.ret.ty.nonAtomic.erase)) e.loc
      (C.fnMsg "return: the value does not have the return type (6.8.6.4)")
    checkExpr C e
  | .null => .ok ()

def checkStmts (C : Ctx) (loc : SrcPos) : List Stmt → Check
  | [] => .ok ()
  | s :: ss => do checkStmt C loc s; checkStmts C loc ss

end

/-! ## Declarations and programs -/

/-- `addrNotThreadLocal`, given the thread-local symbols (computed once per
program). -/
def addrOK (tls : List String) : DataItem → Bool
  | .addr s _ => !(tls.contains s)
  | _ => true

def checkGlobal (C : Ctx) (tls : List String) (g : GlobalVar) : Check := do
  let t := C.env.target
  let p := C.env.prog
  req (tyOK p g.type.ty) g.loc s!"object '{g.name}': its type refers to a missing composite or enum"
  req (!g.init.isSome || decide (g.status = .definition)) g.loc
    s!"object '{g.name}': an initialiser on a non-definition"
  req (decide (g.status = .declaration) || isCompleteObj t p g.type.ty) g.loc
    s!"object '{g.name}': a definition of incomplete type (6.7p7)"
  req (!g.tlsModel.isSome || g.threadLocal) g.loc
    s!"object '{g.name}': a TLS model on an object that is not thread-local"
  match g.init with
  | some gi => do
    req (decide (InitAgrees t p g.type gi)) g.loc
      s!"object '{g.name}': the flattened initialiser does not cover the object or disagrees with the typed one"
    checkExprs C (scalarExprs [] gi.typed)
    req (gi.flat.toList.all (addrOK tls)) g.loc
      s!"object '{g.name}': the initialiser takes the address of a thread-local object, which is not an address constant (6.6p9)"
  | none => .ok ()

def checkFunction (C0 : Ctx) (f : FunctionDecl) : Check := do
  let t := C0.env.target
  let p := C0.env.prog
  req (tyOK p (.function f.type)) f.loc
    s!"function '{f.name}': its type refers to a missing composite or enum"
  req (!f.body.isSome || decide (f.definition ≠ .none)) f.loc
    s!"function '{f.name}': a body without a definition"
  match f.body with
  | none => .ok ()
  | some b => do
    let Γ := Env.ofFunction t p f b
    req ((insertFresh {} (Γ.vars.map (·.name))).isSome) f.loc
      s!"function '{f.name}': two automatic objects with the same name"
    req (Γ.vars.all fun v => tyOK p v.type.ty && isCompleteObj t p v.type.ty) f.loc
      s!"function '{f.name}': an automatic object of incomplete type or with a dangling type reference"
    req (decide (ParamsOK t p f b)) f.loc
      s!"function '{f.name}': the parameters do not agree with the function type (6.9.1)"
    req (isBlockStmt b.body) f.loc s!"function '{f.name}': the body is not a block"
    match insertFreshT ∅ Γ.scope, insertFresh {} (Γ.labels.map Prod.fst) with
    | some sc, some ls =>
      checkStmt { env := Γ, syms := C0.syms, consts := C0.consts, vars := buildVars Γ.vars, scope := sc, labels := ls,
                  fnName := f.name } f.loc b.body
    | some _, none => failAt f.loc s!"function '{f.name}': duplicate label (6.8.1p3)"
    | none, _ => failAt f.loc s!"function '{f.name}': duplicate parameter name"

/-- Decide `WellTyped t p`. -/
def checkWellTyped (t : Target) (p : Program) : Except CheckError Unit := do
  req (decide (p.target = t.name)) none s!"the program is for target '{p.target}', not '{t.name}'"
  reqL (insertFresh {} (allSymbols p)).isSome none fun _ =>
    s!"two entities with the same symbol '{(firstDup {} (allSymbols p)).getD ""}'"
  forAllL (fun c => req (decide (CompositeWF t p c)) none
    s!"composite '{c.tag.getD "<anonymous>"}': a member does not agree with the layout table") p.composites.toList
  forAllL (fun e => req (decide (EnumWF t e)) none
    s!"enum '{e.tag.getD "<anonymous>"}': an enumerator is not representable in the compatible type") p.enums.toList
  forAllL (fun s => req (decide (StringWF t s)) none
    s!"string literal '{s.symbol}': a code unit does not fit the element type") p.strings.toList
  let C0 : Ctx := { env := Env.global t p, syms := buildSyms p, consts := constTable p }
  let tls := threadLocalSymbols p
  forAllL (checkGlobal C0 tls) p.globals.toList
  forAllL (checkFunction C0) p.functions.toList

end LeanCFrontend.Check
