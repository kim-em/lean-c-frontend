/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.EraseEnums.Defs
import LeanCFrontend.Ast.EraseEnums.Memo

/-!
# Erasing enumerated types (issue #374)

`Program.eraseEnums` (`LeanCFrontend.Ast.EraseEnums.Defs`, which has the
definitions and their documentation) replaces every complete enumerated
type of a program by its compatible integer type. This module makes the
compiled code fast on shared types: `Program.eraseEnumsFast`, which the
compiled code runs instead (`@[csimp]`, proved equal), walks the program
as `Program.eraseEnums` does, threading one memo of erased type nodes
(`EraseEnumsMemo.Cache`) through the whole program, so that each node of
the program's shared types is erased once, and erased types share their
nodes as the original types do (a type that mentions no complete
enumerated type is kept, the same value). A type exponentially larger as
a tree than in memory (a chain of typedefs, #258) is then erased in time
linear in its size in memory, and the erased program shares it as the
original does, which the checker and the JSON encoder need.

Each function returns its result with the proof that it is the
erasure (`EraseEnumsMemo.Res`).
-/

namespace LeanCFrontend.Ast.EraseEnumsMemo

open LeanCFrontend.Ast

def fOp (es : Array EnumInfo) (q : Cache es) : (o : AtomicRMWOp) → Res es (AtomicRMWOp.eraseEnums es) o
  | .arith op k ct toC fromC fe =>
    let r1 := fQ es q ct
    ⟨(.arith op k (r1.1.1) toC fromC fe, r1.1.2), by rw [r1.2]; rfl⟩
  | .nand k ct toC fromC =>
    let r1 := fQ es q ct
    ⟨(.nand k (r1.1.1) toC fromC, r1.1.2), by rw [r1.2]; rfl⟩
  | .ptrAdd sz sub addr => ⟨(.ptrAdd sz sub addr, q), rfl⟩
  | .intPtrAdd sz fromC => ⟨(.intPtrAdd sz fromC, q), rfl⟩

mutual
def fE (es : Array EnumInfo) (q : Cache es) : (e : Expr) → Res es (Expr.eraseEnums es) e
  | .mk n T cat loc =>
    let r1 := fN es q n
    let r2 := fQ es r1.1.2 T
    ⟨(.mk r1.1.1 r2.1.1 cat loc, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
def fN (es : Array EnumInfo) (q : Cache es) : (n : ExprNode) → Res es (ExprNode.eraseEnums es) n
  | .var v => ⟨(.var v, q), rfl⟩
  | .intConst v => ⟨(.intConst v, q), rfl⟩
  | .floatConst v => ⟨(.floatConst v, q), rfl⟩
  | .complexConst re im => ⟨(.complexConst re im, q), rfl⟩
  | .stringLit s => ⟨(.stringLit s, q), rfl⟩
  | .sizeofType A v m =>
    let r1 := fQ es q A
    ⟨(.sizeofType (r1.1.1) v m, r1.1.2), by rw [r1.2]; rfl⟩
  | .alignofType A v m =>
    let r1 := fQ es q A
    ⟨(.alignofType (r1.1.1) v m, r1.1.2), by rw [r1.2]; rfl⟩
  | .vlaSizeof A sz =>
    let r1 := fQ es q A
    let r2 := fE es r1.1.2 sz
    ⟨(.vlaSizeof (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .vlaBoundExpr b sz rest =>
    let r1 := fE es q sz
    let r2 := fE es r1.1.2 rest
    ⟨(.vlaBoundExpr b (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .conv k x fc fe rp =>
    let r1 := fE es q x
    ⟨(.conv k (r1.1.1) fc fe rp, r1.1.2), by rw [r1.2]; rfl⟩
  | .unary op k x =>
    let r1 := fE es q x
    ⟨(.unary op k (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .logNot x =>
    let r1 := fE es q x
    ⟨(.logNot (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .arith op k a b fe =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.arith op k (r1.1.1) (r2.1.1) fe, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .cmp op k a b fe =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.cmp op k (r1.1.1) (r2.1.1) fe, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .ptrAdd a b sz sub =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.ptrAdd (r1.1.1) (r2.1.1) sz sub, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .ptrDiff a b sz =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.ptrDiff (r1.1.1) (r2.1.1) sz, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .vmPtrAdd a b sz sub =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    let r3 := fE es r2.1.2 sz
    ⟨(.vmPtrAdd (r1.1.1) (r2.1.1) (r3.1.1) sub, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .vmPtrDiff a b sz =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    let r3 := fE es r2.1.2 sz
    ⟨(.vmPtrDiff (r1.1.1) (r2.1.1) (r3.1.1), r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .logAnd a b =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.logAnd (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .logOr a b =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.logOr (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .cond c a b =>
    let r1 := fE es q c
    let r2 := fE es r1.1.2 a
    let r3 := fE es r2.1.2 b
    ⟨(.cond (r1.1.1) (r2.1.1) (r3.1.1), r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .comma a b =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.comma (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .deref x sub =>
    let r1 := fE es q x
    ⟨(.deref (r1.1.1) sub, r1.1.2), by rw [r1.2]; rfl⟩
  | .addrOf x =>
    let r1 := fE es q x
    ⟨(.addrOf (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .labelAddr f l => ⟨(.labelAddr f l, q), rfl⟩
  | .member x c i =>
    let r1 := fE es q x
    ⟨(.member (r1.1.1) c i, r1.1.2), by rw [r1.2]; rfl⟩
  | .bitField x c i =>
    let r1 := fE es q x
    ⟨(.bitField (r1.1.1) c i, r1.1.2), by rw [r1.2]; rfl⟩
  | .complexPart im x =>
    let r1 := fE es q x
    ⟨(.complexPart im (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .assign a b =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.assign (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .compoundAssign op k a b ct toC fromC fe =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    let r3 := fQ es r2.1.2 ct
    ⟨(.compoundAssign op k (r1.1.1) (r2.1.1) (r3.1.1) toC fromC fe, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .ptrCompoundAssign a b sz sub =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.ptrCompoundAssign (r1.1.1) (r2.1.1) sz sub, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .intPtrAddAssign a b sz fromC =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    ⟨(.intPtrAddAssign (r1.1.1) (r2.1.1) sz fromC, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .incDec pre inc x k ct fe =>
    let r1 := fE es q x
    let r2 := fQ es r1.1.2 ct
    ⟨(.incDec pre inc (r1.1.1) k (r2.1.1) fe, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .ptrIncDec pre inc x sz =>
    let r1 := fE es q x
    ⟨(.ptrIncDec pre inc (r1.1.1) sz, r1.1.2), by rw [r1.2]; rfl⟩
  | .vmPtrCompoundAssign a b sz sub =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 b
    let r3 := fE es r2.1.2 sz
    ⟨(.vmPtrCompoundAssign (r1.1.1) (r2.1.1) (r3.1.1) sub, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .vmPtrIncDec pre inc a sz =>
    let r1 := fE es q a
    let r2 := fE es r1.1.2 sz
    ⟨(.vmPtrIncDec pre inc (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .call f ⟨args⟩ ft g =>
    let r1 := fE es q f
    let r2 := fEL es r1.1.2 args []
    let r3 := fF es r2.1.2 ft
    ⟨(.call (r1.1.1) ⟨r2.1.1⟩ (r3.1.1) g, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .builtin b ⟨args⟩ name fe =>
    let r1 := fEL es q args []
    ⟨(.builtin b ⟨r1.1.1⟩ name fe, r1.1.2), by rw [r1.2]; rfl⟩
  | .vaArg x =>
    let r1 := fE es q x
    ⟨(.vaArg (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .compoundLit n ⟨steps⟩ =>
    let r1 := fIL es q steps []
    ⟨(.compoundLit n ⟨r1.1.1⟩, r1.1.2), by rw [r1.2]; rfl⟩
  | .stmtExpr locals ⟨body⟩ v =>
    let r1 := fSL es q body []
    let r2 := fEO es r1.1.2 v
    ⟨(.stmtExpr locals ⟨r1.1.1⟩ (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .atomicLoad x o buf =>
    let r1 := fE es q x
    ⟨(.atomicLoad (r1.1.1) o buf, r1.1.2), by rw [r1.2]; rfl⟩
  | .atomicStore x v o buf =>
    let r1 := fE es q x
    let r2 := fE es r1.1.2 v
    ⟨(.atomicStore (r1.1.1) (r2.1.1) o buf, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .atomicExchange x v o buf =>
    let r1 := fE es q x
    let r2 := fE es r1.1.2 v
    ⟨(.atomicExchange (r1.1.1) (r2.1.1) o buf, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .atomicRMW op x v old o =>
    let r1 := fOp es q op
    let r2 := fE es r1.1.2 x
    let r3 := fE es r2.1.2 v
    ⟨(.atomicRMW (r1.1.1) (r2.1.1) (r3.1.1) old o, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .atomicCompareExchange x e d weak s f buf wb =>
    let r1 := fE es q x
    let r2 := fE es r1.1.2 e
    let r3 := fE es r2.1.2 d
    ⟨(.atomicCompareExchange (r1.1.1) (r2.1.1) (r3.1.1) weak s f buf wb, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .atomicFence o => ⟨(.atomicFence o, q), rfl⟩
  | .atomicSignalFence o => ⟨(.atomicSignalFence o, q), rfl⟩
def fEO (es : Array EnumInfo) (q : Cache es) : (o : Option Expr) → Res es (Expr.eraseEnumsO es) o
  | none => ⟨(none, q), rfl⟩
  | some e =>
    let r1 := fE es q e
    ⟨(some r1.1.1, r1.1.2), by rw [r1.2]; rfl⟩
def fEL (es : Array EnumInfo) (q : Cache es) :
    (l acc : List Expr) → Out es (acc.reverse ++ Expr.eraseEnumsList es l)
  | [], acc => ⟨(acc.reverse, q), by simp [Expr.eraseEnumsList]⟩
  | e :: rest, acc =>
    let r1 := fE es q e
    let r2 := fEL es r1.1.2 rest (r1.1.1 :: acc)
    ⟨r2.1, by rw [r2.2, r1.2]; simp [Expr.eraseEnumsList]⟩
def fI (es : Array EnumInfo) (q : Cache es) : (s : InitStep) → Res es (InitStep.eraseEnums es) s
  | .store path v =>
    let r1 := fE es q v
    ⟨(.store path (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .zero path => ⟨(.zero path, q), rfl⟩
  | .string path units count => ⟨(.string path units count, q), rfl⟩
def fIL (es : Array EnumInfo) (q : Cache es) :
    (l acc : List InitStep) → Out es (acc.reverse ++ InitStep.eraseEnumsList es l)
  | [], acc => ⟨(acc.reverse, q), by simp [InitStep.eraseEnumsList]⟩
  | s :: rest, acc =>
    let r1 := fI es q s
    let r2 := fIL es r1.1.2 rest (r1.1.1 :: acc)
    ⟨r2.1, by rw [r2.2, r1.2]; simp [InitStep.eraseEnumsList]⟩
def fS (es : Array EnumInfo) (q : Cache es) : (s : Stmt) → Res es (Stmt.eraseEnums es) s
  | .expr e =>
    let r1 := fE es q e
    ⟨(.expr (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .init n ⟨steps⟩ =>
    let r1 := fIL es q steps []
    ⟨(.init n ⟨r1.1.1⟩, r1.1.2), by rw [r1.2]; rfl⟩
  | .block locals ⟨body⟩ =>
    let r1 := fSL es q body []
    ⟨(.block locals ⟨r1.1.1⟩, r1.1.2), by rw [r1.2]; rfl⟩
  | .ite c a b =>
    let r1 := fE es q c
    let r2 := fS es r1.1.2 a
    let r3 := fS es r2.1.2 b
    ⟨(.ite (r1.1.1) (r2.1.1) (r3.1.1), r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .while c s =>
    let r1 := fE es q c
    let r2 := fS es r1.1.2 s
    ⟨(.while (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .doWhile s c =>
    let r1 := fS es q s
    let r2 := fE es r1.1.2 c
    ⟨(.doWhile (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .for c step s init =>
    let r1 := fEO es q c
    let r2 := fEO es r1.1.2 step
    let r3 := fS es r2.1.2 s
    ⟨(.for (r1.1.1) (r2.1.1) (r3.1.1) init, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩
  | .switch e s =>
    let r1 := fE es q e
    let r2 := fS es r1.1.2 s
    ⟨(.switch (r1.1.1) (r2.1.1), r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .case lo hi s =>
    let r1 := fS es q s
    ⟨(.case lo hi (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .default s =>
    let r1 := fS es q s
    ⟨(.default (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .label n s =>
    let r1 := fS es q s
    ⟨(.label n (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .goto n => ⟨(.goto n, q), rfl⟩
  | .computedGoto e =>
    let r1 := fE es q e
    ⟨(.computedGoto (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .break => ⟨(.break, q), rfl⟩
  | .continue => ⟨(.continue, q), rfl⟩
  | .ret e =>
    let r1 := fEO es q e
    ⟨(.ret (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .null => ⟨(.null, q), rfl⟩
  | .vlaBound b e =>
    let r1 := fE es q e
    ⟨(.vlaBound b (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .vlaAlloc x e al =>
    let r1 := fE es q e
    ⟨(.vlaAlloc x (r1.1.1) al, r1.1.2), by rw [r1.2]; rfl⟩
  | .vlaFree names => ⟨(.vlaFree names, q), rfl⟩
  | .vlaExit names j =>
    let r1 := fS es q j
    ⟨(.vlaExit names (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .vmDecl x => ⟨(.vmDecl x, q), rfl⟩
  | .vmStatic x T =>
    let r1 := fQ es q T
    ⟨(.vmStatic x (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .asm info ⟨outs⟩ ⟨ins⟩ =>
    let r1 := fEL es q outs []
    let r2 := fEL es r1.1.2 ins []
    ⟨(.asm info ⟨r1.1.1⟩ ⟨r2.1.1⟩, r2.1.2), by rw [r1.2, r2.2]; rfl⟩
  | .pragma d => ⟨(.pragma d, q), rfl⟩
def fSL (es : Array EnumInfo) (q : Cache es) :
    (l acc : List Stmt) → Out es (acc.reverse ++ Stmt.eraseEnumsList es l)
  | [], acc => ⟨(acc.reverse, q), by simp [Stmt.eraseEnumsList]⟩
  | s :: rest, acc =>
    let r1 := fS es q s
    let r2 := fSL es r1.1.2 rest (r1.1.1 :: acc)
    ⟨r2.1, by rw [r2.2, r1.2]; simp [Stmt.eraseEnumsList]⟩
end

mutual
def fSI (es : Array EnumInfo) (q : Cache es) : (x : StaticInit) → Res es (StaticInit.eraseEnums es) x
  | .scalar e =>
    let r1 := fE es q e
    ⟨(.scalar (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .array ⟨xs⟩ =>
    let r1 := fSIL es q xs []
    ⟨(.array ⟨r1.1.1⟩, r1.1.2), by rw [r1.2]; rfl⟩
  | .string units => ⟨(.string units, q), rfl⟩
  | .struct ⟨xs⟩ =>
    let r1 := fSIL es q xs []
    ⟨(.struct ⟨r1.1.1⟩, r1.1.2), by rw [r1.2]; rfl⟩
  | .union i x =>
    let r1 := fSI es q x
    ⟨(.union i (r1.1.1), r1.1.2), by rw [r1.2]; rfl⟩
  | .zero => ⟨(.zero, q), rfl⟩
def fSIL (es : Array EnumInfo) (q : Cache es) :
    (l acc : List StaticInit) → Out es (acc.reverse ++ StaticInit.eraseEnumsList es l)
  | [], acc => ⟨(acc.reverse, q), by simp [StaticInit.eraseEnumsList]⟩
  | x :: xs, acc =>
    let r1 := fSI es q x
    let r2 := fSIL es r1.1.2 xs (r1.1.1 :: acc)
    ⟨r2.1, by rw [r2.2, r1.2]; simp [StaticInit.eraseEnumsList]⟩
end

section
variable {α : Type} {es : Array EnumInfo} {g : α → α}

/-- `List.map g` after `acc` reversed, by `f`, threading the memo (tail
recursively, so that a long list does not use the native stack). -/
def mapL (f : Cache es → (x : α) → Res es g x) (q : Cache es) :
    (l acc : List α) → Out es (acc.reverse ++ l.map g)
  | [], acc => ⟨(acc.reverse, q), by simp⟩
  | x :: xs, acc =>
    let r1 := f q x
    let r2 := mapL f r1.1.2 xs (r1.1.1 :: acc)
    ⟨r2.1, by rw [r2.2, r1.2]; simp⟩

/-- `Array.map g`, by `f`, threading the memo. -/
def mapA (f : Cache es → (x : α) → Res es g x) (q : Cache es) (xs : Array α) : Res es (Array.map g) xs :=
  let r := mapL f q xs.toList []
  ⟨(r.1.1.toArray, r.1.2), by rw [r.2]; cases xs; simp⟩

/-- `Option.map g`, by `f`, threading the memo. -/
def mapO (f : Cache es → (x : α) → Res es g x) (q : Cache es) : (o : Option α) → Res es (Option.map g) o
  | none => ⟨(none, q), rfl⟩
  | some x =>
    let r := f q x
    ⟨(some r.1.1, r.1.2), by rw [r.2]; rfl⟩
end

def fMember (es : Array EnumInfo) (q : Cache es) (m : Member) : Res es (Member.eraseEnums es) m :=
  let r := fQ es q m.type
  ⟨({ m with type := r.1.1 }, r.1.2), by rw [r.2]; rfl⟩

def fComposite (es : Array EnumInfo) (q : Cache es) (c : Composite) : Res es (Composite.eraseEnums es) c :=
  let r := mapA (fMember es) q c.members
  ⟨({ c with members := r.1.1 }, r.1.2), by rw [r.2]; rfl⟩

def fLocal (es : Array EnumInfo) (q : Cache es) (v : LocalVar) : Res es (LocalVar.eraseEnums es) v :=
  let r := fQ es q v.type
  ⟨({ v with type := r.1.1 }, r.1.2), by rw [r.2]; rfl⟩

def fGlobalInit (es : Array EnumInfo) (q : Cache es) (gi : GlobalInit) :
    Res es (GlobalInit.eraseEnums es) gi :=
  let r := fSI es q gi.typed
  ⟨({ gi with typed := r.1.1 }, r.1.2), by rw [r.2]; rfl⟩

def fGlobal (es : Array EnumInfo) (q : Cache es) (g : GlobalVar) : Res es (GlobalVar.eraseEnums es) g :=
  let r1 := fQ es q g.type
  let r2 := mapO (fGlobalInit es) r1.1.2 g.init
  ⟨({ g with type := r1.1.1, init := r2.1.1 }, r2.1.2), by rw [r1.2, r2.2]; rfl⟩

def fParam (es : Array EnumInfo) (q : Cache es) (pa : Param) : Res es (Param.eraseEnums es) pa :=
  let r1 := fLocal es q pa.var
  let r2 := fQ es r1.1.2 pa.incoming
  ⟨({ pa with var := r1.1.1, incoming := r2.1.1 }, r2.1.2), by rw [r1.2, r2.2]; rfl⟩

def fBody (es : Array EnumInfo) (q : Cache es) (b : FunctionBody) : Res es (FunctionBody.eraseEnums es) b :=
  let r1 := mapA (fParam es) q b.params
  let r2 := mapA (fLocal es) r1.1.2 b.locals
  let r3 := fS es r2.1.2 b.body
  ⟨({ b with params := r1.1.1, locals := r2.1.1, body := r3.1.1 }, r3.1.2), by rw [r1.2, r2.2, r3.2]; rfl⟩

def fFunction (es : Array EnumInfo) (q : Cache es) (f : FunctionDecl) : Res es (FunctionDecl.eraseEnums es) f :=
  let r1 := fF es q f.type
  let r2 := mapO (fBody es) r1.1.2 f.body
  ⟨({ f with type := r1.1.1, body := r2.1.1 }, r2.1.2), by rw [r1.2, r2.2]; rfl⟩

def fTypedef (es : Array EnumInfo) (q : Cache es) :
    (x : String × QualType) → Res es (fun (n, q) => (n, q.eraseEnums es)) x
  | (n, t) =>
    let r := fQ es q t
    ⟨((n, r.1.1), r.1.2), by rw [r.2]⟩

end EraseEnumsMemo

open EraseEnumsMemo

/-- `Program.eraseEnums`, with one memo of erased type nodes for the whole
program. -/
def Program.eraseEnumsFast (p : Program) : Program :=
  (go p).1
where
  go (p : Program) : { r : Program // r = p.eraseEnums } :=
    let es := p.enums
    let r1 := mapA (fComposite es) (Cache.empty es) p.composites
    let r2 := mapA (fGlobal es) r1.1.2 p.globals
    let r3 := mapA (fFunction es) r2.1.2 p.functions
    let r4 := mapA (fTypedef es) r3.1.2 p.typedefs
    let r5 := mapA (fGlobal es) r4.1.2 p.sharedGlobals
    let r6 := mapA (fFunction es) r5.1.2 p.sharedFunctions
    ⟨{ p with composites := r1.1.1, globals := r2.1.1, functions := r3.1.1, typedefs := r4.1.1,
              sharedGlobals := r5.1.1, sharedFunctions := r6.1.1 },
      by rw [r1.2, r2.2, r3.2, r4.2, r5.2, r6.2]; rfl⟩

@[csimp] theorem Program.eraseEnums_eq_fast : @Program.eraseEnums = @Program.eraseEnumsFast := by
  funext p; exact (Program.eraseEnumsFast.go p).2.symm

end LeanCFrontend.Ast
