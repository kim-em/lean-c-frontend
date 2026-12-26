/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.TypedSource.Basic
import LeanCFrontend.Ast.TypeMemo

/-!
# Comparing typed expressions, and reusing a walk of shared operands

`sameExprC` and the comparisons beside it decide whether two typed
expressions are the same, first by address (`withPtrEq`): the static
initialisers' memo (`Elab/StaticInit.lean`, `IntPtrMemo`) compares with
them, and so do the maps over typed trees that reuse what they made of the
operands of an atomic compound assignment (`Reuse`).

An atomic compound assignment (`ExprNode.atomicCompound`) holds its
operands as written, and its lowering holds them again, the same values
in memory (`Elab.Body.assignment`). A map that walked both would take
time doubling at each nested assignment (`a += (a += (... 1))`, #658), and
build a tree as large. The maps (`Elab.Symbols.Typed`, `IdMap`,
`unfoldE`) map the operands first, then the lowering, in which an operand
they reach gives the image they made of it (`Reuse.find?`), compared by
address first and then exactly (`sameExprC` with `wr`), so that the
result is the map's, shared as the tree was.
-/

namespace LeanCFrontend.TypedSource

open LeanCFrontend.Ast (QualType)

/-- A comparison of `a` and `b` that is `true` when they are equal: what
`withPtrEq` needs to skip it for two values at the same address. -/
abbrev SameR {α : Type} (a b : α) := {r : Bool // a = b → r = true}

instance {α : Type} (a b : α) : Inhabited (SameR a b) := ⟨⟨true, fun _ => rfl⟩⟩

/-- Equality of types: by address first, then `TypeMemo.typeEqDag`, which
takes time linear in the nodes of the two types in memory (as
`Elab.sameQualType`, which is above this module). -/
def sameQT (a b : QualType) : Bool :=
  withPtrEq a b (fun _ => Ast.TypeMemo.typeEqDag a b) (fun h => h ▸ Ast.TypeMemo.typeEqDag_refl _)

theorem sameQT_refl (t : QualType) : sameQT t t = true := by
  simp only [sameQT, withPtrEq]; exact Ast.TypeMemo.typeEqDag_refl t

/-- Whether two function types are the same, their components by
`sameQT` (by address first, then `TypeMemo.typeEqDag`): `FunType`'s
`==` walks the types as trees, exponentially larger than in memory for a
chain of `__typeof__` function pointers (#611). -/
def sameFunType : Ast.FunType → Ast.FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    v == v' && p == p' && sameQT r r' && ps.length == ps'.length &&
      (ps.zip ps').all fun (x, y) => sameQT x y

theorem sameFunType_refl (t : Ast.FunType) : sameFunType t t = true := by
  cases t with
  | mk r ps v p =>
    have h : ∀ l : List QualType, (l.zip l).all (fun (x, y) => sameQT x y) = true := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [sameQT_refl, ih]
    simp [sameFunType, sameQT_refl, h]

/-- Whether two declarations of automatic objects are the same: every
field, the type by `sameQT` (#653: the temporaries and literals of
statement expressions, compound literals and atomic operations). -/
def sameLocalDecl : (a b : TypedSource.LocalDecl) → SameR a b
  | .mk (.mk n so t al ea l ar nr) i b v, .mk (.mk n' so' t' al' ea' l' ar' nr') i' b' v' =>
    if h : n = n' ∧ so = so' ∧ sameQT t t' = true ∧ al = al' ∧ ea = ea' ∧ l = l' ∧ ar = ar' ∧
        nr = nr' ∧ i = i' ∧ b = b' ∧ v = v' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by
      cases e; exact absurd ⟨rfl, rfl, sameQT_refl t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h⟩

/-- `sameLocalDecl` of two optional declarations. -/
def sameOptDecl : (a b : Option TypedSource.LocalDecl) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameLocalDecl x y).1, fun e => by cases e; exact (sameLocalDecl x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- Whether two `libatomic` functions are the same (`TypedSource.LibFn`),
their types by `sameFunType`. -/
def sameLibFn : (a b : TypedSource.LibFn) → SameR a b
  | .mk f d c g, .mk f' d' c' g' =>
    if h : f = f' ∧ sameFunType d d' = true ∧ sameFunType c c' = true ∧ g = g' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl d, sameFunType_refl c, rfl⟩ h⟩

/-- `sameLibFn` of the optional function, size and literal of a
`__sync` compare-and-swap through `libatomic` (`AtomicLowering.syncCas`). -/
def sameSyncLib : (a b : Option (TypedSource.LibFn × Nat × TypedSource.LocalDecl)) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some (f, z, d), some (f', z', d') =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameLocalDecl d d').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameLocalDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- Whether two atomic read-modify-write operations are the same, their
types by `sameQT`. -/
def sameRMWOp : (a b : Ast.AtomicRMWOp) → SameR a b
  | .arith o k t tc fc f, .arith o' k' t' tc' fc' f' =>
    if h : o = o' ∧ k = k' ∧ sameQT t t' = true ∧ tc = tc' ∧ fc = fc' ∧ f = f' then
      ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, sameQT_refl t, rfl, rfl, rfl⟩ h⟩
  | .nand k t tc fc, .nand k' t' tc' fc' =>
    if h : k = k' ∧ sameQT t t' = true ∧ tc = tc' ∧ fc = fc' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQT_refl t, rfl, rfl⟩ h⟩
  | .ptrAdd z b a, .ptrAdd z' b' a' =>
    if h : z = z' ∧ b = b' ∧ a = a' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .intPtrAdd z fc, .intPtrAdd z' fc' =>
    if h : z = z' ∧ fc = fc' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg Ast.AtomicRMWOp.ctorIdx e) h⟩

/-- Whether two lists of designators of `__builtin_offsetof` are the same. -/
def sameOffsetofDesigs : (a b : List TypedSource.OffsetofDesignator) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .member n p s, .member n' p' s' =>
        if h : n = n' ∧ p = p' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | .index v s, .index v' s' =>
        if h : v = v' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
      | .member .., .index .. => ⟨false, fun e => by cases e⟩
      | .index .., .member .. => ⟨false, fun e => by cases e⟩
    ⟨hd.1 && (sameOffsetofDesigs xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameOffsetofDesigs xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- Whether two lists of the types of a generic selection's associations
are the same (`none` for `default`), by `sameQT`. -/
def sameAssocTypes : (a b : List (Option QualType)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | some t, some t' =>
        if h : sameQT t t' = true then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd (sameQT_refl t) h⟩
      | none, none => ⟨true, fun _ => rfl⟩
      | some _, none => ⟨false, fun e => by cases e⟩
      | none, some _ => ⟨false, fun e => by cases e⟩
    ⟨hd.1 && (sameAssocTypes xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameAssocTypes xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

mutual
/-- Whether the expression `a` is `b`: `true` when they are the same value
in memory, and otherwise their fields, the types compared with the
shortcut where they are the same value in memory (`sameQT`), and then
their operands. `true` when `a = b` (`SameR`).

With `wr`, exact (a folded scalar's value in an initialiser as written
by its `Repr`, `sameInitC`): what reuses a walk of the operands of an
atomic compound assignment for the same operands in its lowering needs
(`Reuse`), and the typed JSON's naming of them there
(`TypedSource.JsonCodec.wExpr`, #660). Without it, every
constructor is compared exactly (since #653) but an atomic compound
assignment, by its operator and lowering only, which hold its operands as
written, and a folded scalar in an initialiser as written, not compared
(`Init.scalar`, `sameInitC`): exact for the expressions `IntPtrMemo` keeps
(`intPtrMemoS`, `Elab/StaticInit.lean`), which have no such scalar and
whose evaluators read only the lowering (`Expr.node`), in time linear in
nested assignments (comparing their operands too would compare each twice,
at each level, #653's review). -/
partial def sameExprC (wr : Bool) (a b : Expr) : SameR a b :=
  ⟨withPtrEq a b (fun _ => (sameFieldsC wr a b).1) (sameFieldsC wr a b).2, fun e => by
    simp only [withPtrEq]; exact (sameFieldsC wr a b).2 e⟩

/-- `sameExprC` of two expressions at different addresses. -/
partial def sameFieldsC (wr : Bool) : (a b : Expr) → SameR a b
  | .mk n t c l s, .mk n' t' c' l' s' =>
    if h : s = s' ∧ l = l' ∧ c = c' ∧ sameQT t t' = true then
      ⟨(sameNodeC wr n n').1, fun e => by cases e; exact (sameNodeC wr n n).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, sameQT_refl t⟩ h⟩

/-- `sameExprC` of two lists of expressions. -/
partial def sameListC (wr : Bool) : (a b : List Expr) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    ⟨(sameExprC wr x y).1 && (sameListC wr xs ys).1, fun e => by
      cases e; simp [(sameExprC wr x x).2 rfl, (sameListC wr xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two lists of named expressions (the bounds of a
variably modified type). -/
partial def sameBoundsC (wr : Bool) : (a b : List (String × Expr)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | (n, x) :: xs, (n', y) :: ys =>
    if h : n = n' then
      ⟨(sameExprC wr x y).1 && (sameBoundsC wr xs ys).1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameBoundsC wr xs xs).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two optional expressions. -/
partial def sameOptC (wr : Bool) : (a b : Option Expr) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameExprC wr x y).1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two memory order operands (`TypedSource.AtomicOrder`). -/
partial def sameOrderC (wr : Bool) : (a b : TypedSource.AtomicOrder) → SameR a b
  | .const o, .const o' => if h : o = o' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .runtime x, .runtime x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .const _, .runtime _ => ⟨false, fun e => by cases e⟩
  | .runtime _, .const _ => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of the operands of an atomic builtin evaluated before it
(`AtomicLowering.unseq`), each with its temporary. -/
partial def sameOpsC (wr : Bool) : (a b : List (Expr × Option TypedSource.LocalDecl)) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | (x, d) :: xs, (y, d') :: ys =>
    ⟨(sameExprC wr x y).1 && (sameOptDecl d d').1 && (sameOpsC wr xs ys).1, fun e => by
      cases e; simp [(sameExprC wr x x).2 rfl, (sameOptDecl d d).2 rfl, (sameOpsC wr xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two atomic operations as typing resolved them
(`TypedSource.AtomicLowering`): every constructor compared exactly, its
operands by `sameExprC` (#653). -/
partial def sameAtomicC (wr : Bool) : (a b : TypedSource.AtomicLowering) → SameR a b
  | .native x, .native x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .libCall f as, .libCall f' as' =>
    ⟨(sameLibFn f f').1 && (sameListC wr as.toList as'.toList).1, fun e => by
      cases e; simp [(sameLibFn f f).2 rfl, (sameListC wr as.toList as.toList).2 rfl]⟩
  | .load f p z o t, .load f' p' z' o' t' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC wr p p').1 && (sameOrderC wr o o').1 && (sameLocalDecl t t').1,
        fun e => by
          cases e; simp [(sameLibFn f f).2 rfl, (sameExprC wr p p).2 rfl, (sameOrderC wr o o).2 rfl,
            (sameLocalDecl t t).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .store f p v z o d b, .store f' p' v' z' o' d' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameLibFn f f').1 && (sameExprC wr p p').1 && (sameExprC wr v v').1 && (sameOrderC wr o o').1 &&
          (sameLocalDecl d d').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC wr p p).2 rfl, (sameExprC wr v v).2 rfl,
          (sameOrderC wr o o).2 rfl, (sameLocalDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .exchange f p v z o d t, .exchange f' p' v' z' o' d' t' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC wr p p').1 && (sameExprC wr v v').1 && (sameOrderC wr o o').1 &&
          (sameLocalDecl d d').1 && (sameLocalDecl t t').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC wr p p).2 rfl, (sameExprC wr v v).2 rfl,
          (sameOrderC wr o o).2 rfl, (sameLocalDecl d d).2 rfl, (sameLocalDecl t t).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .compareExchange f p x d z o o2 v, .compareExchange f' p' x' d' z' o' o2' v' =>
    if h : z = z' then
      ⟨(sameLibFn f f').1 && (sameExprC wr p p').1 && (sameExprC wr x x').1 && (sameExprC wr d d').1 &&
          (sameOrderC wr o o').1 && (sameOrderC wr o2 o2').1 && (sameLocalDecl v v').1, fun e => by
        cases e; simp [(sameLibFn f f).2 rfl, (sameExprC wr p p).2 rfl, (sameExprC wr x x).2 rfl,
          (sameExprC wr d d).2 rfl, (sameOrderC wr o o).2 rfl, (sameOrderC wr o2 o2).2 rfl,
          (sameLocalDecl v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .rmwLoop l c op x v fo o z be ot pt vt od nw, .rmwLoop l' c' op' x' v' fo' o' z' be' ot' pt' vt' od' nw' =>
    if h : fo = fo' ∧ z = z' ∧ be = be' then
      ⟨(sameLibFn l l').1 && (sameLibFn c c').1 && (sameRMWOp op op').1 && (sameExprC wr x x').1 &&
          (sameExprC wr v v').1 && (sameOrderC wr o o').1 && (sameOptDecl ot ot').1 && (sameOptDecl pt pt').1 &&
          (sameOptDecl vt vt').1 && (sameLocalDecl od od').1 && (sameLocalDecl nw nw').1, fun e => by
        cases e; simp [(sameLibFn l l).2 rfl, (sameLibFn c c).2 rfl, (sameRMWOp op op).2 rfl,
          (sameExprC wr x x).2 rfl, (sameExprC wr v v).2 rfl, (sameOrderC wr o o).2 rfl, (sameOptDecl ot ot).2 rfl,
          (sameOptDecl pt pt).2 rfl, (sameOptDecl vt vt).2 rfl, (sameLocalDecl od od).2 rfl,
          (sameLocalDecl nw nw).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .syncCas x o n w d lib, .syncCas x' o' n' w' d' lib' =>
    if h : w = w' then
      ⟨(sameExprC wr x x').1 && (sameExprC wr o o').1 && (sameExprC wr n n').1 && (sameLocalDecl d d').1 &&
          (sameSyncLib lib lib').1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr o o).2 rfl, (sameExprC wr n n).2 rfl,
          (sameLocalDecl d d).2 rfl, (sameSyncLib lib lib).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .syncValLoop l c p d z dt v q, .syncValLoop l' c' p' d' z' dt' v' q' =>
    if h : z = z' then
      ⟨(sameLibFn l l').1 && (sameLibFn c c').1 && (sameExprC wr p p').1 && (sameExprC wr d d').1 &&
          (sameOptDecl dt dt').1 && (sameLocalDecl v v').1 && (sameExprC wr q q').1, fun e => by
        cases e; simp [(sameLibFn l l).2 rfl, (sameLibFn c c).2 rfl, (sameExprC wr p p).2 rfl,
          (sameExprC wr d d).2 rfl, (sameOptDecl dt dt).2 rfl, (sameLocalDecl v v).2 rfl,
          (sameExprC wr q q).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .unseq ops i, .unseq ops' i' =>
    ⟨(sameOpsC wr ops.toList ops'.toList).1 && (sameAtomicC wr i i').1, fun e => by
      cases e; simp [(sameOpsC wr ops.toList ops.toList).2 rfl, (sameAtomicC wr i i).2 rfl]⟩
  | .withPre p i, .withPre p' i' =>
    ⟨(sameExprC wr p p').1 && (sameAtomicC wr i i').1, fun e => by
      cases e; simp [(sameExprC wr p p).2 rfl, (sameAtomicC wr i i).2 rfl]⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.AtomicLowering.ctorIdx e) h⟩

/-- `sameExprC` of what two builtin calls lower to
(`TypedSource.BuiltinLowering`): every constructor compared exactly. -/
partial def sameLoweringC (wr : Bool) : (a b : TypedSource.BuiltinLowering) → SameR a b
  | .arg c, .arg c' => if h : c = c' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .sequencedArg c t, .sequencedArg c' t' =>
    if h : c = c' then ⟨(sameOptDecl t t').1, fun e => by cases e; exact (sameOptDecl t t).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .intConst v, .intConst v' =>
    if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .floatConst v, .floatConst v' =>
    if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .libCall f d c, .libCall f' d' c' =>
    if h : f = f' ∧ sameFunType d d' = true ∧ sameFunType c c' = true then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl d, sameFunType_refl c⟩ h⟩
  | .atomic x, .atomic x' => ⟨(sameAtomicC wr x x').1, fun e => by cases e; exact (sameAtomicC wr x x).2 rfl⟩
  -- (Of different constructors: `false`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.BuiltinLowering.ctorIdx e) h⟩

/-- `sameExprC` of two lists of initialisation steps. -/
partial def sameStepsC (wr : Bool) : (a b : List InitStep) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .store p v, .store p' v' =>
        if h : p = p' then ⟨(sameExprC wr v v').1, fun e => by cases e; exact (sameExprC wr v v).2 rfl⟩
        else ⟨false, fun e => by cases e; exact absurd rfl h⟩
      | .zero p, .zero p' => if h : p = p' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
      | .string p u c, .string p' u' c' =>
        if h : p = p' ∧ u = u' ∧ c = c' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | n, n' =>
        if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => absurd (congrArg InitStep.ctorIdx e) h⟩
    ⟨hd.1 && (sameStepsC wr xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameStepsC wr xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two initialisers as written (`TypedSource.Init`): exact
but for a folded scalar (`Init.scalar`, of an object with static storage,
whose AST value is not compared; `IntPtrMemo` keeps no expression with one
in it, `intPtrMemoInit`). -/
partial def sameInitC (wr : Bool) : (a b : TypedSource.Init) → SameR a b
  | .none, .none => ⟨true, fun _ => rfl⟩
  | .empty k l s, .empty k' l' s' =>
    if h : k = k' ∧ l = l' ∧ s = s' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .expr x k, .expr x' k' =>
    if h : k = k' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .rangeValue d x k, .rangeValue d' x' k' =>
    if h : k = k' then
      ⟨(sameLocalDecl d d').1 && (sameExprC wr x x').1, fun e => by
        cases e; simp [(sameLocalDecl d d).2 rfl, (sameExprC wr x x).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .string x u k, .string x' u' k' =>
    if h : u = u' ∧ k = k' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .list is l s, .list is' l' s' =>
    if h : l = l' ∧ s = s' then
      ⟨(sameItemsC wr is.toList is'.toList).1, fun e => by cases e; exact (sameItemsC wr is.toList is.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .compound t l s i, .compound t' l' s' i' =>
    if h : sameQT t t' = true ∧ l = l' ∧ s = s' then
      ⟨(sameInitC wr i i').1, fun e => by cases e; exact (sameInitC wr i i).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQT_refl t, rfl, rfl⟩ h⟩
  | .steps ss, .steps ss' =>
    ⟨(sameStepsC wr ss.toList ss'.toList).1, fun e => by cases e; exact (sameStepsC wr ss.toList ss.toList).2 rfl⟩
  -- (With `wr`, exactly: by their expressions, keys and pointer
  -- constants, and the values typing folded the expressions to by their
  -- `Repr` (`Ast.Expr` has no decidable equality), which the typed JSON's
  -- naming of the operands of an atomic compound assignment needs to be
  -- exact on any tree, #660's review: typing makes no such scalar in an
  -- expression, only in the initialiser of an object with static storage.)
  | .scalar x v p k, .scalar x' v' p' k' =>
    if wr then
      if h : k = k' ∧ p = p' then
        ⟨(sameExprC wr x x').1 && reprStr v == reprStr v', fun e => by
          cases e; simp [(sameExprC wr x x).2 rfl]⟩
      else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
    else ⟨true, fun _ => rfl⟩
  -- (Of different constructors `false`; without `wr`, of two scalars
  -- `true`, not compared.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.Init.ctorIdx e) h⟩

/-- `sameExprC` of two lists of items of braced lists (`InitItem`). -/
partial def sameItemsC (wr : Bool) : (a b : List TypedSource.InitItem) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | .mk ds p i u s dl :: xs, .mk ds' p' i' u' s' dl' :: ys =>
    if h : p = p' ∧ u = u' ∧ s = s' ∧ dl = dl' then
      ⟨(sameDesigsC wr ds.toList ds'.toList).1 && (sameInitC wr i i').1 && (sameItemsC wr xs ys).1, fun e => by
        cases e; simp [(sameDesigsC wr ds.toList ds.toList).2 rfl, (sameInitC wr i i).2 rfl, (sameItemsC wr xs xs).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl⟩ h⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two lists of designators as written. -/
partial def sameDesigsC (wr : Bool) : (a b : List TypedSource.Designator) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    let hd : SameR x y := match x, y with
      | .member n l s, .member n' l' s' =>
        if h : n = n' ∧ l = l' ∧ s = s' then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | .index x v s, .index x' v' s' =>
        if h : v = v' ∧ s = s' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
      | .range a b v w s, .range a' b' v' w' s' =>
        if h : v = v' ∧ w = w' ∧ s = s' then
          ⟨(sameExprC wr a a').1 && (sameExprC wr b b').1, fun e => by
            cases e; simp [(sameExprC wr a a).2 rfl, (sameExprC wr b b).2 rfl]⟩
        else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
      | n, n' =>
        if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
        else ⟨false, fun e => absurd (congrArg TypedSource.Designator.ctorIdx e) h⟩
    ⟨hd.1 && (sameDesigsC wr xs ys).1, fun e => by cases e; simp [hd.2 rfl, (sameDesigsC wr xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two statements (of a statement expression, #653): every
constructor compared exactly, their expressions by `sameExprC` and
initialisers by `sameInitC`. -/
partial def sameStmtC (wr : Bool) : (a b : TypedSource.Stmt) → SameR a b
  | .expr x, .expr x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .init n ss, .init n' ss' =>
    if h : n = n' then
      ⟨(sameStepsC wr ss.toList ss'.toList).1, fun e => by cases e; exact (sameStepsC wr ss.toList ss.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .initObject n t i, .initObject n' t' i' =>
    if h : n = n' ∧ sameQT t t' = true then ⟨(sameInitC wr i i').1, fun e => by cases e; exact (sameInitC wr i i).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQT_refl t⟩ h⟩
  | .block k b, .block k' b' =>
    if h : k = k' then ⟨(sameStmtsC wr b.toList b'.toList).1, fun e => by cases e; exact (sameStmtsC wr b.toList b.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .seq b, .seq b' => ⟨(sameStmtsC wr b.toList b'.toList).1, fun e => by cases e; exact (sameStmtsC wr b.toList b.toList).2 rfl⟩
  | .declare d, .declare d' => ⟨(sameLocalDecl d d').1, fun e => by cases e; exact (sameLocalDecl d d).2 rfl⟩
  | .ite c t o, .ite c' t' o' =>
    ⟨(sameExprC wr c c').1 && (sameStmtC wr t t').1 && (sameOptStmtC wr o o').1, fun e => by
      cases e; simp [(sameExprC wr c c).2 rfl, (sameStmtC wr t t).2 rfl, (sameOptStmtC wr o o).2 rfl]⟩
  | .while c b, .while c' b' =>
    ⟨(sameExprC wr c c').1 && (sameStmtC wr b b').1, fun e => by cases e; simp [(sameExprC wr c c).2 rfl, (sameStmtC wr b b).2 rfl]⟩
  | .doWhile b c, .doWhile b' c' =>
    ⟨(sameExprC wr c c').1 && (sameStmtC wr b b').1, fun e => by cases e; simp [(sameExprC wr c c).2 rfl, (sameStmtC wr b b).2 rfl]⟩
  | .for c st b i, .for c' st' b' i' =>
    if h : i = i' then
      ⟨(sameOptC wr c c').1 && (sameOptC wr st st').1 && (sameStmtC wr b b').1, fun e => by
        cases e; simp [(sameOptC wr c c).2 rfl, (sameOptC wr st st).2 rfl, (sameStmtC wr b b).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .switch x b, .switch x' b' =>
    ⟨(sameExprC wr x x').1 && (sameStmtC wr b b').1, fun e => by cases e; simp [(sameExprC wr x x).2 rfl, (sameStmtC wr b b).2 rfl]⟩
  | .case lo hi b, .case lo' hi' b' =>
    if h : lo = lo' ∧ hi = hi' then ⟨(sameStmtC wr b b').1, fun e => by cases e; exact (sameStmtC wr b b).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .default b, .default b' => ⟨(sameStmtC wr b b').1, fun e => by cases e; exact (sameStmtC wr b b).2 rfl⟩
  | .label n b, .label n' b' =>
    if h : n = n' then ⟨(sameStmtC wr b b').1, fun e => by cases e; exact (sameStmtC wr b b).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .goto n, .goto n' => if h : n = n' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .computedGoto x, .computedGoto x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .ret x, .ret x' => ⟨(sameOptC wr x x').1, fun e => by cases e; exact (sameOptC wr x x).2 rfl⟩
  | .vlaBound n z d, .vlaBound n' z' d' =>
    if h : n = n' then
      ⟨(sameExprC wr z z').1 && (sameOptDecl d d').1, fun e => by
        cases e; simp [(sameExprC wr z z).2 rfl, (sameOptDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .typeofOperand x v, .typeofOperand x' v' =>
    ⟨(sameExprC wr x x').1 && (sameExprC wr v v').1, fun e => by cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr v v).2 rfl]⟩
  | .vlaAlloc n z a, .vlaAlloc n' z' a' =>
    if h : n = n' ∧ a = a' then ⟨(sameExprC wr z z').1, fun e => by cases e; exact (sameExprC wr z z).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .vlaObject n t z a l, .vlaObject n' t' z' a' l' =>
    if h : n = n' ∧ sameQT t t' = true ∧ z = z' ∧ a = a' ∧ l = l' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQT_refl t, rfl, rfl, rfl⟩ h⟩
  | .vmStatic n t, .vmStatic n' t' | .typedef n t, .typedef n' t' =>
    if h : n = n' ∧ sameQT t t' = true then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameQT_refl t⟩ h⟩
  | .asm i os is, .asm i' os' is' =>
    if h : i = i' then
      ⟨(sameListC wr os.toList os'.toList).1 && (sameListC wr is.toList is'.toList).1, fun e => by
        cases e; simp [(sameListC wr os.toList os.toList).2 rfl, (sameListC wr is.toList is.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .pragma p, .pragma p' => if h : p = p' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  -- (Of different constructors, `false`; of the same without fields,
  -- `break`, `continue` and `null`, `true`.)
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg TypedSource.Stmt.ctorIdx e) h⟩

/-- `sameStmtC` of two lists of statements. -/
partial def sameStmtsC (wr : Bool) : (a b : List TypedSource.Stmt) → SameR a b
  | [], [] => ⟨true, fun _ => rfl⟩
  | x :: xs, y :: ys =>
    ⟨(sameStmtC wr x y).1 && (sameStmtsC wr xs ys).1, fun e => by
      cases e; simp [(sameStmtC wr x x).2 rfl, (sameStmtsC wr xs xs).2 rfl]⟩
  | [], _ :: _ => ⟨false, fun e => by cases e⟩
  | _ :: _, [] => ⟨false, fun e => by cases e⟩

/-- `sameStmtC` of two optional statements. -/
partial def sameOptStmtC (wr : Bool) : (a b : Option TypedSource.Stmt) → SameR a b
  | none, none => ⟨true, fun _ => rfl⟩
  | some x, some y => ⟨(sameStmtC wr x y).1, fun e => by cases e; exact (sameStmtC wr x x).2 rfl⟩
  | none, some _ => ⟨false, fun e => by cases e⟩
  | some _, none => ⟨false, fun e => by cases e⟩

/-- `sameExprC` of two nodes: every constructor compared exactly (#653),
an atomic compound assignment without `wr` by its lowering, which holds
its operands as written, two of different constructors not the same. -/
partial def sameNodeC (wr : Bool) : (n n' : ExprNode) → SameR n n'
  | .paren x i, .paren x' i' =>
    if h : i = i' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .conv k x f a r, .conv k' x' f' a' r' =>
    if h : k = k' ∧ f = f' ∧ a = a' ∧ r = r' then
      ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl⟩ h⟩
  | .unary o k x, .unary o' k' x' =>
    if h : o = o' ∧ k = k' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .logNot x, .logNot x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .extension x, .extension x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .plus x, .plus x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .staticCompoundLit x, .staticCompoundLit x' =>
    ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .realImag m x, .realImag m' x' =>
    if h : m = m' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .addrOf x, .addrOf x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .deref x b, .deref x' b' =>
    if h : b = b' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .member x c i, .member x' c' i' =>
    if h : c = c' ∧ i = i' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .complexPart m x, .complexPart m' x' =>
    if h : m = m' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .arith o k l r f, .arith o' k' l' r' f' =>
    if h : o = o' ∧ k = k' ∧ f = f' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .cmp o k l r f, .cmp o' k' l' r' f' =>
    if h : o = o' ∧ k = k' ∧ f = f' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  | .ptrAdd p i z b, .ptrAdd p' i' z' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameExprC wr p p').1 && (sameExprC wr i i').1, fun e => by
        cases e; simp [(sameExprC wr p p).2 rfl, (sameExprC wr i i).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .ptrDiff l r z, .ptrDiff l' r' z' =>
    if h : z = z' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .logAnd l r, .logAnd l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .logOr l r, .logOr l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .sizeofExpr l r, .sizeofExpr l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .alignofExpr l r, .alignofExpr l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .folded l r, .folded l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .cond c x y, .cond c' x' y' =>
    ⟨(sameExprC wr c c').1 && (sameExprC wr x x').1 && (sameExprC wr y y').1, fun e => by
      cases e; simp [(sameExprC wr c c).2 rfl, (sameExprC wr x x).2 rfl, (sameExprC wr y y).2 rfl]⟩
  | .builtin b as n f, .builtin b' as' n' f' =>
    if h : b = b' ∧ n = n' ∧ f = f' then
      ⟨(sameListC wr as.toList as'.toList).1, fun e => by
        cases e; exact (sameListC wr as.toList as.toList).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  -- (Calls, assignments and bit-fields, which the evaluators do not take
  -- apart, compared exactly too, so that `IntPtrMemo` keeps an expression
  -- with one in it, in an unselected arm say, #650.)
  | .call f as t g, .call f' as' t' g' =>
    if h : g = g' ∧ sameFunType t t' = true then
      ⟨(sameExprC wr f f').1 && (sameListC wr as.toList as'.toList).1, fun e => by
        cases e; simp [(sameExprC wr f f).2 rfl, (sameListC wr as.toList as.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, sameFunType_refl t⟩ h⟩
  | .bitField x c i, .bitField x' c' i' =>
    if h : c = c' ∧ i = i' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .assign l r, .assign l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .comma l r, .comma l' r' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
  | .compoundAssign o k l r t tc fc f, .compoundAssign o' k' l' r' t' tc' fc' f' =>
    if h : o = o' ∧ k = k' ∧ sameQT t t' = true ∧ tc = tc' ∧ fc = fc' ∧ f = f' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, sameQT_refl t, rfl, rfl, rfl⟩ h⟩
  | .ptrCompoundAssign p i z b, .ptrCompoundAssign p' i' z' b' =>
    if h : z = z' ∧ b = b' then
      ⟨(sameExprC wr p p').1 && (sameExprC wr i i').1, fun e => by
        cases e; simp [(sameExprC wr p p).2 rfl, (sameExprC wr i i).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .intPtrAddAssign l p z k, .intPtrAddAssign l' p' z' k' =>
    if h : z = z' ∧ k = k' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr p p').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr p p).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .incDec p i l k t f, .incDec p' i' l' k' t' f' =>
    if h : p = p' ∧ i = i' ∧ k = k' ∧ sameQT t t' = true ∧ f = f' then
      ⟨(sameExprC wr l l').1, fun e => by cases e; exact (sameExprC wr l l).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, sameQT_refl t, rfl⟩ h⟩
  | .ptrIncDec p i l z, .ptrIncDec p' i' l' z' =>
    if h : p = p' ∧ i = i' ∧ z = z' then
      ⟨(sameExprC wr l l').1, fun e => by cases e; exact (sameExprC wr l l).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl⟩ h⟩
  -- (Statement expressions, compound literals, `va_arg`, atomic
  -- operations, builtin calls as written and the operations of variably
  -- modified types, compared exactly too, #653.)
  | .vaArg x, .vaArg x' => ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
  | .unevaluatedBounds bs x, .unevaluatedBounds bs' x' =>
    ⟨(sameBoundsC wr bs.toList bs'.toList).1 && (sameExprC wr x x').1, fun e => by
      cases e; simp [(sameBoundsC wr bs.toList bs.toList).2 rfl, (sameExprC wr x x).2 rfl]⟩
  | .typesCompatible a b ab bb v, .typesCompatible a' b' ab' bb' v' =>
    if h : sameQT a a' = true ∧ sameQT b b' = true then
      ⟨(sameBoundsC wr ab.toList ab'.toList).1 && (sameBoundsC wr bb.toList bb'.toList).1 && (sameExprC wr v v').1,
        fun e => by
          cases e; simp [(sameBoundsC wr ab.toList ab.toList).2 rfl, (sameBoundsC wr bb.toList bb.toList).2 rfl,
            (sameExprC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQT_refl a, sameQT_refl b⟩ h⟩
  | .offsetof t ds is v, .offsetof t' ds' is' v' =>
    if h : sameQT t t' = true then
      ⟨(sameOffsetofDesigs ds.toList ds'.toList).1 && (sameListC wr is.toList is'.toList).1 && (sameExprC wr v v').1,
        fun e => by
          cases e; simp [(sameOffsetofDesigs ds.toList ds.toList).2 rfl, (sameListC wr is.toList is.toList).2 rfl,
            (sameExprC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd (sameQT_refl t) h⟩
  | .generic c x ts os i, .generic c' x' ts' os' i' =>
    if h : i = i' then
      ⟨(sameExprC wr c c').1 && (sameExprC wr x x').1 && (sameAssocTypes ts.toList ts'.toList).1 &&
          (sameListC wr os.toList os'.toList).1, fun e => by
        cases e; simp [(sameExprC wr c c).2 rfl, (sameExprC wr x x).2 rfl, (sameAssocTypes ts.toList ts.toList).2 rfl,
          (sameListC wr os.toList os.toList).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .calleeWrappers ws x, .calleeWrappers ws' x' =>
    if h : ws = ws' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vaListCopy x d, .vaListCopy x' d' =>
    ⟨(sameExprC wr x x').1 && (sameLocalDecl d d').1, fun e => by
      cases e; simp [(sameExprC wr x x).2 rfl, (sameLocalDecl d d).2 rfl]⟩
  | .foldedArgs as x, .foldedArgs as' x' =>
    ⟨(sameListC wr as.toList as'.toList).1 && (sameExprC wr x x').1, fun e => by
      cases e; simp [(sameListC wr as.toList as.toList).2 rfl, (sameExprC wr x x).2 rfl]⟩
  | .builtinCall n as us l, .builtinCall n' as' us' l' =>
    if h : n = n' then
      ⟨(sameListC wr as.toList as'.toList).1 && (sameListC wr us.toList us'.toList).1 && (sameLoweringC wr l l').1,
        fun e => by
          cases e; simp [(sameListC wr as.toList as.toList).2 rfl, (sameListC wr us.toList us.toList).2 rfl,
            (sameLoweringC wr l l).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .atomicLoad x o b, .atomicLoad x' o' b' =>
    if h : o = o' ∧ b = b' then ⟨(sameExprC wr x x').1, fun e => by cases e; exact (sameExprC wr x x).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicStore x v o b, .atomicStore x' v' o' b' =>
    if h : o = o' ∧ b = b' then
      ⟨(sameExprC wr x x').1 && (sameExprC wr v v').1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicExchange x v o b, .atomicExchange x' v' o' b' =>
    if h : o = o' ∧ b = b' then
      ⟨(sameExprC wr x x').1 && (sameExprC wr v v').1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicRMW op x v f o, .atomicRMW op' x' v' f' o' =>
    if h : f = f' ∧ o = o' then
      ⟨(sameRMWOp op op').1 && (sameExprC wr x x').1 && (sameExprC wr v v').1, fun e => by
        cases e; simp [(sameRMWOp op op).2 rfl, (sameExprC wr x x).2 rfl, (sameExprC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .atomicCompareExchange x p d w o o2 b wb, .atomicCompareExchange x' p' d' w' o' o2' b' wb' =>
    if h : w = w' ∧ o = o' ∧ o2 = o2' ∧ b = b' ∧ wb = wb' then
      ⟨(sameExprC wr x x').1 && (sameExprC wr p p').1 && (sameExprC wr d d').1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr p p).2 rfl, (sameExprC wr d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ h⟩
  | .atomicFence o, .atomicFence o' | .atomicSignalFence o, .atomicSignalFence o' =>
    if h : o = o' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  -- (Without `wr`, the operation and its lowering, which holds the
  -- operands as written, shared (`Elab.Body.assignment`), and is all the
  -- evaluators read (`Expr.node`): comparing those operands too would
  -- compare each twice, at each nested assignment, as walking them would,
  -- #653's review. With `wr`, those operands first: each is the same value
  -- in memory as its place in the lowering, unless a pass rebuilt one of
  -- them, `Reuse`.)
  | .atomicCompound op x y a, .atomicCompound op' x' y' a' =>
    if h : op = op' then
      if wr then
        ⟨(sameExprC wr x x').1 && (sameOptC wr y y').1 && (sameAtomicC wr a a').1, fun e => by
          cases e; simp [(sameExprC wr x x).2 rfl, (sameOptC wr y y).2 rfl, (sameAtomicC wr a a).2 rfl]⟩
      else ⟨(sameAtomicC wr a a').1, fun e => by cases e; exact (sameAtomicC wr a a).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .atomicOp a, .atomicOp a' => ⟨(sameAtomicC wr a a').1, fun e => by cases e; exact (sameAtomicC wr a a).2 rfl⟩
  | .vmPtrAdd p i z b, .vmPtrAdd p' i' z' b' =>
    if h : b = b' then
      ⟨(sameExprC wr p p').1 && (sameExprC wr i i').1 && (sameExprC wr z z').1, fun e => by
        cases e; simp [(sameExprC wr p p).2 rfl, (sameExprC wr i i).2 rfl, (sameExprC wr z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmPtrCompoundAssign p i z b, .vmPtrCompoundAssign p' i' z' b' =>
    if h : b = b' then
      ⟨(sameExprC wr p p').1 && (sameExprC wr i i').1 && (sameExprC wr z z').1, fun e => by
        cases e; simp [(sameExprC wr p p).2 rfl, (sameExprC wr i i).2 rfl, (sameExprC wr z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmPtrDiff l r z, .vmPtrDiff l' r' z' =>
    ⟨(sameExprC wr l l').1 && (sameExprC wr r r').1 && (sameExprC wr z z').1, fun e => by
      cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr r r).2 rfl, (sameExprC wr z z).2 rfl]⟩
  | .vmPtrIncDec p i l z, .vmPtrIncDec p' i' l' z' =>
    if h : p = p' ∧ i = i' then
      ⟨(sameExprC wr l l').1 && (sameExprC wr z z').1, fun e => by
        cases e; simp [(sameExprC wr l l).2 rfl, (sameExprC wr z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .vlaSizeof t z, .vlaSizeof t' z' =>
    if h : sameQT t t' = true then ⟨(sameExprC wr z z').1, fun e => by cases e; exact (sameExprC wr z z).2 rfl⟩
    else ⟨false, fun e => by cases e; exact absurd (sameQT_refl t) h⟩
  | .vlaSizeofExpr x z v, .vlaSizeofExpr x' z' v' =>
    if h : v = v' then
      ⟨(sameExprC wr x x').1 && (sameExprC wr z z').1, fun e => by
        cases e; simp [(sameExprC wr x x).2 rfl, (sameExprC wr z z).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vlaBoundExpr b z x, .vlaBoundExpr b' z' x' =>
    if h : b = b' then
      ⟨(sameExprC wr z z').1 && (sameExprC wr x x').1, fun e => by
        cases e; simp [(sameExprC wr z z).2 rfl, (sameExprC wr x x).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .vmTypeName bs x, .vmTypeName bs' x' =>
    ⟨(sameStmtsC wr bs.toList bs'.toList).1 && (sameExprC wr x x').1, fun e => by
      cases e; simp [(sameStmtsC wr bs.toList bs.toList).2 rfl, (sameExprC wr x x).2 rfl]⟩
  | .stmtExpr k b v, .stmtExpr k' b' v' =>
    if h : k = k' then
      ⟨(sameStmtsC wr b.toList b'.toList).1 && (sameOptC wr v v').1, fun e => by
        cases e; simp [(sameStmtsC wr b.toList b.toList).2 rfl, (sameOptC wr v v).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .stmtExprValue x d b, .stmtExprValue x' d' b' =>
    ⟨(sameExprC wr x x').1 && (sameLocalDecl d d').1 && (sameStmtsC wr b.toList b'.toList).1, fun e => by
      cases e; simp [(sameExprC wr x x).2 rfl, (sameLocalDecl d d).2 rfl, (sameStmtsC wr b.toList b.toList).2 rfl]⟩
  | .compoundLit n i d, .compoundLit n' i' d' =>
    if h : n = n' then
      ⟨(sameInitC wr i i').1 && (sameOptDecl d d').1, fun e => by
        cases e; simp [(sameInitC wr i i).2 rfl, (sameOptDecl d d).2 rfl]⟩
    else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .intConst v, .intConst v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .enumConst m v, .enumConst m' v' =>
    if h : m = m' ∧ v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .floatConst v, .floatConst v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .complexConst a b, .complexConst a' b' =>
    if h : a = a' ∧ b = b' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .stringLit v, .stringLit v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .var v, .var v' => if h : v = v' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd rfl h⟩
  | .labelAddr f l, .labelAddr f' l' =>
    if h : f = f' ∧ l = l' then ⟨true, fun _ => rfl⟩ else ⟨false, fun e => by cases e; exact absurd ⟨rfl, rfl⟩ h⟩
  | .sizeofType t v b, .sizeofType t' v' b' =>
    if h : sameQT t t' = true ∧ v = v' ∧ b = b' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQT_refl t, rfl, rfl⟩ h⟩
  | .alignofType t v b, .alignofType t' v' b' =>
    if h : sameQT t t' = true ∧ v = v' ∧ b = b' then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => by cases e; exact absurd ⟨sameQT_refl t, rfl, rfl⟩ h⟩
  | n, n' =>
    if h : n.ctorIdx = n'.ctorIdx then ⟨true, fun _ => rfl⟩
    else ⟨false, fun e => absurd (congrArg ExprNode.ctorIdx e) h⟩
end

/-- The operands as written of an atomic compound assignment, each with
the image a map made of it, while the map walks its lowering, which holds
them again (`Reuse.ofCompound`). -/
abbrev Reuse := List (Expr × Expr)

/-- The image in `s` of the operand that is `e`, if there is one: by
address first, and otherwise exactly (`sameExprC` with `wr`), so that a
map gives `e` the image it would make of it. -/
def Reuse.find? (s : Reuse) (e : Expr) : Option Expr :=
  s.findSome? fun (o, i) => if (sameExprC true e o).1 then some i else none

/-- The operands `l` and `r` of an atomic compound assignment, with their
images `l'` and `r'` under a map. -/
def Reuse.ofCompound (l l' : Expr) (r r' : Option Expr) : Reuse :=
  match r, r' with
  | some x, some y => [(l, l'), (x, y)]
  | _, _ => [(l, l')]

end LeanCFrontend.TypedSource
