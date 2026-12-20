/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.EraseEnums.Memo

/-!
# Renaming the bounds of variable length array types, once per shared node

`CType.renameBounds σ ty` is `ty` with the bound `b` of each variable
length array (`ArrayLen.variable b`) at any depth renamed to `n` where
`σ b = some n`. Lowering resolves the bound ids of the typed source tree
to the names of their hidden objects this way (`TypedSource.Temps`).

The elaborator shares the components of types (`TypeIntern`), so a type
can be exponentially larger as a tree than in memory, and a type met in
many places is one value. The renaming renames each node once, as
`EraseEnumsMemo` erases enumerated types: it records the nodes it has
renamed in a memo keyed by their address in memory (`withPtrAddr`), gives a
node met again its recorded renaming, and a node with no bound to rename
(`CType.hasBound`) is its own renaming, the same value, so that the
renaming shares what the type shares. The memo (`Cache`) is filled with
the types of a whole function first (`addQ`, `addF`), and then read
(`lookupQ`, `lookupF`), so the renamings of a type met in many places are
the same value too.

The walk is iterative, with an explicit stack, so that a type as deep as a
long chain of typedefs does not use the native stack, and the memo is a
`Squash` of a memo whose entries are correct, so that what the walk
returns does not depend on the addresses.
-/

namespace LeanCFrontend.Ast

/-- The length `n` with its bound renamed by `σ`. -/
def ArrayLen.renameBound (σ : String → Option String) : ArrayLen → ArrayLen
  | .variable b => .variable ((σ b).getD b)
  | n => n

/-- Whether `σ` renames the bound of the length `n`. -/
def ArrayLen.hasBound (σ : String → Option String) : ArrayLen → Bool
  | .variable b => (σ b).isSome
  | _ => false

theorem ArrayLen.renameBound_of_hasBound {σ : String → Option String} :
    ∀ n : ArrayLen, n.hasBound σ = false → n.renameBound σ = n
  | .variable b, h => by
    simp only [ArrayLen.hasBound, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [ArrayLen.renameBound, h]
  | .fixed _, _ | .incomplete, _ | .unspecified, _ => rfl

mutual
/-- `ty` with the bound of each variable length array renamed by `σ`, at
any depth. -/
def CType.renameBounds (σ : String → Option String) : CType → CType
  | .pointer q => .pointer (QualType.renameBounds σ q)
  | .array q n => .array (QualType.renameBounds σ q) (n.renameBound σ)
  | .function f => .function (FunType.renameBounds σ f)
  | .atomic b sz al => .atomic (CType.renameBounds σ b) sz al
  | .void => .void
  | .int k => .int k
  | .enum id => .enum id
  | .float k => .float k
  | .complex k => .complex k
  | .composite id => .composite id
  | .nullptr => .nullptr
def QualType.renameBounds (σ : String → Option String) : QualType → QualType
  | .mk t q w => .mk (CType.renameBounds σ t) q w
def FunType.renameBounds (σ : String → Option String) : FunType → FunType
  | .mk r ps v p => .mk (QualType.renameBounds σ r) (QualType.renameBoundsList σ ps) v p
def QualType.renameBoundsList (σ : String → Option String) : List QualType → List QualType
  | [] => []
  | q :: qs => QualType.renameBounds σ q :: QualType.renameBoundsList σ qs
end

mutual
/-- Whether `ty` has a bound that `σ` renames: whether its renaming is
other than itself. -/
def CType.hasBound (σ : String → Option String) : CType → Bool
  | .pointer q => QualType.hasBound σ q
  | .array q n => QualType.hasBound σ q || n.hasBound σ
  | .function f => FunType.hasBound σ f
  | .atomic b _ _ => CType.hasBound σ b
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => false
def QualType.hasBound (σ : String → Option String) : QualType → Bool
  | .mk t _ _ => CType.hasBound σ t
def FunType.hasBound (σ : String → Option String) : FunType → Bool
  | .mk r ps _ _ => QualType.hasBound σ r || QualType.hasBoundList σ ps
def QualType.hasBoundList (σ : String → Option String) : List QualType → Bool
  | [] => false
  | q :: qs => QualType.hasBound σ q || QualType.hasBoundList σ qs
end

mutual
theorem CType.renameBounds_of_hasBound {σ : String → Option String} :
    ∀ c : CType, c.hasBound σ = false → c.renameBounds σ = c
  | .pointer q, h => by
    simp only [CType.hasBound] at h; simp only [CType.renameBounds, QualType.renameBounds_of_hasBound q h]
  | .array q n, h => by
    simp only [CType.hasBound, Bool.or_eq_false_iff] at h
    simp only [CType.renameBounds, QualType.renameBounds_of_hasBound q h.1,
      ArrayLen.renameBound_of_hasBound n h.2]
  | .function f, h => by
    simp only [CType.hasBound] at h; simp only [CType.renameBounds, FunType.renameBounds_of_hasBound f h]
  | .atomic b _ _, h => by
    simp only [CType.hasBound] at h; simp only [CType.renameBounds, CType.renameBounds_of_hasBound b h]
  | .void, _ | .int _, _ | .enum _, _ | .float _, _ | .complex _, _ | .composite _, _ | .nullptr, _ => rfl
theorem QualType.renameBounds_of_hasBound {σ : String → Option String} :
    ∀ q : QualType, q.hasBound σ = false → q.renameBounds σ = q
  | .mk t _ _, h => by
    simp only [QualType.hasBound] at h; simp only [QualType.renameBounds, CType.renameBounds_of_hasBound t h]
theorem FunType.renameBounds_of_hasBound {σ : String → Option String} :
    ∀ f : FunType, f.hasBound σ = false → f.renameBounds σ = f
  | .mk r ps _ _, h => by
    simp only [FunType.hasBound, Bool.or_eq_false_iff] at h
    simp only [FunType.renameBounds, QualType.renameBounds_of_hasBound r h.1,
      QualType.renameBoundsList_of_hasBound ps h.2]
theorem QualType.renameBoundsList_of_hasBound {σ : String → Option String} :
    ∀ l : List QualType, QualType.hasBoundList σ l = false → QualType.renameBoundsList σ l = l
  | [], _ => rfl
  | q :: qs, h => by
    simp only [QualType.hasBoundList, Bool.or_eq_false_iff] at h
    simp only [QualType.renameBoundsList, QualType.renameBounds_of_hasBound q h.1,
      QualType.renameBoundsList_of_hasBound qs h.2]
end

namespace RenameBoundsMemo

open TypeMemo (Item weightSum pushEnters weightSum_pushEnters sizeSum sizeOf_pos isLeaf key)

variable {σ : String → Option String}

/-- The renaming of `c` and whether it has a bound to rename. -/
abbrev spec (σ : String → Option String) (c : CType) : CType × Bool := (c.renameBounds σ, c.hasBound σ)

/-- A memo of renamed nodes, by key (their address): types, and function
types (which no type node holds as such: the type of a call). -/
structure Memo (σ : String → Option String) where
  m : Std.HashMap UInt64 (CType × CType × Bool)
  ok : ∀ (k : UInt64) (e : CType × CType × Bool), m[k]? = some e → (e.2.1, e.2.2) = spec σ e.1
  mf : Std.HashMap UInt64 (FunType × FunType × Bool)
  okf : ∀ (k : UInt64) (e : FunType × FunType × Bool), mf[k]? = some e →
    e.2.1 = e.1.renameBounds σ ∧ e.2.2 = e.1.hasBound σ

abbrev Cache (σ : String → Option String) := Squash (Memo σ)

def Memo.empty (σ : String → Option String) : Memo σ :=
  ⟨{}, fun _ _ he => by simp at he, {}, fun _ _ he => by simp at he⟩

def Cache.empty (σ : String → Option String) : Cache σ := Squash.mk (Memo.empty σ)

instance (σ : String → Option String) : Inhabited (Cache σ) := ⟨Cache.empty σ⟩

/-- Record the renaming `r` of the type `c` under key `k`. -/
def Memo.set (M : Memo σ) (k : UInt64) (c : CType) (r : CType × Bool) (h : r = spec σ c) :
    Memo σ :=
  { M with
    m := M.m.insert k (c, r.1, r.2)
    ok := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      · simp only [Option.some.injEq] at he; rw [← he]; exact h
      · exact M.ok k' e he }

/-- Record the renaming `r` of the function type `f` under key `k`. -/
def Memo.setF (M : Memo σ) (k : UInt64) (f : FunType) (r : FunType × Bool)
    (h : r = (f.renameBounds σ, f.hasBound σ)) : Memo σ :=
  { M with
    mf := M.mf.insert k (f, r.1, r.2)
    okf := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      · simp only [Option.some.injEq] at he; rw [← he]; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact M.okf k' e he }

/-- The renaming recorded for `c` under key `k`. -/
def Memo.get (M : Memo σ) (k : UInt64) (c : CType) : Option (CType × Bool) :=
  match M.m[k]? with
  | some e => if TypeMemo.same e.1 c then some e.2 else none
  | none => none

theorem Memo.get_eq (M : Memo σ) {k : UInt64} {c : CType} {r : CType × Bool}
    (h : M.get k c = some r) : r = spec σ c := by
  simp only [Memo.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      have := M.ok k e he
      rw [TypeMemo.same_eq hs] at this
      rw [← h, ← this]
    next => simp at h
  next => simp at h

/-- The renaming recorded for the function type `f` under key `k`. -/
def Memo.getF (M : Memo σ) (k : UInt64) (f : FunType) :
    Option { r : FunType × Bool // r = (f.renameBounds σ, f.hasBound σ) } :=
  match h : M.mf[k]? with
  | some e =>
    if hs : EraseEnumsMemo.sameF e.1 f then
      have he := M.okf k e h
      some ⟨(e.2.1, e.2.2), by rw [he.1, he.2, EraseEnumsMemo.sameF_eq hs]⟩
    else none
  | none => none

theorem leaf_eq {c : CType} (h : isLeaf c = true) : (c, false) = spec σ c := by
  cases c <;> simp_all [isLeaf, spec, CType.renameBounds, CType.hasBound]

/-- The renaming of `c`: at once at a node without components, and
otherwise through the memo where it has `c` (the fallback, the renaming
along the tree, is never taken by the walk, which looks up only nodes it
has recorded). -/
@[inline] def Memo.lookup (M : Memo σ) (c : CType) : { r : CType × Bool // r = spec σ c } :=
  if h : isLeaf c then ⟨(c, false), leaf_eq h⟩
  else withPtrAddr c (fun u =>
      match hg : M.get (key u) c with
      | some r => ⟨r, M.get_eq hg⟩
      | none => ⟨spec σ c, rfl⟩)
    fun _ _ => Subsingleton.elim _ _

/-- The renamings of the parameters `ps`, from the memo, after `acc`
reversed (tail recursively), and whether any has a bound to rename (or
`b`). -/
def renameL (M : Memo σ) : (ps acc : List QualType) → (b : Bool) →
    { r : List QualType × Bool //
      r = (acc.reverse ++ QualType.renameBoundsList σ ps, b || QualType.hasBoundList σ ps) }
  | [], acc, b => ⟨(acc.reverse, b), by simp [QualType.renameBoundsList, QualType.hasBoundList]⟩
  | .mk t qs w :: ps, acc, b =>
    let r := M.lookup t
    let s := renameL M ps (.mk r.1.1 qs w :: acc) (b || r.1.2)
    ⟨s.1, by
      rw [s.2, r.2]
      simp [QualType.renameBoundsList, QualType.hasBoundList, QualType.renameBounds, QualType.hasBound,
        Bool.or_assoc]⟩

/-- The renaming of a function type whose component types are in the memo. -/
@[inline] def buildF (M : Memo σ) (f : FunType) :
    { r : FunType × Bool // r = (f.renameBounds σ, f.hasBound σ) } :=
  match f with
  | .mk (.mk t qs w) ps v p =>
    let r := M.lookup t
    let s := renameL M ps [] false
    EraseEnumsMemo.keep FunType.renameBounds_of_hasBound _ (r.1.2 || s.1.2)
      (by rw [r.2, s.2]; simp [FunType.hasBound, QualType.hasBound])
      (fun _ => .mk (.mk r.1.1 qs w) s.1.1 v p)
      (fun _ => by rw [r.2, s.2]; simp [FunType.renameBounds, QualType.renameBounds])

/-- The renaming of a node whose components are in the memo. -/
def build (M : Memo σ) (d : CType) : { r : CType × Bool // r = spec σ d } :=
  match d with
  | .pointer (.mk t qs w) =>
    let r := M.lookup t
    EraseEnumsMemo.keep CType.renameBounds_of_hasBound _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .pointer (.mk r.1.1 qs w)) (fun _ => by rw [r.2]; rfl)
  | .array (.mk t qs w) n =>
    let r := M.lookup t
    EraseEnumsMemo.keep CType.renameBounds_of_hasBound _ (r.1.2 || n.hasBound σ) (by rw [r.2]; rfl)
      (fun _ => .array (.mk r.1.1 qs w) (n.renameBound σ)) (fun _ => by rw [r.2]; rfl)
  | .atomic b sz al =>
    let r := M.lookup b
    EraseEnumsMemo.keep CType.renameBounds_of_hasBound _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .atomic r.1.1 sz al) (fun _ => by rw [r.2]; rfl)
  | .function f =>
    -- (The function type's renaming, where the memo has it: the type of a
    -- call through it, `fF`.)
    let r : { r : FunType × Bool // r = (f.renameBounds σ, f.hasBound σ) } :=
      withPtrAddr f (fun u =>
        match M.getF (key u) f with
        | some r => r
        | none => buildF M f)
        (fun _ _ => Subsingleton.elim _ _)
    EraseEnumsMemo.keep CType.renameBounds_of_hasBound _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .function r.1.1) (fun _ => by rw [r.2]; rfl)
  | d => ⟨spec σ d, rfl⟩

/-- `k` of the memo `M` with, for a function type node `d`, its function
type's renaming (from `d`'s, `r`) under the function type's key, so that
the type of a call through it has it (`fF`). -/
@[inline] def Memo.withF (M : Memo σ) (d : CType) (r : CType × Bool) (h : r = spec σ d)
    (k : Memo σ → Cache σ) : Cache σ :=
  match d, r, h with
  | .function f, (.function g, b), h =>
    withPtrAddr f (fun u => k (M.setF (key u) f (g, b) (by
      simp only [spec, CType.renameBounds, CType.hasBound, Prod.mk.injEq, CType.function.injEq] at h
      rw [h.1, h.2])))
      (fun _ _ => Subsingleton.elim _ _)
  | _, _, _ => k M

/-- The walk, with an explicit stack: at `enter d`, a node without
components or in the memo is skipped, and otherwise its components are
entered before its exit; at `exit d`, its components are in the memo, and
`d` is renamed from them (`build`) and recorded. -/
def walk (M : Memo σ) : List Item → Cache σ
  | [] => Squash.mk M
  | .enter d :: S =>
    if isLeaf d then walk M S
    else withPtrAddr d (fun u =>
      if (M.get (key u) d).isSome then walk M S
      else walk M (pushEnters (EraseEnumsMemo.kids d) (.exit d :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d :: S =>
    let r := build M d
    withPtrAddr d (fun u => (M.set (key u) d r.1 r.2).withF d r.1 r.2 fun M => walk M S)
      (fun _ _ => Subsingleton.elim _ _)
termination_by S => weightSum S
decreasing_by
  all_goals simp only [weightSum, Item.weight]
  all_goals first
    | omega
    | (have := sizeOf_pos d; omega)
    | (rw [weightSum_pushEnters]; simp only [weightSum, Item.weight]
       have := EraseEnumsMemo.kids_lt d; omega)

/-- What a walk returns: `b`, and the memo. -/
abbrev Out {β : Type} (σ : String → Option String) (b : β) := { r : β × Cache σ // r.1 = b }

instance {β : Type} {b : β} : Subsingleton (Out σ b) :=
  ⟨fun ⟨⟨a, m⟩, ha⟩ ⟨⟨a', n⟩, hb⟩ => by
    have : a = a' := ha.trans hb.symm
    subst this
    cases Subsingleton.elim m n
    rfl⟩

/-- The renaming of `c`, through the memo, and the memo with `c` and the
nodes below it. -/
def goC (q : Cache σ) (c : CType) : Out σ (spec σ c) :=
  if h : isLeaf c then ⟨((c, false), q), leaf_eq h⟩
  else Squash.lift q fun M => withPtrAddr c (fun u =>
    -- (A node met again at once.)
    match hg : M.get (key u) c with
    | some r => ⟨(r, Squash.mk M), M.get_eq hg⟩
    | none =>
      Squash.lift (walk M [.enter c]) fun M' =>
        let r := M'.lookup c
        ⟨(r.1, Squash.mk M'), r.2⟩)
    (fun _ _ => Subsingleton.elim _ _)

theorem leafQ_eq {x : QualType} (h : isLeaf x.ty = true) : x = x.renameBounds σ := by
  cases x with
  | mk t qs w =>
    have := congrArg Prod.fst (leaf_eq (σ := σ) h)
    simp only [QualType.renameBounds]
    exact congrArg (QualType.mk · qs w) this

theorem renameBounds_eta (x : QualType) :
    x.renameBounds σ = .mk (x.ty.renameBounds σ) x.quals x.written := by
  cases x; rfl

/-- The renaming of a function type, through the memo, in which a function
type met again is found by its address. -/
def fF (σ : String → Option String) (q : Cache σ) (f : FunType) : Out σ (f.renameBounds σ) :=
  Squash.lift q fun M => withPtrAddr f (fun u =>
    match M.getF (key u) f with
    | some r => ⟨(r.1.1, q), congrArg Prod.fst r.2⟩
    | none =>
      Squash.lift (walk M (pushEnters (EraseEnumsMemo.kids (.function f)) [])) fun M' =>
        let r := buildF M' f
        ⟨(r.1.1, Squash.mk (M'.setF (key u) f r.1 r.2)), congrArg Prod.fst r.2⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-! The renaming in two steps, so that the second allocates only what it
renames: `addQ` and `addF` record the types met in the memo, and
`lookupQ` and `lookupF` read their renamings from it. A type the memo does
not have is renamed along the tree (`Memo.lookup`), which gives the same
type. -/

/-- The memo with the qualified type `x` and the nodes below it. -/
def addQ (q : Cache σ) (x : QualType) : Cache σ :=
  if isLeaf x.ty then q else (goC q x.ty).1.2

/-- The memo with the function type `f` and the nodes below it. -/
def addF (q : Cache σ) (f : FunType) : Cache σ := (fF σ q f).1.2

/-- The renaming of a qualified type, from the memo; `x` itself where it has
no bound to rename. -/
def lookupQ (q : Cache σ) (x : QualType) : { y : QualType // y = x.renameBounds σ } :=
  if h : isLeaf x.ty then ⟨x, leafQ_eq h⟩
  else Squash.lift q fun M =>
    let r := M.lookup x.ty
    if hb : r.1.2 then ⟨.mk r.1.1 x.quals x.written, by
      rw [renameBounds_eta]; show QualType.mk r.1.1 x.quals x.written = _
      rw [congrArg Prod.fst r.2]⟩
    else ⟨x, by
      have h' : x.ty.hasBound σ = false := by
        have := congrArg Prod.snd r.2; simp only [spec] at this; rw [← this]; simpa using hb
      rw [renameBounds_eta, CType.renameBounds_of_hasBound _ h']; cases x; rfl⟩

/-- The renaming of a function type, from the memo. -/
def lookupF (q : Cache σ) (f : FunType) : { g : FunType // g = f.renameBounds σ } :=
  Squash.lift q fun M => withPtrAddr f (fun u =>
    match M.getF (key u) f with
    | some r => ⟨r.1.1, congrArg Prod.fst r.2⟩
    | none => ⟨(buildF M f).1.1, congrArg Prod.fst (buildF M f).2⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-- Whether the qualified type `x` has a bound to rename, from the memo. -/
def hasBoundQ (q : Cache σ) (x : QualType) : { b : Bool // b = x.ty.hasBound σ } :=
  if h : isLeaf x.ty then ⟨false, congrArg Prod.snd (leaf_eq h)⟩
  else Squash.lift q fun M => ⟨(M.lookup x.ty).1.2, congrArg Prod.snd (M.lookup x.ty).2⟩

/-- Whether the function type `f` has a bound to rename, from the memo. -/
def hasBoundF (q : Cache σ) (f : FunType) : { b : Bool // b = f.hasBound σ } :=
  Squash.lift q fun M => withPtrAddr f (fun u =>
    match M.getF (key u) f with
    | some r => ⟨r.1.2, congrArg Prod.snd r.2⟩
    | none => ⟨(buildF M f).1.2, congrArg Prod.snd (buildF M f).2⟩)
    (fun _ _ => Subsingleton.elim _ _)

end RenameBoundsMemo

end LeanCFrontend.Ast
