/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.EraseEnums.Type
import LeanCFrontend.Ast.TypeMemo

/-!
# Erasing the enumerated types of a type, once per shared node

The elaborator shares the components of types (`TypeIntern`), so a type
can be exponentially larger as a tree than in memory (a chain of typedefs,
each a function type taking and returning the one before, issues #258 and
#298). `CType.eraseEnums`, which follows the tree, would build the whole
tree. `goC` erases each node once: it records the nodes it has erased in a
memo keyed by their address in memory (`withPtrAddr`, as `TypeMemo` does),
and gives a node met again its recorded erasure; and a node that mentions
no complete enumerated type (`CType.hasEnum`) is its own erasure, the same
value, so the erasure shares what the type shares. The memo (`Cache`) is
threaded through the erasure of a whole program
(`LeanCFrontend.Ast.EraseEnums`), so the erasures of a type met in many
places are the same value too; it also records the function types of
declarations by their address (`fF`), so that many declarations of one
function typedef cost one erasure of its parameters.

The walk (`walk`) is iterative, with an explicit stack, as `TypeMemo`'s is,
so that a type as deep as a long chain of typedefs does not use the native
stack; the parameters of a function type are erased tail recursively.

The memo is a `Squash` of a memo whose entries are correct, so that what
the walk returns does not depend on the addresses.
-/

namespace LeanCFrontend.Ast

mutual
/-- Whether `ty` mentions a complete enumerated type of `es`: whether its
erasure is other than itself. -/
def CType.hasEnum (es : Array EnumInfo) : CType → Bool
  | .enum id => (enumCompat? es id).isSome
  | .pointer q => QualType.hasEnum es q
  | .array q _ => QualType.hasEnum es q
  | .function f => FunType.hasEnum es f
  | .atomic b _ _ => CType.hasEnum es b
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr => false
def QualType.hasEnum (es : Array EnumInfo) : QualType → Bool
  | .mk t _ _ => CType.hasEnum es t
def FunType.hasEnum (es : Array EnumInfo) : FunType → Bool
  | .mk r ps _ _ => QualType.hasEnum es r || QualType.hasEnumList es ps
def QualType.hasEnumList (es : Array EnumInfo) : List QualType → Bool
  | [] => false
  | q :: qs => QualType.hasEnum es q || QualType.hasEnumList es qs
end

mutual
theorem CType.eraseEnums_of_hasEnum {es : Array EnumInfo} :
    ∀ c : CType, c.hasEnum es = false → c.eraseEnums es = c
  | .enum id, h => by
    simp only [CType.hasEnum, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [CType.eraseEnums, h]
  | .pointer q, h => by
    simp only [CType.hasEnum] at h; simp only [CType.eraseEnums, QualType.eraseEnums_of_hasEnum q h]
  | .array q _, h => by
    simp only [CType.hasEnum] at h; simp only [CType.eraseEnums, QualType.eraseEnums_of_hasEnum q h]
  | .function f, h => by
    simp only [CType.hasEnum] at h; simp only [CType.eraseEnums, FunType.eraseEnums_of_hasEnum f h]
  | .atomic b _ _, h => by
    simp only [CType.hasEnum] at h; simp only [CType.eraseEnums, CType.eraseEnums_of_hasEnum b h]
  | .void, _ | .int _, _ | .float _, _ | .complex _, _ | .composite _, _ | .nullptr, _ => rfl
theorem QualType.eraseEnums_of_hasEnum {es : Array EnumInfo} :
    ∀ q : QualType, q.hasEnum es = false → q.eraseEnums es = q
  | .mk t _ _, h => by
    simp only [QualType.hasEnum] at h; simp only [QualType.eraseEnums, CType.eraseEnums_of_hasEnum t h]
theorem FunType.eraseEnums_of_hasEnum {es : Array EnumInfo} :
    ∀ f : FunType, f.hasEnum es = false → f.eraseEnums es = f
  | .mk r ps _ _, h => by
    simp only [FunType.hasEnum, Bool.or_eq_false_iff] at h
    simp only [FunType.eraseEnums, QualType.eraseEnums_of_hasEnum r h.1,
      QualType.eraseEnumsList_of_hasEnum ps h.2]
theorem QualType.eraseEnumsList_of_hasEnum {es : Array EnumInfo} :
    ∀ l : List QualType, QualType.hasEnumList es l = false → QualType.eraseEnumsList es l = l
  | [], _ => rfl
  | q :: qs, h => by
    simp only [QualType.hasEnumList, Bool.or_eq_false_iff] at h
    simp only [QualType.eraseEnumsList, QualType.eraseEnums_of_hasEnum q h.1,
      QualType.eraseEnumsList_of_hasEnum qs h.2]
end

namespace EraseEnumsMemo

open TypeMemo (Item weightSum pushEnters weightSum_pushEnters sizeSum sizeOf_pos isLeaf key)

/-- The erasure of `c` and whether it mentions a complete enumerated type. -/
abbrev spec (es : Array EnumInfo) (c : CType) : CType × Bool := (c.eraseEnums es, c.hasEnum es)

/-- A memo of erased nodes, by key (their address): types, and the
function types of declarations (which no type node holds). -/
structure Memo (es : Array EnumInfo) where
  m : Std.HashMap UInt64 (CType × CType × Bool)
  ok : ∀ (k : UInt64) (e : CType × CType × Bool), m[k]? = some e → (e.2.1, e.2.2) = spec es e.1
  mf : Std.HashMap UInt64 (FunType × FunType × Bool)
  okf : ∀ (k : UInt64) (e : FunType × FunType × Bool), mf[k]? = some e →
    e.2.1 = e.1.eraseEnums es ∧ e.2.2 = e.1.hasEnum es

abbrev Cache (es : Array EnumInfo) := Squash (Memo es)

def Memo.empty (es : Array EnumInfo) : Memo es :=
  ⟨{}, fun _ _ he => by simp at he, {}, fun _ _ he => by simp at he⟩

def Cache.empty (es : Array EnumInfo) : Cache es := Squash.mk (Memo.empty es)

instance (es : Array EnumInfo) : Inhabited (Cache es) := ⟨Cache.empty es⟩

variable {es : Array EnumInfo}

/-- Record the erasure `r` of the type `c` under key `k`. -/
def Memo.set (M : Memo es) (k : UInt64) (c : CType) (r : CType × Bool) (h : r = spec es c) :
    Memo es :=
  { M with
    m := M.m.insert k (c, r.1, r.2)
    ok := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      · simp only [Option.some.injEq] at he; rw [← he]; exact h
      · exact M.ok k' e he }

/-- Record the erasure `r` of the function type `f` under key `k`. -/
def Memo.setF (M : Memo es) (k : UInt64) (f : FunType) (r : FunType × Bool)
    (h : r = (f.eraseEnums es, f.hasEnum es)) : Memo es :=
  { M with
    mf := M.mf.insert k (f, r.1, r.2)
    okf := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      · simp only [Option.some.injEq] at he; rw [← he]; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact M.okf k' e he }

/-- The erasure recorded for `c` under key `k`. -/
def Memo.get (M : Memo es) (k : UInt64) (c : CType) : Option (CType × Bool) :=
  match M.m[k]? with
  | some e => if TypeMemo.same e.1 c then some (e.2.1, e.2.2) else none
  | none => none

theorem Memo.get_eq (M : Memo es) {k : UInt64} {c : CType} {r : CType × Bool}
    (h : M.get k c = some r) : r = spec es c := by
  simp only [Memo.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      rw [← h, M.ok k e he, TypeMemo.same_eq hs]
    next => simp at h
  next => simp at h

/-- Equality of function types by their address in memory, with structural
equality as the fallback the proofs need (never taken: an entry is found
under the key of its own address, and the memo keeps it alive). -/
def sameF (e f : FunType) : Bool :=
  withPtrEq e f (fun _ => TypeIntern.typeEqC (.function e) (.function f))
    (fun h => h ▸ TypeIntern.typeEqC_refl _)

theorem sameF_eq {e f : FunType} (h : sameF e f = true) : e = f := by
  simp only [sameF, withPtrEq] at h
  exact CType.function.inj (TypeIntern.typeEqC_iff.1 h)

/-- The erasure recorded for the function type `f` under key `k`. -/
def Memo.getF (M : Memo es) (k : UInt64) (f : FunType) :
    Option { r : FunType × Bool // r = (f.eraseEnums es, f.hasEnum es) } :=
  match h : M.mf[k]? with
  | some e =>
    if hs : sameF e.1 f then
      have he := M.okf k e h
      some ⟨(e.2.1, e.2.2), by rw [he.1, he.2, sameF_eq hs]⟩
    else none
  | none => none

/-- The erasure of a node without components. -/
def leafE (es : Array EnumInfo) : CType → CType × Bool
  | .enum id =>
    match enumCompat? es id with
    | some k => (.int k, true)
    | none => (.enum id, false)
  | c => (c, false)

theorem leafE_eq {c : CType} (h : isLeaf c = true) : leafE es c = spec es c := by
  cases c <;> simp_all [isLeaf, leafE, spec, CType.eraseEnums, CType.hasEnum]
  next id => cases enumCompat? es id <;> simp

instance {α : Type} {a : α} : Subsingleton { r : α // r = a } :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext (hx.trans hy.symm)⟩

/-- The erasure of `c`: at once at a node without components, and
otherwise through the memo where it has `c` (the fallback, the erasure
along the tree, is never taken by the walk, which looks up only nodes it
has recorded). -/
@[inline] def Memo.lookup (M : Memo es) (c : CType) : { r : CType × Bool // r = spec es c } :=
  if h : isLeaf c then ⟨leafE es c, leafE_eq h⟩
  else withPtrAddr c (fun u =>
      match hg : M.get (key u) c with
      | some r => ⟨r, M.get_eq hg⟩
      | none => ⟨spec es c, rfl⟩)
    fun _ _ => Subsingleton.elim _ _

/-- `ε d` (`mk`) where `g d` (`b`), and otherwise `d` itself, the same
value, so that the erasure shares what the type shares. -/
@[inline] def keep {α : Type} {ε : α → α} {g : α → Bool} (hk : ∀ x, g x = false → ε x = x)
    (d : α) (b : Bool) (hb : b = g d) (mk : Unit → α) (hmk : b = true → mk () = ε d) :
    { r : α × Bool // r = (ε d, g d) } :=
  if h : b then ⟨(mk (), true), by rw [hmk h, ← h, hb]⟩
  else ⟨(d, false), by
    have h' : g d = false := by rw [← hb]; simpa using h
    rw [hk d h', h']⟩

/-- The erasures of the parameters `ps`, from the memo, after `acc`
reversed (tail recursively), and whether any mentions a complete enumerated
type (or `b`). -/
def eraseL (M : Memo es) : (ps acc : List QualType) → (b : Bool) →
    { r : List QualType × Bool //
      r = (acc.reverse ++ QualType.eraseEnumsList es ps, b || QualType.hasEnumList es ps) }
  | [], acc, b => ⟨(acc.reverse, b), by simp [QualType.eraseEnumsList, QualType.hasEnumList]⟩
  | .mk t qs w :: ps, acc, b =>
    let r := M.lookup t
    let s := eraseL M ps (.mk r.1.1 qs w :: acc) (b || r.1.2)
    ⟨s.1, by
      rw [s.2, r.2]
      simp [QualType.eraseEnumsList, QualType.hasEnumList, QualType.eraseEnums, QualType.hasEnum,
        Bool.or_assoc]⟩

/-- The erasure of a function type whose component types are in the memo. -/
@[inline] def buildF (M : Memo es) (f : FunType) :
    { r : FunType × Bool // r = (f.eraseEnums es, f.hasEnum es) } :=
  match f with
  | .mk (.mk t qs w) ps v p =>
    let r := M.lookup t
    let s := eraseL M ps [] false
    keep FunType.eraseEnums_of_hasEnum _ (r.1.2 || s.1.2)
      (by rw [r.2, s.2]; simp [FunType.hasEnum, QualType.hasEnum])
      (fun _ => .mk (.mk r.1.1 qs w) s.1.1 v p)
      (fun _ => by rw [r.2, s.2]; simp [FunType.eraseEnums, QualType.eraseEnums])

/-- The erasure of a node whose components are in the memo. -/
def build (M : Memo es) (d : CType) : { r : CType × Bool // r = spec es d } :=
  match d with
  | .pointer (.mk t qs w) =>
    let r := M.lookup t
    keep CType.eraseEnums_of_hasEnum _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .pointer (.mk r.1.1 qs w)) (fun _ => by rw [r.2]; rfl)
  | .array (.mk t qs w) n =>
    let r := M.lookup t
    keep CType.eraseEnums_of_hasEnum _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .array (.mk r.1.1 qs w) n) (fun _ => by rw [r.2]; rfl)
  | .atomic b sz al =>
    let r := M.lookup b
    keep CType.eraseEnums_of_hasEnum _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .atomic r.1.1 sz al) (fun _ => by rw [r.2]; rfl)
  | .function f =>
    let r := buildF M f
    keep CType.eraseEnums_of_hasEnum _ r.1.2 (by rw [r.2]; rfl)
      (fun _ => .function r.1.1) (fun _ => by rw [r.2]; rfl)
  | d => ⟨spec es d, rfl⟩

/-- The component types of a node. -/
def kids : CType → List CType
  | .pointer q | .array q _ => [q.ty]
  | .atomic b _ _ => [b]
  | .function (.mk r ps _ _) => r.ty :: ps.map QualType.ty
  | _ => []

theorem sizeSum_map_ty : ∀ ps : List QualType, sizeSum (ps.map QualType.ty) < sizeOf ps
  | [] => by simp [sizeSum]
  | .mk t qs w :: ps => by
    have := sizeSum_map_ty ps
    simp only [List.map_cons, sizeSum, QualType.ty, List.cons.sizeOf_spec, QualType.mk.sizeOf_spec]
    omega

theorem kids_lt (c : CType) : sizeSum (kids c) < sizeOf c := by
  rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, ps, _, _⟩⟩ | _ | _ | _
  all_goals simp [kids, sizeSum, QualType.ty]
  all_goals try omega
  have := sizeSum_map_ty ps
  omega

/-- The walk, with an explicit stack (so that a type as deep as a long
chain of typedefs does not use the native stack): at `enter d`, a node
without components or in the memo is skipped, and otherwise its components
are entered before its exit; at `exit d`, its components are in the memo,
and `d` is erased from them (`build`) and recorded. -/
def walk (M : Memo es) : List Item → Cache es
  | [] => Squash.mk M
  | .enter d :: S =>
    if isLeaf d then walk M S
    else withPtrAddr d (fun u =>
      if (M.get (key u) d).isSome then walk M S
      else walk M (pushEnters (kids d) (.exit d :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d :: S =>
    let r := build M d
    withPtrAddr d (fun u => walk (M.set (key u) d r.1 r.2) S) (fun _ _ => Subsingleton.elim _ _)
termination_by S => weightSum S
decreasing_by
  all_goals simp only [weightSum, Item.weight]
  all_goals first
    | omega
    | (have := sizeOf_pos d; omega)
    | (rw [weightSum_pushEnters]; simp only [weightSum, Item.weight]; have := kids_lt d; omega)

/-- What a walk returns: `b`, and the memo. -/
abbrev Out {β : Type} (es : Array EnumInfo) (b : β) := { r : β × Cache es // r.1 = b }

instance {β : Type} {b : β} : Subsingleton (Out es b) :=
  ⟨fun ⟨⟨a, m⟩, ha⟩ ⟨⟨a', n⟩, hb⟩ => by
    have : a = a' := ha.trans hb.symm
    subst this
    cases Subsingleton.elim m n
    rfl⟩

/-- What the erasure of a part of a program returns: its erasure (`f`), and
the memo. -/
abbrev Res {α : Type} (es : Array EnumInfo) (f : α → α) (x : α) := Out es (f x)

/-- The erasure of `c`, through the memo, and the memo with `c` and the
nodes below it. -/
def goC (q : Cache es) (c : CType) : Out es (spec es c) :=
  if h : isLeaf c then ⟨(leafE es c, q), leafE_eq h⟩
  else Squash.lift q fun M =>
    Squash.lift (walk M [.enter c]) fun M' =>
      let r := M'.lookup c
      ⟨(r.1, Squash.mk M'), r.2⟩

/-- The erasure of a qualified type, through the memo; `x` itself where it
mentions no complete enumerated type. -/
def fQ (es : Array EnumInfo) (q : Cache es) (x : QualType) : Res es (QualType.eraseEnums es) x :=
  match x with
  | .mk t qs w =>
    let r := goC q t
    let k := keep (ε := QualType.eraseEnums es) QualType.eraseEnums_of_hasEnum (.mk t qs w) r.1.1.2
      (by rw [r.2]; rfl) (fun _ => .mk r.1.1.1 qs w) (fun _ => by rw [r.2]; rfl)
    ⟨(k.1.1, r.1.2), congrArg Prod.fst k.2⟩

/-- The erasure of a function type, through the memo, in which a function
type met again (the type of many declarations, through a typedef) is found
by its address. -/
def fF (es : Array EnumInfo) (q : Cache es) (f : FunType) : Res es (FunType.eraseEnums es) f :=
  Squash.lift q fun M => withPtrAddr f (fun u =>
    match M.getF (key u) f with
    | some r => ⟨(r.1.1, q), congrArg Prod.fst r.2⟩
    | none =>
      Squash.lift (walk M (pushEnters (kids (.function f)) [])) fun M' =>
        let r := buildF M' f
        ⟨(r.1.1, Squash.mk (M'.setF (key u) f r.1 r.2)), congrArg Prod.fst r.2⟩)
    (fun _ _ => Subsingleton.elim _ _)

end EraseEnumsMemo

end LeanCFrontend.Ast
