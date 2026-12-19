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
places are the same value too.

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

/-- An erased node: the node, its erasure, and whether that is other than
itself. -/
abbrev Entry := CType × CType × Bool

/-- A memo of erased nodes, by key (their address). -/
structure Memo (es : Array EnumInfo) where
  m : Std.HashMap UInt64 Entry
  ok : ∀ (k : UInt64) (e : Entry), m[k]? = some e →
    e.2.1 = e.1.eraseEnums es ∧ e.2.2 = e.1.hasEnum es

abbrev Cache (es : Array EnumInfo) := Squash (Memo es)

def Cache.empty (es : Array EnumInfo) : Cache es := Squash.mk ⟨{}, fun _ _ he => by simp at he⟩

instance (es : Array EnumInfo) : Inhabited (Cache es) := ⟨Cache.empty es⟩

/-- Record the erasure `r` of `c`, under key `k`. -/
def Cache.insert {es : Array EnumInfo} (q : Cache es) (k : UInt64) (c r : CType) (b : Bool)
    (h : r = c.eraseEnums es ∧ b = c.hasEnum es) : Cache es :=
  Squash.lift q (fun M => Squash.mk ⟨M.m.insert k (c, r, b), fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    · simp only [Option.some.injEq] at he; rw [← he]; exact h
    · exact M.ok k' e he⟩)

/-- What a walk returns: the image of `x` under `f`, and the memo. -/
abbrev Res {α : Type} (es : Array EnumInfo) (f : α → α) (x : α) :=
  { r : α × Cache es // r.1 = f x }

instance {α : Type} {es : Array EnumInfo} {f : α → α} {x : α} : Subsingleton (Res es f x) :=
  ⟨fun ⟨⟨a, m⟩, ha⟩ ⟨⟨b, n⟩, hb⟩ => by
    have : a = b := ha.trans hb.symm
    subst this
    cases Subsingleton.elim m n
    rfl⟩

/-- What the walk of a type returns: its erasure (`f`), whether that is
other than itself (`g`), and the memo. -/
abbrev ResT {α : Type} (es : Array EnumInfo) (f : α → α) (g : α → Bool) (x : α) :=
  { r : α × Bool × Cache es // r.1 = f x ∧ r.2.1 = g x }

instance {α : Type} {es : Array EnumInfo} {f : α → α} {g : α → Bool} {x : α} :
    Subsingleton (ResT es f g x) :=
  ⟨fun ⟨⟨a, b, m⟩, ha⟩ ⟨⟨a', b', n⟩, hb⟩ => by
    have h1 : a = a' := ha.1.trans hb.1.symm
    have h2 : b = b' := ha.2.trans hb.2.symm
    subst h1 h2
    cases Subsingleton.elim m n
    rfl⟩

abbrev ResC (es : Array EnumInfo) := ResT es (CType.eraseEnums es) (CType.hasEnum es)

/-- The erasure of the node `c` with components: through the memo where it
has `c`, and otherwise by `compute`, recorded; `c` itself where it
mentions no complete enumerated type. -/
@[inline] def step {es : Array EnumInfo} (q : Cache es) (c : CType)
    (compute : Cache es → ResC es c) : ResC es c :=
  withPtrAddr c (fun u =>
    let fresh : Unit → ResC es c := fun _ =>
      let r := compute q
      if hb : r.1.2.1 then
        have hb' : true = c.hasEnum es := by rw [← r.2.2, hb]
        ⟨(r.1.1, true, r.1.2.2.insert (TypeMemo.key u) c r.1.1 true ⟨r.2.1, hb'⟩), r.2.1, hb'⟩
      else
        have hc : c.hasEnum es = false := by rw [← r.2.2]; simpa using hb
        ⟨(c, false, r.1.2.2.insert (TypeMemo.key u) c c false
          ⟨(CType.eraseEnums_of_hasEnum c hc).symm, hc.symm⟩),
          (CType.eraseEnums_of_hasEnum c hc).symm, hc.symm⟩
    Squash.lift q (fun M =>
      match h : M.m[TypeMemo.key u]? with
      | some e =>
        if hs : TypeMemo.same e.1 c then
          have he := M.ok _ e h
          ⟨(e.2.1, e.2.2, q), by rw [he.1, TypeMemo.same_eq hs], by rw [he.2, TypeMemo.same_eq hs]⟩
        else fresh ()
      | none => fresh ()))
    (fun _ _ => Subsingleton.elim _ _)

mutual
/-- The erasure of `c`, through the memo. -/
def goC (es : Array EnumInfo) (q : Cache es) (c : CType) : ResC es c :=
  match c with
  | .enum id =>
    match h : enumCompat? es id with
    | some k => ⟨(.int k, true, q), by simp [CType.eraseEnums, h], by simp [CType.hasEnum, h]⟩
    | none => ⟨(.enum id, false, q), by simp [CType.eraseEnums, h], by simp [CType.hasEnum, h]⟩
  | .void => ⟨(.void, false, q), rfl, rfl⟩
  | .int k => ⟨(.int k, false, q), rfl, rfl⟩
  | .float k => ⟨(.float k, false, q), rfl, rfl⟩
  | .complex k => ⟨(.complex k, false, q), rfl, rfl⟩
  | .composite id => ⟨(.composite id, false, q), rfl, rfl⟩
  | .nullptr => ⟨(.nullptr, false, q), rfl, rfl⟩
  | x => step q x fun q => goN es q x
termination_by 2 * sizeOf c + 1
/-- The erasure of a node with components, from its components'. -/
def goN (es : Array EnumInfo) (q : Cache es) (c : CType) : ResC es c :=
  match c with
  | .pointer p =>
    let r := goQ es q p
    ⟨(.pointer r.1.1, r.1.2.1, r.1.2.2), by rw [r.2.1]; rfl, by rw [r.2.2]; rfl⟩
  | .array p n =>
    let r := goQ es q p
    ⟨(.array r.1.1 n, r.1.2.1, r.1.2.2), by rw [r.2.1]; rfl, by rw [r.2.2]; rfl⟩
  | .function f =>
    let r := goF es q f
    ⟨(.function r.1.1, r.1.2.1, r.1.2.2), by rw [r.2.1]; rfl, by rw [r.2.2]; rfl⟩
  | .atomic b sz al =>
    let r := goC es q b
    ⟨(.atomic r.1.1 sz al, r.1.2.1, r.1.2.2), by rw [r.2.1]; rfl, by rw [r.2.2]; rfl⟩
  | .enum id => ⟨(CType.eraseEnums es (.enum id), CType.hasEnum es (.enum id), q), rfl, rfl⟩
  | .void => ⟨(.void, false, q), rfl, rfl⟩
  | .int k => ⟨(.int k, false, q), rfl, rfl⟩
  | .float k => ⟨(.float k, false, q), rfl, rfl⟩
  | .complex k => ⟨(.complex k, false, q), rfl, rfl⟩
  | .composite id => ⟨(.composite id, false, q), rfl, rfl⟩
  | .nullptr => ⟨(.nullptr, false, q), rfl, rfl⟩
termination_by 2 * sizeOf c
def goQ (es : Array EnumInfo) (q : Cache es) (x : QualType) :
    ResT es (QualType.eraseEnums es) (QualType.hasEnum es) x :=
  match x with
  | .mk t qs w =>
    let r := goC es q t
    ⟨(.mk r.1.1 qs w, r.1.2.1, r.1.2.2), by rw [r.2.1]; rfl, by rw [r.2.2]; rfl⟩
termination_by 2 * sizeOf x + 1
def goF (es : Array EnumInfo) (q : Cache es) (f : FunType) :
    ResT es (FunType.eraseEnums es) (FunType.hasEnum es) f :=
  match f with
  | .mk r ps v p =>
    let a := goQ es q r
    let b := goL es a.1.2.2 ps
    ⟨(.mk a.1.1 b.1.1 v p, a.1.2.1 || b.1.2.1, b.1.2.2), by rw [a.2.1, b.2.1]; rfl,
      by rw [a.2.2, b.2.2]; rfl⟩
termination_by 2 * sizeOf f + 1
def goL (es : Array EnumInfo) (q : Cache es) (l : List QualType) :
    ResT es (QualType.eraseEnumsList es) (QualType.hasEnumList es) l :=
  match l with
  | [] => ⟨([], false, q), rfl, rfl⟩
  | x :: xs =>
    let a := goQ es q x
    let b := goL es a.1.2.2 xs
    ⟨(a.1.1 :: b.1.1, a.1.2.1 || b.1.2.1, b.1.2.2), by rw [a.2.1, b.2.1]; rfl,
      by rw [a.2.2, b.2.2]; rfl⟩
termination_by 2 * sizeOf l + 1
end

/-- `goQ` without the flag. -/
@[inline] def fQ (es : Array EnumInfo) (q : Cache es) (x : QualType) : Res es (QualType.eraseEnums es) x :=
  let r := goQ es q x
  ⟨(r.1.1, r.1.2.2), r.2.1⟩

/-- `goF` without the flag. -/
@[inline] def fF (es : Array EnumInfo) (q : Cache es) (x : FunType) : Res es (FunType.eraseEnums es) x :=
  let r := goF es q x
  ⟨(r.1.1, r.1.2.2), r.2.1⟩

end EraseEnumsMemo

end LeanCFrontend.Ast
