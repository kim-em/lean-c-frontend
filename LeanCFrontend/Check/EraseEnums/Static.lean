/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Judgements

/-!
# Erasing enumerated types: static initialisers (issue #374)

The writes of a static initialiser that follows its object's type follow
the erased type too, with the same bytes: an enumerated object is written
as its compatible integer type is, and the pointer constants
(`ptrVal`) keep their values.
-/
set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

variable (t : Target) (p : Program)

theorem ptrVal_eraseEnums (ld : Bool) (n : Nat) (x : Expr) :
    ptrVal t p.eraseEnums ld n (x.eraseEnums p.enums) = ptrVal t p ld n x :=
  (lvalAddr_ptrVal_eraseEnums t p ld n).2 x

theorem ptrTruth_eraseEnums (a : Expr) : ptrTruth t p.eraseEnums (a.eraseEnums p.enums) = ptrTruth t p a := by
  simp only [ptrTruth, ptrVal_eraseEnums]

theorem scalarWrites_eraseEnums {T : CType} {pos : Nat} {e : Expr} {ws : List Write}
    (h : scalarWrites t p T pos e = some ws) :
    scalarWrites t p.eraseEnums (T.eraseEnums p.enums) pos (e.eraseEnums p.enums) = some ws := by
  unfold scalarWrites at h ⊢
  by_cases hne : e.ty.ty.erase = T.nonAtomic.erase
  · have hne' : (e.eraseEnums p.enums).ty.ty.erase = (T.eraseEnums p.enums).nonAtomic.erase := by
      simp only [Expr.eraseEnums_ty, QualType.eraseEnums_ty, CType.nonAtomic_eraseEnums, CType.erase_eraseEnums,
        hne]
    simp only [hne, hne', ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
    simp only [CType.nonAtomic_eraseEnums, Expr.eraseEnums_node, ptrVal_eraseEnums, ptrTruth_eraseEnums,
      intKindOf_pe] at h ⊢
    generalize T.nonAtomic = N at h ⊢
    generalize e.node = nd at h ⊢
    have key : ∀ ty : CType, intKindOf p (ty.eraseEnums p.enums) = intKindOf p ty := intKindOf_eraseEnums p
    cases N with
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, he, hc, he'⟩
      · rw [he]
        have hk := key (.enum id); rw [he] at hk
        (repeat' split at h) <;> simp_all [ptrVal_eraseEnums, ptrTruth_eraseEnums]
      · rw [he']
        have hk := key (.enum id); rw [he'] at hk
        (repeat' split at h) <;> simp_all [ptrVal_eraseEnums, ptrTruth_eraseEnums]
    | _ =>
      (repeat' split at h) <;> simp_all [ptrVal_eraseEnums, ptrTruth_eraseEnums, intKindOf]
  · simp [hne] at h

theorem bitFieldInit_eraseEnums {base : Nat} {m : Member} {bf : BitFieldLayout} {x : StaticInit}
    {ws : List Write} (h : bitFieldInit t p base m bf x = some ws) :
    bitFieldInit t p.eraseEnums base (m.eraseEnums p.enums) bf (x.eraseEnums p.enums) = some ws := by
  cases x with
  | zero => simpa [bitFieldInit, StaticInit.eraseEnums] using h
  | scalar e =>
    simp only [bitFieldInit, StaticInit.eraseEnums, Member.eraseEnums_type, Expr.eraseEnums_ty,
      QualType.eraseEnums_ty, CType.erase_eraseEnums, Expr.eraseEnums_node, intKindOf_pe,
      intKindOf_eraseEnums] at h ⊢
    split at h
    · rename_i he
      simp only [he, ↓reduceIte]
      generalize e.node = nd at h ⊢
      (repeat' split at h) <;> simp_all [ptrVal_eraseEnums, ptrTruth_eraseEnums]
    · simp at h
  | _ => simp [bitFieldInit] at h

theorem StaticInit.eraseEnums_array (xs : List StaticInit) :
    (StaticInit.array ⟨xs⟩).eraseEnums es = .array ⟨xs.map (StaticInit.eraseEnums es)⟩ := by
  simp [StaticInit.eraseEnums]
theorem StaticInit.eraseEnums_struct (xs : List StaticInit) :
    (StaticInit.struct ⟨xs⟩).eraseEnums es = .struct ⟨xs.map (StaticInit.eraseEnums es)⟩ := by
  simp [StaticInit.eraseEnums]
@[simp] theorem StaticInit.eraseEnums_union : (StaticInit.union i x).eraseEnums es = .union i (x.eraseEnums es) := by
  simp [StaticInit.eraseEnums]
@[simp] theorem StaticInit.eraseEnums_scalar : (StaticInit.scalar e).eraseEnums es = .scalar (e.eraseEnums es) := by
  simp [StaticInit.eraseEnums]
@[simp] theorem StaticInit.eraseEnums_string : (StaticInit.string u).eraseEnums es = .string u := by
  simp [StaticInit.eraseEnums]
@[simp] theorem StaticInit.eraseEnums_zero : StaticInit.zero.eraseEnums es = .zero := by
  simp [StaticInit.eraseEnums]

mutual
theorem typedWrites_eraseEnums : ∀ (T : CType) (pos : Nat) (x : StaticInit) {ws : List Write},
    typedWrites t p T pos x = some ws →
    typedWrites t p.eraseEnums (T.eraseEnums p.enums) pos (x.eraseEnums p.enums) = some ws
  | _, _, .zero, _, h => by simpa [typedWrites] using h
  | T, pos, .scalar e, _, h => by
    simp only [typedWrites, StaticInit.eraseEnums_scalar] at h ⊢
    exact scalarWrites_eraseEnums t p h
  | T, pos, .string units, _, h => by
    simp only [typedWrites, StaticInit.eraseEnums_string, CType.nonAtomic_eraseEnums, intKindOf_pe] at h ⊢
    generalize T.nonAtomic = N at h ⊢
    cases N with
    | array el n =>
      cases n <;> simp only [CType.eraseEnums_array, QualType.eraseEnums_ty, intKindOf_eraseEnums] at h ⊢
      all_goals exact h
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, he, hc, he'⟩
      · rw [he]; exact h
      · simp at h
    | _ => simp at h
  | T, pos, .array ⟨elems⟩, _, h => by
    simp only [typedWrites, StaticInit.eraseEnums_array, CType.nonAtomic_eraseEnums, sizeOfTy_pe] at h ⊢
    generalize T.nonAtomic = N at h ⊢
    cases N with
    | array el n =>
      cases n <;> simp only [CType.eraseEnums_array, QualType.eraseEnums_ty, sizeOfTy_eraseEnums,
        List.length_map] at h ⊢
      case fixed n =>
        split at h
        · rename_i hl
          simp only [hl, ↓reduceIte]
          split at h
          · rename_i sz hsz
            exact arrayWrites_eraseEnums el.ty sz pos [] elems h
          · simp at h
        · simp at h
      all_goals exact h
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, he, hc, he'⟩
      · rw [he]; exact h
      · simp at h
    | _ => simp at h
  | T, pos, .struct ⟨inits⟩, _, h => by
    simp only [typedWrites, StaticInit.eraseEnums_struct, CType.nonAtomic_eraseEnums] at h ⊢
    generalize T.nonAtomic = N at h ⊢
    cases N with
    | composite c =>
      simp only [CType.eraseEnums_composite, Program.eraseEnums_composites_getElem?] at h ⊢
      split at h
      · rename_i C hC
        simp only [hC, Option.map_some, Composite.eraseEnums_isUnion, Composite.eraseEnums_complete,
          Composite.eraseEnums_members, Array.size_map, List.length_map]
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          simpa [Array.toList_map] using structWrites_eraseEnums pos [] C.members.toList inits h
        · simp at h
      · simp at h
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, he, hc, he'⟩
      · rw [he]; exact h
      · simp at h
    | _ => simp at h
  | T, pos, .union i init, _, h => by
    simp only [typedWrites, StaticInit.eraseEnums_union, CType.nonAtomic_eraseEnums] at h ⊢
    generalize T.nonAtomic = N at h ⊢
    cases N with
    | composite c =>
      simp only [CType.eraseEnums_composite, Program.eraseEnums_composites_getElem?] at h ⊢
      split at h
      · rename_i C hC
        simp only [hC, Option.map_some, Composite.eraseEnums_isUnion, Composite.eraseEnums_complete,
          Composite.eraseEnums_members, Array.getElem?_map]
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          split at h
          · rename_i m hm
            simp only [hm, Option.map_some, Member.eraseEnums_bitField, Member.eraseEnums_type,
              Member.eraseEnums_offset, QualType.eraseEnums_ty]
            split at h
            · rename_i bf hbf
              exact bitFieldInit_eraseEnums t p h
            · rename_i hbf
              exact typedWrites_eraseEnums m.type.ty (pos + m.offset) init h
          · simp at h
        · simp at h
      · simp at h
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, he, hc, he'⟩
      · rw [he]; exact h
      · simp at h
    | _ => simp at h
theorem arrayWrites_eraseEnums : ∀ (el : CType) (sz pos : Nat) (acc : List Write) (xs : List StaticInit)
    {ws : List Write}, arrayWrites t p el sz pos acc xs = some ws →
    arrayWrites t p.eraseEnums (el.eraseEnums p.enums) sz pos acc (xs.map (StaticInit.eraseEnums p.enums)) = some ws
  | _, _, _, _, [], _, h => by simpa [arrayWrites] using h
  | el, sz, pos, acc, x :: xs, _, h => by
    simp only [arrayWrites, List.map_cons] at h ⊢
    split at h
    · rename_i w hw
      rw [typedWrites_eraseEnums el pos x hw]
      exact arrayWrites_eraseEnums el sz (pos + sz) (w ++ acc) xs h
    · simp at h
theorem structWrites_eraseEnums : ∀ (base : Nat) (acc : List Write) (ms : List Member) (xs : List StaticInit)
    {ws : List Write}, structWrites t p base acc ms xs = some ws →
    structWrites t p.eraseEnums base acc (ms.map (Member.eraseEnums p.enums))
      (xs.map (StaticInit.eraseEnums p.enums)) = some ws
  | _, _, [], [], _, h => by simpa [structWrites] using h
  | base, acc, m :: ms, x :: xs, _, h => by
    simp only [structWrites, List.map_cons, Member.eraseEnums_bitField, Member.eraseEnums_type,
      Member.eraseEnums_offset, QualType.eraseEnums_ty] at h ⊢
    cases hbf : m.bitField with
    | some bf =>
      simp only [hbf] at h ⊢
      split at h
      · rename_i w hw
        rw [bitFieldInit_eraseEnums t p hw]
        exact structWrites_eraseEnums base (w ++ acc) ms xs h
      · simp at h
    | none =>
      simp only [hbf] at h ⊢
      split at h
      · rename_i w hw
        rw [typedWrites_eraseEnums m.type.ty (base + m.offset) x hw]
        exact structWrites_eraseEnums base (w ++ acc) ms xs h
      · simp at h
  | _, _, [], _ :: _, _, h => by simp [structWrites] at h
  | _, _, _ :: _, [], _, h => by simp [structWrites] at h
end

theorem typedContents_eraseEnums {T : CType} {x : StaticInit} {c : List (Nat × Cell)}
    (h : typedContents t p T x = some c) :
    typedContents t p.eraseEnums (T.eraseEnums p.enums) (x.eraseEnums p.enums) = some c := by
  unfold typedContents at h ⊢
  split at h
  · rename_i ws n hw hn
    rw [typedWrites_eraseEnums t p T 0 x hw, sizeOfTy_pe, sizeOfTy_eraseEnums, hn]
    exact h
  · simp at h

@[simp] theorem GlobalInit.eraseEnums_flat (gi : GlobalInit) : (gi.eraseEnums es).flat = gi.flat := rfl
@[simp] theorem GlobalInit.eraseEnums_typed (gi : GlobalInit) : (gi.eraseEnums es).typed = gi.typed.eraseEnums es := rfl
@[simp] theorem GlobalInit.eraseEnums_flexCount (gi : GlobalInit) :
    (gi.eraseEnums es).flexCount = gi.flexCount := rfl

theorem InitAgrees.eraseEnums {T : QualType} {gi : GlobalInit} (h : InitAgrees t p T gi) :
    InitAgrees t p.eraseEnums (T.eraseEnums p.enums) (gi.eraseEnums p.enums) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h4
  have hc' := typedContents_eraseEnums t p hc
  unfold InitAgrees
  simp only [GlobalInit.eraseEnums_flat, GlobalInit.eraseEnums_typed, QualType.eraseEnums_ty] at hc' ⊢
  exact ⟨h1, h2, by rw [sizeOfTy_pe, sizeOfTy_eraseEnums, h3], by simp [hc'], by rw [hc', ← hc, h5]⟩

theorem flexMember?_eraseEnums : ∀ T : CType,
    flexMember? p.eraseEnums (T.eraseEnums p.enums) =
      (flexMember? p T).map fun oe => (oe.1, oe.2.eraseEnums p.enums)
  | .composite c => by
    simp only [CType.eraseEnums_composite, flexMember?, Program.eraseEnums_composites_getElem?]
    cases hC : p.composites[c]? with
    | none => rfl
    | some C =>
      simp only [Option.map_some, Composite.eraseEnums_isUnion, Composite.eraseEnums_complete,
        Composite.eraseEnums_hasFlexibleArray, Composite.eraseEnums_members, Array.back?_map]
      split
      · cases C.members.back? with
        | none => rfl
        | some m =>
          simp only [Option.map_some, Member.eraseEnums_bitField, Member.eraseEnums_type,
            QualType.eraseEnums_ty, Member.eraseEnums_offset]
          cases m.bitField with
          | some _ => rfl
          | none =>
            generalize m.type.ty = M
            cases M with
            | array e n => cases n <;> rfl
            | enum id =>
              rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, _, _, he⟩ <;>
                simp [he]
            | _ => rfl
      · rfl
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨en, _, _, he⟩ <;>
      simp [he, flexMember?]
  | .void | .int _ | .float _ | .complex _ | .nullptr | .pointer _ | .array _ _ | .function _
  | .atomic _ _ _ => by simp [flexMember?]

theorem FlexInitAgrees.eraseEnums {T : QualType} {gi : GlobalInit} (h : FlexInitAgrees t p T gi) :
    FlexInitAgrees t p.eraseEnums (T.eraseEnums p.enums) (gi.eraseEnums p.enums) := by
  unfold FlexInitAgrees at h ⊢
  simp only [QualType.eraseEnums_ty, flexMember?_eraseEnums, GlobalInit.eraseEnums_typed,
    GlobalInit.eraseEnums_flat, GlobalInit.eraseEnums_flexCount]
  split at h
  · rename_i off e inits hf hg
    rw [hf, hg, StaticInit.eraseEnums_struct]
    simp only [Option.map_some, ← List.map_reverse]
    split at h
    · rename_i last rest hr
      rw [hr, List.map_cons]
      obtain ⟨hl, h2⟩ := h
      refine ⟨?_, ?_⟩
      · rcases last with _ | ⟨⟨xs⟩⟩ | _ | ⟨⟨xs⟩⟩ | _ | _ <;>
          simp_all [StaticInit.eraseEnums_array, StaticInit.eraseEnums_struct]
      · have hs : sizeOfTy t p.eraseEnums (T.ty.eraseEnums p.enums) = sizeOfTy t p T.ty := by
          rw [sizeOfTy_pe, sizeOfTy_eraseEnums]
        have he : sizeOfTy t p.eraseEnums (e.eraseEnums p.enums).ty = sizeOfTy t p e.ty := by
          rw [QualType.eraseEnums_ty, sizeOfTy_pe, sizeOfTy_eraseEnums]
        rw [hs, he]
        split at h2
        · rename_i n es ws fs hn hes hws hfs
          have hws' := typedWrites_eraseEnums t p T.ty 0 _ hws
          have hfs' := typedWrites_eraseEnums t p _ off last hfs
          simp only [StaticInit.eraseEnums_struct, List.map_append, List.map_reverse, List.map_cons,
            List.map_nil, StaticInit.eraseEnums_zero] at hws'
          simp only [CType.eraseEnums_array] at hfs'
          rw [hn, hes, hws', hfs']
          exact h2
        · exact h2.elim
    · exact h.elim
  · exact h.elim

theorem GlobalInitAgrees.eraseEnums {T : QualType} {gi : GlobalInit} (h : GlobalInitAgrees t p T gi) :
    GlobalInitAgrees t p.eraseEnums (T.eraseEnums p.enums) (gi.eraseEnums p.enums) := by
  unfold GlobalInitAgrees at h ⊢
  rw [GlobalInit.eraseEnums_flexCount]
  split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte]
  · exact InitAgrees.eraseEnums t p h
  · exact FlexInitAgrees.eraseEnums t p h

mutual
theorem scalarExprs_eraseEnums : ∀ (x : StaticInit) (acc : List Expr),
    scalarExprs (acc.map (Expr.eraseEnums p.enums)) (x.eraseEnums p.enums) =
      (scalarExprs acc x).map (Expr.eraseEnums p.enums)
  | .scalar e, acc => by simp [scalarExprs]
  | .array ⟨xs⟩, acc => by
    rw [StaticInit.eraseEnums_array]; simp only [scalarExprs]; exact scalarExprsList_eraseEnums xs acc
  | .struct ⟨xs⟩, acc => by
    rw [StaticInit.eraseEnums_struct]; simp only [scalarExprs]; exact scalarExprsList_eraseEnums xs acc
  | .union _ x, acc => by
    simp only [StaticInit.eraseEnums_union, scalarExprs]; exact scalarExprs_eraseEnums x acc
  | .string _, acc => by simp [scalarExprs]
  | .zero, acc => by simp [scalarExprs]
theorem scalarExprsList_eraseEnums : ∀ (xs : List StaticInit) (acc : List Expr),
    scalarExprsList (acc.map (Expr.eraseEnums p.enums)) (xs.map (StaticInit.eraseEnums p.enums)) =
      (scalarExprsList acc xs).map (Expr.eraseEnums p.enums)
  | [], acc => by simp [scalarExprsList]
  | x :: xs, acc => by
    simp only [List.map_cons, scalarExprsList]
    rw [scalarExprs_eraseEnums x acc]; exact scalarExprsList_eraseEnums xs _
end

section fields
variable {es : Array EnumInfo}
@[simp] theorem GlobalVar.eraseEnums_name (g : GlobalVar) : (g.eraseEnums es).name = g.name := rfl
@[simp] theorem GlobalVar.eraseEnums_linkage (g : GlobalVar) : (g.eraseEnums es).linkage = g.linkage := rfl
@[simp] theorem GlobalVar.eraseEnums_status (g : GlobalVar) : (g.eraseEnums es).status = g.status := rfl
@[simp] theorem GlobalVar.eraseEnums_tlsModel (g : GlobalVar) : (g.eraseEnums es).tlsModel = g.tlsModel := rfl
@[simp] theorem GlobalVar.eraseEnums_attrs (g : GlobalVar) : (g.eraseEnums es).attrs = g.attrs := rfl
@[simp] theorem GlobalVar.eraseEnums_common (g : GlobalVar) : (g.eraseEnums es).common = g.common := rfl
@[simp] theorem GlobalVar.eraseEnums_nocommon (g : GlobalVar) : (g.eraseEnums es).nocommon = g.nocommon := rfl
@[simp] theorem GlobalVar.eraseEnums_labelOwner (g : GlobalVar) :
    (g.eraseEnums es).labelOwner = g.labelOwner := rfl
@[simp] theorem GlobalVar.eraseEnums_init (g : GlobalVar) :
    (g.eraseEnums es).init = g.init.map (GlobalInit.eraseEnums es) := rfl
@[simp] theorem FunctionDecl.eraseEnums_name (f : FunctionDecl) : (f.eraseEnums es).name = f.name := rfl
@[simp] theorem FunctionDecl.eraseEnums_symbol (f : FunctionDecl) : (f.eraseEnums es).symbol = f.symbol := rfl
@[simp] theorem FunctionDecl.eraseEnums_definition (f : FunctionDecl) :
    (f.eraseEnums es).definition = f.definition := rfl
@[simp] theorem FunctionDecl.eraseEnums_attrs (f : FunctionDecl) : (f.eraseEnums es).attrs = f.attrs := rfl
@[simp] theorem FunctionDecl.eraseEnums_body (f : FunctionDecl) :
    (f.eraseEnums es).body = f.body.map (FunctionBody.eraseEnums es) := rfl
@[simp] theorem FunctionBody.eraseEnums_params (b : FunctionBody) :
    (b.eraseEnums es).params = b.params.map (Param.eraseEnums es) := rfl
@[simp] theorem FunctionBody.eraseEnums_locals (b : FunctionBody) :
    (b.eraseEnums es).locals = b.locals.map (LocalVar.eraseEnums es) := rfl
@[simp] theorem FunctionBody.eraseEnums_knr (b : FunctionBody) : (b.eraseEnums es).knr = b.knr := rfl
@[simp] theorem FunctionBody.eraseEnums_body (b : FunctionBody) : (b.eraseEnums es).body = b.body.eraseEnums es := rfl
@[simp] theorem Param.eraseEnums_var (pa : Param) : (pa.eraseEnums es).var = pa.var.eraseEnums es := rfl
@[simp] theorem Param.eraseEnums_incoming (pa : Param) :
    (pa.eraseEnums es).incoming = pa.incoming.eraseEnums es := rfl
@[simp] theorem Param.eraseEnums_outerBound (pa : Param) : (pa.eraseEnums es).outerBound = pa.outerBound := rfl
end fields

theorem threadLocalSymbols_pe : threadLocalSymbols p.eraseEnums = threadLocalSymbols p := by
  simp [threadLocalSymbols, Array.toList_map, List.filter_map, Function.comp_def]

theorem weakUndefinedSymbols_pe : weakUndefinedSymbols p.eraseEnums = weakUndefinedSymbols p := by
  simp [weakUndefinedSymbols, Array.toList_map, List.filter_map, Function.comp_def]

theorem scalarAddrsOK_eraseEnums (tls weak : String → Bool) (e : Expr) :
    scalarAddrsOK t p.eraseEnums tls weak (e.eraseEnums p.enums) = scalarAddrsOK t p tls weak e := by
  unfold scalarAddrsOK
  rw [namesGlobalE_eraseEnums, Expr.eraseEnums_node]
  congr 1
  generalize e.node = nd
  cases nd
  case conv k a fc fe _ => cases k <;> simp [ptrVal_eraseEnums]
  all_goals rfl

theorem staticLabelsOK_eraseEnums (g : GlobalVar) (e : Expr) :
    staticLabelsOK p.eraseEnums (g.eraseEnums p.enums) (e.eraseEnums p.enums) = staticLabelsOK p g e := by
  simp only [staticLabelsOK, takesLabelE_eraseEnums, funHasLabel_pe, GlobalVar.eraseEnums_linkage,
    GlobalVar.eraseEnums_labelOwner]

theorem Env.global_eraseEnums : (Env.global t p).eraseEnums = Env.global t p.eraseEnums := rfl

theorem addrNotThreadLocal_pe (it : DataItem) : addrNotThreadLocal p.eraseEnums it ↔ addrNotThreadLocal p it := by
  cases it <;> simp [addrNotThreadLocal, threadLocalSymbols_pe]

theorem GlobalWT.eraseEnums {g : GlobalVar} (h : GlobalWT t p g) (H : EnumsErasable p) :
    GlobalWT t p.eraseEnums (g.eraseEnums p.enums) where
  type := by rw [GlobalVar.eraseEnums_type, QualType.eraseEnums_ty, tyOK_pe, tyOK_eraseEnums H]; exact h.type
  initIsDef := by simpa using h.initIsDef
  complete := by simpa [isCompleteObj_pe] using h.complete
  init := by
    intro gi' hgi'
    simp only [GlobalVar.eraseEnums_init, Option.map_eq_some_iff] at hgi'
    obtain ⟨gi, hgi, rfl⟩ := hgi'
    obtain ⟨h1, h2⟩ := h.init gi hgi
    refine ⟨by simpa using GlobalInitAgrees.eraseEnums t p h1, ?_⟩
    intro e he
    have := scalarExprs_eraseEnums p gi.typed []
    simp only [List.map_nil] at this
    rw [GlobalInit.eraseEnums_typed, this, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact ExprWT.eraseEnums (Γ := Env.global t p) (h2 e₀ he₀) H
  noThreadLocalAddr := by
    intro gi' hgi' it hit
    simp only [GlobalVar.eraseEnums_init, Option.map_eq_some_iff] at hgi'
    obtain ⟨gi, hgi, rfl⟩ := hgi'
    exact (addrNotThreadLocal_pe p it).2 (h.noThreadLocalAddr gi hgi it hit)
  scalarAddrs := by
    intro gi' hgi' e he
    simp only [GlobalVar.eraseEnums_init, Option.map_eq_some_iff] at hgi'
    obtain ⟨gi, hgi, rfl⟩ := hgi'
    have := scalarExprs_eraseEnums p gi.typed []
    simp only [List.map_nil] at this
    rw [GlobalInit.eraseEnums_typed, this, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [threadLocalSymbols_pe, weakUndefinedSymbols_pe, scalarAddrsOK_eraseEnums, staticLabelsOK_eraseEnums]
    exact h.scalarAddrs gi hgi e₀ he₀
  tlsModel := by simpa using h.tlsModel
  common := by simpa using h.common
  nocommon := by simpa using h.nocommon
  notVM := by simpa using h.notVM
