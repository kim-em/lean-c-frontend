/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.WellTyped
import LeanCFrontend.Ast.EraseEnums

/-!
# Erasing enumerated types: types (issue #374)

The functions of `WellTyped` on types, on a type and its erasure
(`CType.eraseEnums`), and in a program and its erasure
(`Program.eraseEnums`). Those that read only the type tables of the
program read the same values in both programs (the enum table is kept,
and the composite table keeps every size, alignment and completeness),
so most lemmas here are of one of two shapes: a function of the program
is the same in the erased program (`f p.eraseEnums = f p`), and a
function of a type gives the same value, or the erased value, on the
erased type (`f (ty.eraseEnums es) = f ty`, or its erasure).
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-- The hypothesis of `WellTyped.eraseEnums` on the enum table: the
compatible type of each complete enumerated type is a well-formed integer
kind (`IntKind.wf`, which `tyOK` asks of `.int k` but not of `.enum id`).
(An enumerated type whose compatible type is `_Bool` is not erased,
`enumCompat?`, because `IntPtrFromOK` tells `_Bool` apart from every other
integer type: an `x += p` on a `_Bool` converts with `toBool`, on any other
integer type with `pointerToInt`, which an enumerated type takes whatever
its underlying type.) -/
def EnumsErasable (p : Program) : Prop :=
  ∀ e ∈ p.enums.toList, e.complete = true → e.compatible.wf = true

instance : Decidable (EnumsErasable p) := by unfold EnumsErasable; infer_instance

section
variable {es : Array EnumInfo}

@[simp] theorem CType.eraseEnums_void : CType.void.eraseEnums es = .void := rfl
@[simp] theorem CType.eraseEnums_int (k : IntKind) : (CType.int k).eraseEnums es = .int k := rfl
@[simp] theorem CType.eraseEnums_float (k : FloatKind) : (CType.float k).eraseEnums es = .float k := rfl
@[simp] theorem CType.eraseEnums_complex (k : FloatKind) : (CType.complex k).eraseEnums es = .complex k := rfl
@[simp] theorem CType.eraseEnums_composite (c : CompositeId) :
    (CType.composite c).eraseEnums es = .composite c := rfl
@[simp] theorem CType.eraseEnums_nullptr : CType.nullptr.eraseEnums es = .nullptr := rfl
@[simp] theorem CType.eraseEnums_pointer (q : QualType) :
    (CType.pointer q).eraseEnums es = .pointer (q.eraseEnums es) := rfl
@[simp] theorem CType.eraseEnums_array (q : QualType) (n : ArrayLen) :
    (CType.array q n).eraseEnums es = .array (q.eraseEnums es) n := rfl
@[simp] theorem CType.eraseEnums_function (f : FunType) :
    (CType.function f).eraseEnums es = .function (f.eraseEnums es) := rfl
@[simp] theorem CType.eraseEnums_atomic (b : CType) (sz al : Nat) :
    (CType.atomic b sz al).eraseEnums es = .atomic (b.eraseEnums es) sz al := rfl

theorem enumCompat?_eq_some {id : EnumId} {k : IntKind} :
    enumCompat? es id = some k ↔
      ∃ e, es[id]? = some e ∧ e.complete = true ∧ e.compatible ≠ .bool ∧ e.compatible = k := by
  unfold enumCompat?
  cases h : es[id]? with
  | none => simp
  | some e =>
    by_cases hc : e.complete = true <;> by_cases hb : e.compatible = .bool <;> simp [hc, hb] <;> simp_all

/-! ### Projections and lists -/

@[simp] theorem QualType.eraseEnums_ty (q : QualType) : (q.eraseEnums es).ty = q.ty.eraseEnums es := by
  cases q; rfl
@[simp] theorem QualType.eraseEnums_quals (q : QualType) : (q.eraseEnums es).quals = q.quals := by
  cases q; rfl
@[simp] theorem QualType.eraseEnums_written (q : QualType) :
    (q.eraseEnums es).written = q.written := by
  cases q; rfl
@[simp] theorem QualType.eraseEnums_mk (t : CType) (q : Quals) (w : Option String) :
    (QualType.mk t q w).eraseEnums es = .mk (t.eraseEnums es) q w := rfl

@[simp] theorem QualType.eraseEnumsList_eq (l : List QualType) :
    QualType.eraseEnumsList es l = l.map (QualType.eraseEnums es) := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [QualType.eraseEnumsList, ih]

@[simp] theorem FunType.eraseEnums_ret (f : FunType) : (f.eraseEnums es).ret = f.ret.eraseEnums es := by
  cases f; rfl
@[simp] theorem FunType.eraseEnums_params (f : FunType) :
    (f.eraseEnums es).params = f.params.map (QualType.eraseEnums es) := by
  cases f; simp [FunType.eraseEnums, FunType.params]
@[simp] theorem FunType.eraseEnums_variadic (f : FunType) : (f.eraseEnums es).variadic = f.variadic := by
  cases f; rfl
@[simp] theorem FunType.eraseEnums_prototyped (f : FunType) :
    (f.eraseEnums es).prototyped = f.prototyped := by
  cases f; rfl
@[simp] theorem FunType.eraseEnums_mk (r : QualType) (ps : List QualType) (v p : Bool) :
    (FunType.mk r ps v p).eraseEnums es = .mk (r.eraseEnums es) (ps.map (QualType.eraseEnums es)) v p := by
  simp [FunType.eraseEnums]

/-! ### The shape of an erased type

Erasure changes only enumerated types, into integer types: every other
constructor is kept, so a test of the constructor of a type other than
`int` and `enum` gives the same answer on the erasure. -/

theorem CType.eraseEnums_enum (id : EnumId) :
    (CType.enum id).eraseEnums es = match enumCompat? es id with
      | some k => .int k
      | none => .enum id := rfl

theorem CType.eraseEnums_eq_int {ty : CType} {k : IntKind} :
    ty.eraseEnums es = .int k ↔ ty = .int k ∨ ∃ id, ty = .enum id ∧ enumCompat? es id = some k := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp

@[simp] theorem CType.eraseEnums_eq_void {ty : CType} : ty.eraseEnums es = .void ↔ ty = .void := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
@[simp] theorem CType.eraseEnums_eq_float {ty : CType} {k : FloatKind} :
    ty.eraseEnums es = .float k ↔ ty = .float k := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
@[simp] theorem CType.eraseEnums_eq_complex {ty : CType} {k : FloatKind} :
    ty.eraseEnums es = .complex k ↔ ty = .complex k := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
@[simp] theorem CType.eraseEnums_eq_nullptr {ty : CType} : ty.eraseEnums es = .nullptr ↔ ty = .nullptr := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
@[simp] theorem CType.eraseEnums_eq_composite {ty : CType} {c : CompositeId} :
    ty.eraseEnums es = .composite c ↔ ty = .composite c := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
theorem CType.eraseEnums_eq_pointer {ty : CType} {q : QualType} :
    ty.eraseEnums es = .pointer q ↔ ∃ q', ty = .pointer q' ∧ q'.eraseEnums es = q := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
theorem CType.eraseEnums_eq_array {ty : CType} {q : QualType} {n : ArrayLen} :
    ty.eraseEnums es = .array q n ↔ ∃ q', ty = .array q' n ∧ q'.eraseEnums es = q := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | array q' n' =>
    simp only [CType.eraseEnums_array, CType.array.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨q', ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨q'', ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | _ => simp
theorem CType.eraseEnums_eq_function {ty : CType} {f : FunType} :
    ty.eraseEnums es = .function f ↔ ∃ f', ty = .function f' ∧ f'.eraseEnums es = f := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | _ => simp
theorem CType.eraseEnums_eq_atomic {ty : CType} {b : CType} {sz al : Nat} :
    ty.eraseEnums es = .atomic b sz al ↔ ∃ b', ty = .atomic b' sz al ∧ b'.eraseEnums es = b := by
  cases ty with
  | enum id => cases h : enumCompat? es id <;> simp [CType.eraseEnums_enum, h]
  | atomic b' sz' al' =>
    simp only [CType.eraseEnums_atomic, CType.atomic.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨b', ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨b'', ⟨rfl, rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | _ => simp

end

/-! ### The erased program's tables -/

section
variable (p : Program)

@[simp] theorem Program.eraseEnums_enums : p.eraseEnums.enums = p.enums := rfl
@[simp] theorem Program.eraseEnums_target : p.eraseEnums.target = p.target := rfl
@[simp] theorem Program.eraseEnums_strings : p.eraseEnums.strings = p.strings := rfl
@[simp] theorem Program.eraseEnums_builtins : p.eraseEnums.builtins = p.builtins := rfl
@[simp] theorem Program.eraseEnums_fileAsms : p.eraseEnums.fileAsms = p.fileAsms := rfl
@[simp] theorem Program.eraseEnums_composites :
    p.eraseEnums.composites = p.composites.map (Composite.eraseEnums p.enums) := rfl
@[simp] theorem Program.eraseEnums_globals :
    p.eraseEnums.globals = p.globals.map (GlobalVar.eraseEnums p.enums) := rfl
@[simp] theorem Program.eraseEnums_functions :
    p.eraseEnums.functions = p.functions.map (FunctionDecl.eraseEnums p.enums) := rfl
@[simp] theorem Program.eraseEnums_sharedGlobals :
    p.eraseEnums.sharedGlobals = p.sharedGlobals.map (GlobalVar.eraseEnums p.enums) := rfl
@[simp] theorem Program.eraseEnums_sharedFunctions :
    p.eraseEnums.sharedFunctions = p.sharedFunctions.map (FunctionDecl.eraseEnums p.enums) := rfl
@[simp] theorem Program.eraseEnums_typedefs :
    p.eraseEnums.typedefs = p.typedefs.map fun (n, q) => (n, q.eraseEnums p.enums) := rfl

end

section
variable {es : Array EnumInfo}

@[simp] theorem Composite.eraseEnums_members (c : Composite) :
    (c.eraseEnums es).members = c.members.map (Member.eraseEnums es) := rfl
@[simp] theorem Composite.eraseEnums_size (c : Composite) : (c.eraseEnums es).size = c.size := rfl
@[simp] theorem Composite.eraseEnums_align (c : Composite) : (c.eraseEnums es).align = c.align := rfl
@[simp] theorem Composite.eraseEnums_complete (c : Composite) :
    (c.eraseEnums es).complete = c.complete := rfl
@[simp] theorem Composite.eraseEnums_isUnion (c : Composite) : (c.eraseEnums es).isUnion = c.isUnion := rfl
@[simp] theorem Composite.eraseEnums_hasFlexibleArray (c : Composite) :
    (c.eraseEnums es).hasFlexibleArray = c.hasFlexibleArray := rfl
@[simp] theorem Composite.eraseEnums_transparentUnion (c : Composite) :
    (c.eraseEnums es).transparentUnion = c.transparentUnion := rfl
@[simp] theorem Member.eraseEnums_type (m : Member) : (m.eraseEnums es).type = m.type.eraseEnums es := rfl
@[simp] theorem Member.eraseEnums_name (m : Member) : (m.eraseEnums es).name = m.name := rfl
@[simp] theorem Member.eraseEnums_offset (m : Member) : (m.eraseEnums es).offset = m.offset := rfl
@[simp] theorem Member.eraseEnums_bitField (m : Member) : (m.eraseEnums es).bitField = m.bitField := rfl
@[simp] theorem Member.eraseEnums_align (m : Member) : (m.eraseEnums es).align = m.align := rfl
@[simp] theorem Member.designates_eraseEnums (m : Member) : (m.eraseEnums es).designates = m.designates := rfl
@[simp] theorem LocalVar.eraseEnums_type (v : LocalVar) : (v.eraseEnums es).type = v.type.eraseEnums es := rfl
@[simp] theorem LocalVar.eraseEnums_name (v : LocalVar) : (v.eraseEnums es).name = v.name := rfl
@[simp] theorem LocalVar.eraseEnums_align (v : LocalVar) : (v.eraseEnums es).align = v.align := rfl
@[simp] theorem LocalVar.eraseEnums_asmRegister (v : LocalVar) :
    (v.eraseEnums es).asmRegister = v.asmRegister := rfl
@[simp] theorem LocalVar.eraseEnums_explicitAlign (v : LocalVar) :
    (v.eraseEnums es).explicitAlign = v.explicitAlign := rfl
@[simp] theorem LocalVar.eraseEnums_notRegisterable (v : LocalVar) :
    (v.eraseEnums es).notRegisterable = v.notRegisterable := rfl

end

/-! ### Functions of the type tables, in the erased program -/

section
variable (t : Target) (p : Program)

theorem intKindOf_pe : intKindOf p.eraseEnums = intKindOf p := rfl
theorem isIntegerTy_pe : isIntegerTy p.eraseEnums = isIntegerTy p := rfl
theorem isRealTy_pe : isRealTy t p.eraseEnums = isRealTy t p := rfl
theorem isArithTy_pe : isArithTy t p.eraseEnums = isArithTy t p := rfl
theorem isScalarTy_pe : isScalarTy t p.eraseEnums = isScalarTy t p := rfl
theorem arithKindOf_pe : arithKindOf t p.eraseEnums = arithKindOf t p := rfl
theorem commonReal_pe : commonReal t p.eraseEnums = commonReal t p := rfl
theorem defaultPromote_pe : defaultPromote t p.eraseEnums = defaultPromote t p := rfl

theorem alignOfTy_pe : ∀ ty, alignOfTy t p.eraseEnums ty = alignOfTy t p ty
  | .void | .function _ | .int _ | .enum _ | .float _ | .complex _ | .pointer _ | .nullptr
  | .array _ .incomplete | .array _ .unspecified | .atomic .. => by simp only [alignOfTy] <;> rfl
  | .array (.mk e _ _) (.fixed _) => by simp only [alignOfTy]; exact alignOfTy_pe e
  | .array (.mk e _ _) (.variable _) => by simp only [alignOfTy]; exact alignOfTy_pe e
  | .composite id => by
    simp only [alignOfTy, Program.eraseEnums_composites, Array.getElem?_map]
    cases p.composites[id]? <;> simp <;> rfl

theorem sizeOfTy_pe : ∀ ty, sizeOfTy t p.eraseEnums ty = sizeOfTy t p ty
  | .void | .function _ | .int _ | .enum _ | .float _ | .complex _ | .pointer _ | .nullptr
  | .array _ .incomplete | .array _ .unspecified | .array _ (.variable _) => by simp only [sizeOfTy] <;> rfl
  | .array (.mk e _ _) (.fixed _) => by simp only [sizeOfTy]; rw [sizeOfTy_pe e]
  | .composite id => by
    simp only [sizeOfTy, Program.eraseEnums_composites, Array.getElem?_map]
    cases p.composites[id]? <;> simp <;> rfl
  | .atomic b sz al => by simp only [sizeOfTy]; rw [sizeOfTy_pe b, alignOfTy_pe]

theorem atomicTyOK_pe : atomicTyOK t p.eraseEnums = atomicTyOK t p := by
  funext b sz al; simp only [atomicTyOK, sizeOfTy_pe]

theorem isCompleteObj_pe : isCompleteObj t p.eraseEnums = isCompleteObj t p := by
  funext ty; simp only [isCompleteObj, sizeOfTy_pe]

theorem sizeofValue_pe : sizeofValue t p.eraseEnums = sizeofValue t p := by
  funext ty; cases ty <;> simp only [sizeofValue, sizeOfTy_pe]

theorem alignofValue_objAlign_pe : ∀ q, alignofValue.objAlign t p.eraseEnums q = alignofValue.objAlign t p q
  | .mk (.array el n) q _ => by
    simp only [alignofValue.objAlign]; cases n <;> simp only [alignofValue_objAlign_pe el]
  | .mk .void _ _ | .mk (.function _) _ _ | .mk (.int _) _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _
  | .mk (.complex _) _ _ | .mk (.pointer _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => by simp only [alignofValue.objAlign, alignOfTy_pe]

theorem alignofValue_pe : alignofValue t p.eraseEnums = alignofValue t p := by
  funext q
  rcases q with ⟨ty, q, w⟩
  cases ty <;> simp only [alignofValue, alignofValue_objAlign_pe]

theorem ptrElemSize_pe : ptrElemSize t p.eraseEnums = ptrElemSize t p := by
  funext ty
  cases ty with
  | pointer q => simp only [ptrElemSize]; split <;> simp only [sizeOfTy_pe]
  | _ => rfl

mutual
theorem tyOK_pe : ∀ ty, tyOK t p.eraseEnums ty = tyOK t p ty
  | .int _ | .enum _ | .void | .float _ | .complex _ | .nullptr => rfl
  | .composite id => by simp [tyOK]
  | .pointer q => by simp only [tyOK]; exact qtyOK_pe q
  | .array q _ => by simp only [tyOK]; exact qtyOK_pe q
  | .function f => by simp only [tyOK]; exact funTyOK_pe f
  | .atomic b sz al => by simp only [tyOK, tyOK_pe b, atomicTyOK_pe]
theorem qtyOK_pe : ∀ q, qtyOK t p.eraseEnums q = qtyOK t p q
  | .mk ty _ _ => by simp only [qtyOK]; exact tyOK_pe ty
theorem funTyOK_pe : ∀ f, funTyOK t p.eraseEnums f = funTyOK t p f
  | .mk r ps _ _ => by simp only [funTyOK, qtyOK_pe r, qtysOK_pe ps]
theorem qtysOK_pe : ∀ qs, qtysOK t p.eraseEnums qs = qtysOK t p qs
  | [] => rfl
  | q :: qs => by simp only [qtysOK, qtyOK_pe q, qtysOK_pe qs]
end

theorem knrPromote_pe : knrPromote t p.eraseEnums = knrPromote t p := by
  funext ty; simp only [knrPromote, defaultPromote_pe, intKindOf_pe, sizeOfTy_pe, alignOfTy_pe]

theorem isDefaultPromoted_pe : isDefaultPromoted t p.eraseEnums = isDefaultPromoted t p := rfl

theorem SelfPromoting_pe (ty : CType) : SelfPromoting t p.eraseEnums ty ↔ SelfPromoting t p ty := Iff.rfl

end

/-! ### Functions of types, on the erased type -/

section
variable {es : Array EnumInfo}

/-- Case analysis on the erasure of an enumerated type. -/
theorem CType.eraseEnums_enum_cases (id : EnumId) :
    (enumCompat? es id = none ∧ (CType.enum id).eraseEnums es = .enum id) ∨
    ∃ e, es[id]? = some e ∧ e.complete = true ∧ (CType.enum id).eraseEnums es = .int e.compatible := by
  cases h : enumCompat? es id with
  | none => exact .inl ⟨rfl, by simp [CType.eraseEnums_enum, h]⟩
  | some k =>
    obtain ⟨e, he, hc, _, rfl⟩ := enumCompat?_eq_some.1 h
    exact .inr ⟨e, he, hc, by simp [CType.eraseEnums_enum, h]⟩

mutual
theorem CType.erase_eraseEnums : ∀ ty : CType, (ty.eraseEnums es).erase = ty.erase.eraseEnums es
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, CType.erase]
  | .pointer q => by simp [CType.erase, QualType.erase_eraseEnums q]
  | .array q n => by simp [CType.erase, QualType.erase_eraseEnums q]
  | .function f => by simp [CType.erase, FunType.erase_eraseEnums f]
  | .atomic b sz al => by simp [CType.erase, CType.erase_eraseEnums b]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr => by simp [CType.erase]
theorem QualType.erase_eraseEnums : ∀ q : QualType, (q.eraseEnums es).erase = q.erase.eraseEnums es
  | .mk t q w => by simp [QualType.erase, CType.erase_eraseEnums t]
theorem FunType.erase_eraseEnums : ∀ f : FunType, (f.eraseEnums es).erase = f.erase.eraseEnums es
  | .mk r ps v p => by
    simp only [FunType.eraseEnums_mk, FunType.erase, QualType.erase_eraseEnums r, FunType.mk.injEq,
      and_true, true_and]
    exact QualType.eraseList_eraseEnums ps
theorem QualType.eraseList_eraseEnums : ∀ qs : List QualType,
    QualType.eraseList (qs.map (QualType.eraseEnums es)) = (QualType.eraseList qs).map (QualType.eraseEnums es)
  | [] => rfl
  | q :: qs => by simp [QualType.eraseList, QualType.erase_eraseEnums q, QualType.eraseList_eraseEnums qs]
end

@[simp] theorem CType.nonAtomic_eraseEnums (ty : CType) :
    (ty.eraseEnums es).nonAtomic = ty.nonAtomic.eraseEnums es := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, CType.nonAtomic]
  | _ => simp [CType.nonAtomic]

@[simp] theorem CType.isAtomic_eraseEnums (ty : CType) : (ty.eraseEnums es).isAtomic = ty.isAtomic := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, CType.isAtomic]
  | _ => simp [CType.isAtomic]

@[simp] theorem atomicBase_eraseEnums (ty : CType) : atomicBase (ty.eraseEnums es) = (atomicBase ty).eraseEnums es := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, atomicBase]
  | _ => simp [atomicBase]

@[simp] theorem corrReal_eraseEnums (ty : CType) : corrReal (ty.eraseEnums es) = (corrReal ty).eraseEnums es := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, corrReal]
  | _ => simp [corrReal]

@[simp] theorem isPointerTy_eraseEnums (ty : CType) : isPointerTy (ty.eraseEnums es) = isPointerTy ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isPointerTy]
  | _ => simp [isPointerTy]
@[simp] theorem isArrayTy_eraseEnums (ty : CType) : isArrayTy (ty.eraseEnums es) = isArrayTy ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isArrayTy]
  | _ => simp [isArrayTy]
@[simp] theorem isFunctionTy_eraseEnums (ty : CType) : isFunctionTy (ty.eraseEnums es) = isFunctionTy ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isFunctionTy]
  | _ => simp [isFunctionTy]
@[simp] theorem isCompositeTy_eraseEnums (ty : CType) : isCompositeTy (ty.eraseEnums es) = isCompositeTy ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isCompositeTy]
  | _ => simp [isCompositeTy]
@[simp] theorem isComplexTy_eraseEnums (ty : CType) : isComplexTy (ty.eraseEnums es) = isComplexTy ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isComplexTy]
  | complex k => cases k <;> simp [isComplexTy]
  | _ => simp [isComplexTy]
@[simp] theorem isAtomicBase_eraseEnums (ty : CType) : isAtomicBase (ty.eraseEnums es) = isAtomicBase ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isAtomicBase]
  | _ => simp [isAtomicBase]

@[simp] theorem isVLATy_eraseEnums : ∀ ty : CType, isVLATy (ty.eraseEnums es) = isVLATy ty
  | .array (.mk e _ _) n => by simp [isVLATy, isVLATy_eraseEnums e]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isVLATy]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _
  | .atomic .. => by simp [isVLATy]

@[simp] theorem isVMTy_eraseEnums : ∀ ty : CType, isVMTy (ty.eraseEnums es) = isVMTy ty
  | .array (.mk e _ _) n => by simp [isVMTy, isVMTy_eraseEnums e]
  | .pointer (.mk e _ _) => by simp [isVMTy, isVMTy_eraseEnums e]
  | .function (.mk (.mk r _ _) _ _ _) => by simp [isVMTy, isVMTy_eraseEnums r]
  | .atomic b _ _ => by simp [isVMTy, isVMTy_eraseEnums b]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, isVMTy]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr => by simp [isVMTy]

@[simp] theorem typeBounds_eraseEnums : ∀ ty : CType, typeBounds (ty.eraseEnums es) = typeBounds ty
  | .array (.mk e _ _) n => by cases n <;> simp [typeBounds, typeBounds_eraseEnums e]
  | .pointer (.mk e _ _) => by simp [typeBounds, typeBounds_eraseEnums e]
  | .function (.mk (.mk r _ _) _ _ _) => by simp [typeBounds, typeBounds_eraseEnums r]
  | .atomic b _ _ => by simp [typeBounds, typeBounds_eraseEnums b]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, typeBounds]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr => by simp [typeBounds]

end

section
variable (t : Target) (p : Program)

@[simp] theorem intKindOf_eraseEnums (ty : CType) : intKindOf p (ty.eraseEnums p.enums) = intKindOf p ty := by
  cases ty with
  | enum id =>
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, _, h⟩
    · rw [h]
    · rw [h]; simp [intKindOf, he]
  | _ => rfl

@[simp] theorem isIntegerTy_eraseEnums (ty : CType) :
    isIntegerTy p (ty.eraseEnums p.enums) = isIntegerTy p ty := by
  simp [isIntegerTy]

@[simp] theorem isRealTy_eraseEnums (ty : CType) : isRealTy t p (ty.eraseEnums p.enums) = isRealTy t p ty := by
  simp [isRealTy]

@[simp] theorem isArithTy_eraseEnums (ty : CType) : isArithTy t p (ty.eraseEnums p.enums) = isArithTy t p ty := by
  simp [isArithTy]

@[simp] theorem isScalarTy_eraseEnums (ty : CType) :
    isScalarTy t p (ty.eraseEnums p.enums) = isScalarTy t p ty := by
  unfold isScalarTy
  rw [isArithTy_eraseEnums]
  cases ty with
  | enum id =>
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, _, h⟩ <;> rw [h]
  | _ => rfl

theorem arithKindOf_eraseEnums (ty : CType) :
    arithKindOf t p (ty.eraseEnums p.enums) = arithKindOf t p ty := by
  unfold arithKindOf
  cases ty with
  | float k => cases k <;> rfl
  | enum id =>
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, _, h⟩
    · rw [h]
    · rw [h]; simp only [intKindOf, he, Option.map_some]
  | _ => rfl

theorem alignOfTy_eraseEnums : ∀ ty : CType, alignOfTy t p (ty.eraseEnums p.enums) = alignOfTy t p ty
  | .array (.mk e _ _) n => by
    cases n <;> simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, alignOfTy, alignOfTy_eraseEnums e]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩
    · rw [h]
    · rw [h]; simp [alignOfTy, he, hc]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _
  | .atomic .. => by simp only [CType.eraseEnums_void, CType.eraseEnums_int, CType.eraseEnums_float,
      CType.eraseEnums_complex, CType.eraseEnums_composite, CType.eraseEnums_nullptr, CType.eraseEnums_pointer,
      CType.eraseEnums_function, CType.eraseEnums_atomic, alignOfTy]

theorem sizeOfTy_eraseEnums : ∀ ty : CType, sizeOfTy t p (ty.eraseEnums p.enums) = sizeOfTy t p ty
  | .array (.mk e _ _) n => by
    cases n <;> simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, sizeOfTy, sizeOfTy_eraseEnums e]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩
    · rw [h]
    · rw [h]; simp [sizeOfTy, he, hc]
  | .atomic b sz al => by
    simp only [CType.eraseEnums_atomic, sizeOfTy, sizeOfTy_eraseEnums b, alignOfTy_eraseEnums t p b,
      isAtomicBase_eraseEnums, isCompositeTy_eraseEnums]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _ => by
    simp only [CType.eraseEnums_void, CType.eraseEnums_int, CType.eraseEnums_float,
      CType.eraseEnums_complex, CType.eraseEnums_composite, CType.eraseEnums_nullptr, CType.eraseEnums_pointer,
      CType.eraseEnums_function, sizeOfTy]

end

section
variable {t : Target} {p : Program}

theorem EnumsErasable.compat {p : Program} (H : EnumsErasable p) {id : EnumId} {e : EnumInfo}
    (he : p.enums[id]? = some e) (hc : e.complete = true) : e.compatible.wf = true :=
  H e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he)) hc

theorem atomicTyOK_eraseEnums (b : CType) (sz al : Nat) :
    atomicTyOK t p (b.eraseEnums p.enums) sz al = atomicTyOK t p b sz al := by
  simp only [atomicTyOK, ← CType.eraseEnums_atomic, sizeOfTy_eraseEnums, isCompositeTy_eraseEnums]

mutual
theorem tyOK_eraseEnums (H : EnumsErasable p) : ∀ ty : CType, tyOK t p (ty.eraseEnums p.enums) = tyOK t p ty
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩
    · rw [h]
    · rw [h]
      have hl : id < p.enums.size := (Array.getElem?_eq_some_iff.1 he).1
      simp [tyOK, hl, H.compat he hc]
  | .pointer q => by simp only [CType.eraseEnums_pointer, tyOK]; exact qtyOK_eraseEnums H q
  | .array q _ => by simp only [CType.eraseEnums_array, tyOK]; exact qtyOK_eraseEnums H q
  | .function f => by simp only [CType.eraseEnums_function, tyOK]; exact funTyOK_eraseEnums H f
  | .atomic b sz al => by
    simp only [CType.eraseEnums_atomic, tyOK, tyOK_eraseEnums H b, atomicTyOK_eraseEnums]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr => rfl
theorem qtyOK_eraseEnums (H : EnumsErasable p) : ∀ q : QualType, qtyOK t p (q.eraseEnums p.enums) = qtyOK t p q
  | .mk ty _ _ => by simp only [QualType.eraseEnums_mk, qtyOK]; exact tyOK_eraseEnums H ty
theorem funTyOK_eraseEnums (H : EnumsErasable p) : ∀ f : FunType, funTyOK t p (f.eraseEnums p.enums) = funTyOK t p f
  | .mk r ps _ _ => by simp only [FunType.eraseEnums_mk, funTyOK, qtyOK_eraseEnums H r, qtysOK_eraseEnums H ps]
theorem qtysOK_eraseEnums (H : EnumsErasable p) :
    ∀ qs : List QualType, qtysOK t p (qs.map (QualType.eraseEnums p.enums)) = qtysOK t p qs
  | [] => rfl
  | q :: qs => by simp only [List.map_cons, qtysOK, qtyOK_eraseEnums H q, qtysOK_eraseEnums H qs]
end

@[simp] theorem isCompleteObj_eraseEnums (ty : CType) :
    isCompleteObj t p (ty.eraseEnums p.enums) = isCompleteObj t p ty := by
  simp only [isCompleteObj, sizeOfTy_eraseEnums]

theorem sizeofValue_def (ty : CType) :
    sizeofValue t p ty = if ty = .void ∨ isFunctionTy ty = true then some 1 else sizeOfTy t p ty := by
  cases ty <;> simp [sizeofValue, isFunctionTy]

theorem sizeofValue_eraseEnums (ty : CType) :
    sizeofValue t p (ty.eraseEnums p.enums) = sizeofValue t p ty := by
  simp only [sizeofValue_def, CType.eraseEnums_eq_void, isFunctionTy_eraseEnums, sizeOfTy_eraseEnums]

theorem objAlign_nonArray {ty : CType} (h : isArrayTy ty = false) (q : Quals) (w : Option String) :
    alignofValue.objAlign t p (.mk ty q w) = (alignOfTy t p ty).map (max · q.align) := by
  cases ty <;> simp_all [alignofValue.objAlign, isArrayTy]

theorem alignofValue_objAlign_eraseEnums : ∀ q : QualType,
    alignofValue.objAlign t p (q.eraseEnums p.enums) = alignofValue.objAlign t p q
  | .mk ty q w => by
    cases ha : isArrayTy ty with
    | false =>
      have ha' : isArrayTy (ty.eraseEnums p.enums) = false := by rw [isArrayTy_eraseEnums, ha]
      rw [QualType.eraseEnums_mk, objAlign_nonArray ha', objAlign_nonArray ha, alignOfTy_eraseEnums]
    | true =>
      cases ty with
      | array el n =>
        simp only [QualType.eraseEnums_mk, CType.eraseEnums_array, alignofValue.objAlign]
        cases n <;> simp only [alignofValue_objAlign_eraseEnums el]
      | _ => simp [isArrayTy] at ha

theorem alignofValue_def (q : QualType) :
    alignofValue t p q = if q.ty = .void then some 1
      else if isFunctionTy q.ty = true then some t.functionAlign else alignofValue.objAlign t p q := by
  rcases q with ⟨ty, q, w⟩
  cases ty <;> simp [alignofValue, isFunctionTy, QualType.ty]

theorem alignofValue_eraseEnums (q : QualType) :
    alignofValue t p (q.eraseEnums p.enums) = alignofValue t p q := by
  simp only [alignofValue_def, QualType.eraseEnums_ty, CType.eraseEnums_eq_void, isFunctionTy_eraseEnums,
    alignofValue_objAlign_eraseEnums]

theorem ptrElemSize_def (ty : CType) :
    ptrElemSize t p ty = match ty with
      | .pointer q => sizeofValue t p q.ty
      | _ => none := by
  cases ty with
  | pointer q => rcases q with ⟨u, _, _⟩; cases u <;> rfl
  | _ => rfl

theorem ptrElemSize_eraseEnums (ty : CType) :
    ptrElemSize t p (ty.eraseEnums p.enums) = ptrElemSize t p ty := by
  rw [ptrElemSize_def, ptrElemSize_def]
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;> rw [h]
  | pointer q => simp only [CType.eraseEnums_pointer, QualType.eraseEnums_ty, sizeofValue_eraseEnums]
  | _ => rfl

theorem isPromotedArith_eraseEnums {ty : CType} (h : isPromotedArith t ty = true) :
    isPromotedArith t (ty.eraseEnums p.enums) = true := by
  cases ty <;> simp_all [isPromotedArith]

/-- The floating kind of a real floating type. -/
def floatKind? : CType → Option FloatKind
  | .float k => some k
  | _ => none

theorem floatKind?_eraseEnums (ty : CType) : floatKind? (ty.eraseEnums p.enums) = floatKind? ty := by
  cases ty with
  | enum id => rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;> rw [h] <;> rfl
  | _ => rfl

theorem commonReal_def (a b : CType) :
    commonReal t p a b =
      let rankF : FloatKind → Nat := fun | .float => 0 | .double => 1 | .longDouble => 2
      match floatKind? a, floatKind? b with
      | some x, some y => some (.float (if rankF x ≥ rankF y then x else y))
      | some x, none => if isIntegerTy p b then some (.float x) else none
      | none, some y => if isIntegerTy p a then some (.float y) else none
      | none, none =>
        match intKindOf p a, intKindOf p b with
        | some x, some y => some (.int (commonInt t (promoteKind t x) (promoteKind t y)))
        | _, _ => none := by
  cases a <;> cases b <;> rfl

theorem commonReal_eraseEnums (a b : CType) :
    commonReal t p (a.eraseEnums p.enums) (b.eraseEnums p.enums) = commonReal t p a b := by
  simp only [commonReal_def, floatKind?_eraseEnums, isIntegerTy_eraseEnums, intKindOf_eraseEnums]

theorem commonReal_fixed {a b c : CType} (h : commonReal t p a b = some c) : c.eraseEnums p.enums = c := by
  rw [commonReal_def] at h
  simp only at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl

theorem commonReal_eraseEnums_some {a b c : CType} (h : commonReal t p a b = some c) :
    commonReal t p (a.eraseEnums p.enums) (b.eraseEnums p.enums) = some (c.eraseEnums p.enums) := by
  rw [commonReal_eraseEnums, h, commonReal_fixed h]

theorem defaultPromote_of_ne {ty : CType} (h : ty ≠ .float .float) :
    defaultPromote t p ty = match intKindOf p ty with
      | some k => .int (promoteKind t k).carrier
      | none => ty := by
  cases ty with
  | float k => cases k <;> first | exact absurd rfl h | rfl
  | _ => rfl

theorem defaultPromote_eraseEnums (ty : CType) :
    defaultPromote t p (ty.eraseEnums p.enums) = (defaultPromote t p ty).eraseEnums p.enums := by
  by_cases h : ty = .float .float
  · subst h; rfl
  · have h' : ty.eraseEnums p.enums ≠ .float .float := by rwa [Ne, CType.eraseEnums_eq_float]
    rw [defaultPromote_of_ne h, defaultPromote_of_ne h', intKindOf_eraseEnums]
    cases intKindOf p ty <;> rfl

end

section
variable {t : Target} {p : Program}

theorem CType.beq_def (a b : CType) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact CType.beqS_iff a b

theorem knrPromote_of_nonAtomic {ty : CType} (h : ty.isAtomic = false) :
    knrPromote t p ty = defaultPromote t p ty := by
  cases ty <;> simp_all [knrPromote, CType.isAtomic]

theorem knr_cond_eraseEnums (b : CType) :
    (((defaultPromote t p b).eraseEnums p.enums == b.eraseEnums p.enums) ||
      (intKindOf p b).any fun k => (defaultPromote t p b).eraseEnums p.enums == .int k) =
    ((defaultPromote t p b == b) || (intKindOf p b).any fun k => defaultPromote t p b == .int k) := by
  by_cases hf : b = .float .float
  · subst hf; rfl
  · rw [defaultPromote_of_ne hf]
    cases hk : intKindOf p b with
    | none => simp [CType.beq_def]
    | some k =>
      simp only [CType.eraseEnums_int, Option.any_some]
      cases b with
      | enum id =>
        rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩
        · rw [h]
        · rw [h]
          simp only [intKindOf, he, Option.map_some, Option.some.injEq] at hk
          subst hk
          simp [CType.beq_def]
      | int j => rfl
      | _ => simp [intKindOf] at hk

theorem knrPromote_eraseEnums (ty : CType) :
    knrPromote t p (ty.eraseEnums p.enums) = (knrPromote t p ty).eraseEnums p.enums := by
  cases ha : ty.isAtomic with
  | false =>
    have ha' : (ty.eraseEnums p.enums).isAtomic = false := by rw [CType.isAtomic_eraseEnums, ha]
    rw [knrPromote_of_nonAtomic ha, knrPromote_of_nonAtomic ha', defaultPromote_eraseEnums]
  | true =>
    cases ty with
    | atomic b sz al =>
      simp only [CType.eraseEnums_atomic, knrPromote, defaultPromote_eraseEnums, intKindOf_eraseEnums,
        sizeOfTy_eraseEnums, alignOfTy_eraseEnums, knr_cond_eraseEnums]
      split
      · rfl
      · cases sizeOfTy t p (defaultPromote t p b) <;> cases alignOfTy t p (defaultPromote t p b) <;> rfl
    | _ => simp [CType.isAtomic] at ha

theorem isDefaultPromoted_eraseEnums {ty : CType} (h : isDefaultPromoted t p ty = true) :
    isDefaultPromoted t p (ty.eraseEnums p.enums) = true := by
  simp only [isDefaultPromoted, decide_eq_true_eq] at h ⊢
  rw [defaultPromote_eraseEnums, CType.erase_eraseEnums, CType.erase_eraseEnums, h]

theorem SelfPromoting_eraseEnums (ty : CType) :
    SelfPromoting t p (ty.eraseEnums p.enums) ↔ SelfPromoting t p ty := by
  simp only [SelfPromoting, atomicBase_eraseEnums, ne_eq, CType.eraseEnums_eq_float, intKindOf_eraseEnums]

/-- Erasing the enumerated types keeps what `linkedTagCompat` reads of the
composites: their kinds, tags, completeness and flags. -/
theorem Program.linkedTagCompat_eraseEnums (i j : Nat) :
    p.eraseEnums.linkedTagCompat i j = p.linkedTagCompat i j := by
  simp only [Program.linkedTagCompat, linkedRel, Program.eraseEnums_composites, Array.getElem?_map]
  cases p.composites[i]? <;> cases p.composites[j]? <;> rfl

mutual
theorem Compatible.eraseEnums : ∀ {a b : CType}, Compatible t p a b →
    Compatible t p.eraseEnums (a.eraseEnums p.enums) (b.eraseEnums p.enums)
  | _, _, .same h => .same (by rw [CType.erase_eraseEnums, CType.erase_eraseEnums, h])
  | _, _, .enumInt (e := id) h => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨e, he', _, he⟩
    · rw [he]; exact .enumInt h
    · rw [he]
      simp only [intKindOf, he', Option.map_some, Option.some.injEq] at h
      subst h; exact .same rfl
  | _, _, .intEnum (e := id) h => by
    rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, he⟩ | ⟨e, he', _, he⟩
    · rw [he]; exact .intEnum h
    · rw [he]
      simp only [intKindOf, he', Option.map_some, Option.some.injEq] at h
      subst h; exact .same rfl
  | _, _, .pointer h c => by
    simp only [CType.eraseEnums_pointer]
    exact .pointer (by simpa using h) (by simpa using Compatible.eraseEnums c)
  | _, _, .array h c h' => by
    simp only [CType.eraseEnums_array]
    exact .array (by simpa using h) (by simpa using Compatible.eraseEnums c) h'
  | _, _, .funProto h c ps => by
    simp only [CType.eraseEnums_function, FunType.eraseEnums_mk]
    exact .funProto (by simpa using h) (by simpa using Compatible.eraseEnums c) (ParamsCompatible.eraseEnums ps)
  | _, _, .funOld h c => by
    simp only [CType.eraseEnums_function, FunType.eraseEnums_mk]
    exact .funOld (by simpa using h) (by simpa using Compatible.eraseEnums c)
  | _, _, .funProtoOld h c hs => by
    simp only [CType.eraseEnums_function, FunType.eraseEnums_mk]
    refine .funProtoOld (by simpa using h) (by simpa using Compatible.eraseEnums c) ?_
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    simpa [SelfPromoting_pe] using (SelfPromoting_eraseEnums q'.ty).2 (hs q' hq')
  | _, _, .funOldProto h c hs => by
    simp only [CType.eraseEnums_function, FunType.eraseEnums_mk]
    refine .funOldProto (by simpa using h) (by simpa using Compatible.eraseEnums c) ?_
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    simpa [SelfPromoting_pe] using (SelfPromoting_eraseEnums q'.ty).2 (hs q' hq')
  | _, _, .atomic c => by
    simp only [CType.eraseEnums_atomic]
    exact .atomic (Compatible.eraseEnums c)
  | _, _, .linkedTag h => by
    simp only [CType.eraseEnums_composite]
    exact .linkedTag (by rw [Program.linkedTagCompat_eraseEnums]; exact h)
  | _, _, .atomicLinkedTag h => by
    simp only [CType.eraseEnums_atomic, CType.eraseEnums_composite]
    exact .atomicLinkedTag (by rw [Program.linkedTagCompat_eraseEnums]; exact h)
theorem ParamsCompatible.eraseEnums : ∀ {a b : List QualType}, ParamsCompatible t p a b →
    ParamsCompatible t p.eraseEnums (a.map (QualType.eraseEnums p.enums)) (b.map (QualType.eraseEnums p.enums))
  | _, _, .nil => .nil
  | _, _, .cons c ps => .cons (by simpa using Compatible.eraseEnums c) (ParamsCompatible.eraseEnums ps)
end

theorem PointeesCompatible.eraseEnums {a b : CType} (h : PointeesCompatible t p a b) :
    PointeesCompatible t p.eraseEnums (a.eraseEnums p.enums) (b.eraseEnums p.enums) := by
  cases a <;> cases b <;> simp only [PointeesCompatible] at h
  simpa [PointeesCompatible] using Compatible.eraseEnums h

theorem ConstWithin.of_eraseEnums {q' : QualType} (h : ConstWithin p.eraseEnums q') :
    ∀ q : QualType, q' = q.eraseEnums p.enums → ConstWithin p q := by
  induction h with
  | const h =>
    intro q hq; subst hq; exact .const (by simpa using h)
  | elem h _ ih =>
    intro q hq; subst hq
    rw [QualType.eraseEnums_ty, CType.eraseEnums_eq_array] at h
    obtain ⟨e, he, rfl⟩ := h
    exact .elem he (ih e rfl)
  | member h hC hm _ ih =>
    intro q hq; subst hq
    rw [QualType.eraseEnums_ty, CType.eraseEnums_eq_composite] at h
    simp only [Program.eraseEnums_composites, Array.getElem?_map, Option.map_eq_some_iff] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    simp only [Composite.eraseEnums_members, Array.toList_map, List.mem_map] at hm
    obtain ⟨m, hm, rfl⟩ := hm
    exact .member h hC hm (ih m.type rfl)
  | atomic h _ ih =>
    intro q hq; subst hq
    rw [QualType.eraseEnums_ty, CType.eraseEnums_eq_atomic] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact .atomic hb (ih (.mk b {} none) rfl)

theorem not_constWithin_eraseEnums {q : QualType} (h : ¬ ConstWithin p q) :
    ¬ ConstWithin p.eraseEnums (q.eraseEnums p.enums) :=
  fun hc => h (hc.of_eraseEnums q rfl)

end

section
variable {es : Array EnumInfo}

theorem qualifyT_eraseEnums : ∀ (q : QualType) (qs : Quals),
    qualifyT (q.eraseEnums es) qs = (qualifyT q qs).eraseEnums es
  | .mk (.array e n) q w, qs => by
    simp only [QualType.eraseEnums_mk, CType.eraseEnums_array, qualifyT, qualifyT_eraseEnums e]
  | .mk (.enum id) q w, qs => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;>
      simp only [QualType.eraseEnums_mk, h, qualifyT]
  | .mk .void _ _, _ | .mk (.function _) _ _, _ | .mk (.int _) _ _, _ | .mk (.float _) _ _, _
  | .mk (.complex _) _ _, _ | .mk (.pointer _) _ _, _ | .mk (.composite _) _ _, _ | .mk .nullptr _ _, _
  | .mk (.atomic ..) _ _, _ => rfl

theorem incompleteView_eraseEnums (q : QualType) :
    (q.eraseEnums es).incompleteView = q.incompleteView.map (QualType.eraseEnums es) := by
  rcases q with ⟨ty, q, w⟩
  cases ty with
  | array e n => cases n <;> rfl
  | enum id =>
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;>
      simp only [QualType.eraseEnums_mk, h] <;> rfl
  | _ => rfl

theorem switchKindOf_eraseEnums {t : Target} {ty : CType} {k : IntKind} (h : switchKindOf t ty = some k) :
    switchKindOf t (ty.eraseEnums es) = some k := by
  cases ty with
  | int j => exact h
  | _ => simp [switchKindOf] at h

theorem valueComposite?_eraseEnums : ∀ ty : CType, valueComposite? (ty.eraseEnums es) = valueComposite? ty
  | .array (.mk e _ _) _ => by simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, valueComposite?,
      valueComposite?_eraseEnums e]
  | .enum id => by
    rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;> rw [h] <;> rfl
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _
  | .atomic .. => rfl

theorem transparentMemberClassOK_eraseEnums (ty : CType) :
    transparentMemberClassOK (ty.eraseEnums es) = transparentMemberClassOK ty := by
  simp only [transparentMemberClassOK, CType.nonAtomic_eraseEnums]
  cases ty.nonAtomic with
  | enum id => rcases CType.eraseEnums_enum_cases (es := es) id with ⟨_, h⟩ | ⟨e, he, hc, h⟩ <;> rw [h]
  | _ => rfl

end

section
variable {t : Target} {p : Program}

theorem arrayElemOK_nonArray {ty : CType} (h : isArrayTy ty = false) :
    arrayElemOK t p ty = (sizeOfTy t p ty).isSome := by
  cases ty <;> simp_all [arrayElemOK, isArrayTy]

theorem arrayElemOK_eraseEnums : ∀ ty : CType,
    arrayElemOK t p (ty.eraseEnums p.enums) = arrayElemOK t p ty
  | .array (.mk e _ _) (.variable _) => by
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, arrayElemOK, sizeOfTy_eraseEnums,
      arrayElemOK_eraseEnums e]
  | .array (.mk e _ _) (.fixed _) => by
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, arrayElemOK, sizeOfTy_eraseEnums,
      arrayElemOK_eraseEnums e, isVLATy_eraseEnums]
  | .array (.mk e q w) .incomplete => by
    have := sizeOfTy_eraseEnums t p (.array (.mk e q w) .incomplete)
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk] at this
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, arrayElemOK, this]
  | .array (.mk e q w) .unspecified => by
    have := sizeOfTy_eraseEnums t p (.array (.mk e q w) .unspecified)
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk] at this
    simp only [CType.eraseEnums_array, QualType.eraseEnums_mk, arrayElemOK, this]
  | .enum id => by
    rw [arrayElemOK_nonArray (by rw [isArrayTy_eraseEnums]; rfl), arrayElemOK_nonArray rfl, sizeOfTy_eraseEnums]
  | .void | .int _ | .float _ | .complex _ | .composite _ | .nullptr | .pointer _ | .function _
  | .atomic .. => by
    rw [arrayElemOK_nonArray (by rw [isArrayTy_eraseEnums]; rfl), arrayElemOK_nonArray rfl, sizeOfTy_eraseEnums]

end

end LeanCFrontend.Check
