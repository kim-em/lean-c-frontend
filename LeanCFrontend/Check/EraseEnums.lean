/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Functions

/-!
# Erasing enumerated types preserves `WellTyped` (issue #374)

`Program.eraseEnums` (`LeanCFrontend.Ast.EraseEnums`) replaces each
complete enumerated type by its compatible integer type. This module
proves that it preserves the `WellTyped` judgement (`WellTyped.eraseEnums`)
when the program's complete enums are erasable (`EnumsErasable`: each
compatible type is a valid integer kind other than `_Bool`, as the
elaborator always makes it, and `EnumWF` alone does not say), and that it
preserves the layout of every type on every target (`sizeOfTy_eraseEnums`,
`alignOfTy_eraseEnums`, `sizeofValue_eraseEnums`, `alignofValue_eraseEnums`,
proved in `LeanCFrontend.Check.EraseEnums.Types`).

The erased program keeps the enum table, so that the incomplete enums it
still mentions resolve, and so that the tables of the two programs agree;
the judgements read it only through types the erasure leaves alone.
-/
set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check
open LeanCFrontend.Ast

variable (t : Target) (p : Program)

theorem MemberWF.eraseEnums {C : Composite} {m : Member} (h : MemberWF t p C m) (H : EnumsErasable p) :
    MemberWF t p.eraseEnums (C.eraseEnums p.enums) (m.eraseEnums p.enums) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simpa using h2, ?_⟩
  · simpa [tyOK_pe, tyOK_eraseEnums H] using h1
  · simp only [Member.eraseEnums_bitField, Member.eraseEnums_type, QualType.eraseEnums_ty, sizeOfTy_pe,
      sizeOfTy_eraseEnums, intKindOf_pe, intKindOf_eraseEnums, Member.eraseEnums_offset,
      Composite.eraseEnums_size, Composite.eraseEnums_hasFlexibleArray]
    rcases hb : m.bitField with _ | bf <;> simp only [hb] at h3 ⊢
    · split at h3
      · exact h3
      · refine ⟨h3.1, h3.2.1, ?_⟩
        have h4 := h3.2.2
        generalize m.type.ty = M at h4 ⊢
        cases M with
        | array e n => cases n <;> simp_all [isCompleteObj_pe, isCompleteObj_eraseEnums]
        | enum id => exact h4.elim
        | _ => exact h4.elim
    · exact h3

theorem TransparentWF.eraseEnums {C : Composite} (h : TransparentWF t p C) :
    TransparentWF t p.eraseEnums (C.eraseEnums p.enums) := by
  intro ht
  obtain ⟨h1, h2, h3, h4⟩ := h (by simpa using ht)
  refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
  · intro m hm
    simp only [Composite.eraseEnums_members, Array.toList_map, List.mem_map] at hm
    obtain ⟨m, hm, rfl⟩ := hm
    simpa [transparentMemberClassOK_eraseEnums] using h3 m hm
  · simp only [Composite.eraseEnums_members, Array.getElem?_map, Composite.eraseEnums_size]
    cases hm : C.members[0]? with
    | none => simp [hm] at h4
    | some m =>
      simp only [hm] at h4
      simpa [isIntegerTy_pe, sizeOfTy_pe, sizeOfTy_eraseEnums] using h4

theorem CompositeWF.eraseEnums {C : Composite} (h : CompositeWF t p C) (H : EnumsErasable p) :
    CompositeWF t p.eraseEnums (C.eraseEnums p.enums) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun m hm => ?_, TransparentWF.eraseEnums t p h2⟩
  simp only [Composite.eraseEnums_members, Array.toList_map, List.mem_map] at hm
  obtain ⟨m, hm, rfl⟩ := hm
  obtain ⟨g1, g2⟩ := h1 m hm
  refine ⟨by simpa [tyOK_pe, tyOK_eraseEnums H] using g1, fun hc => ?_⟩
  exact MemberWF.eraseEnums t p (g2 (by simpa using hc)) H

theorem CompositesAcyclic.eraseEnums (h : CompositesAcyclic p) : CompositesAcyclic p.eraseEnums := by
  obtain ⟨rank, hr⟩ := h
  refine ⟨rank, fun c C hC m hm d hd => ?_⟩
  rw [Program.eraseEnums_composites_getElem?, Option.map_eq_some_iff] at hC
  obtain ⟨C, hC, rfl⟩ := hC
  simp only [Composite.eraseEnums_members, Array.toList_map, List.mem_map] at hm
  obtain ⟨m, hm, rfl⟩ := hm
  simp only [Member.eraseEnums_type, QualType.eraseEnums_ty, valueComposite?_eraseEnums] at hd
  exact hr c C hC m hm d hd

theorem allSymbols_pe : allSymbols p.eraseEnums = allSymbols p := by
  simp [allSymbols, Array.toList_map, Function.comp_def]

theorem nameUnused_pe (n : String) : nameUnused p.eraseEnums n = nameUnused p n := by
  simp [nameUnused, Array.any_map, Function.comp_def]

theorem sharedGlobalOK_eraseEnums (g : GlobalVar) :
    sharedGlobalOK p.eraseEnums (g.eraseEnums p.enums) = sharedGlobalOK p g := by
  simp [sharedGlobalOK, Array.any_map, Function.comp_def, nameUnused_pe]

theorem sharedFunctionOK_eraseEnums (f : FunctionDecl) :
    sharedFunctionOK p.eraseEnums (f.eraseEnums p.enums) = sharedFunctionOK p f := by
  simp [sharedFunctionOK, Array.any_map, Function.comp_def, nameUnused_pe]

theorem programVMStatics_pe : programVMStatics p.eraseEnums = programVMStatics p := by
  unfold programVMStatics
  rw [Program.eraseEnums_functions, Program.eraseEnums_sharedFunctions, ← Array.map_append, Array.foldl_map]
  congr 1
  funext acc f
  cases hb : f.body <;> simp [hb, vmStaticsS_eraseEnums]

/-- **Erasing the enumerated types of a well-typed program** (issue #374)
gives a well-typed program, when each complete enum's compatible type is a
valid integer kind other than `_Bool` (`EnumsErasable`). -/
theorem WellTyped.eraseEnums (h : WellTyped t p) (H : EnumsErasable p) : WellTyped t p.eraseEnums where
  target := by simpa using h.target
  symbolsUnique := by rw [allSymbols_pe]; exact h.symbolsUnique
  composites := by
    intro C hC
    simp only [Program.eraseEnums_composites, Array.toList_map, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    exact CompositeWF.eraseEnums t p (h.composites C hC) H
  acyclic := CompositesAcyclic.eraseEnums p h.acyclic
  enums := by simpa using h.enums
  strings := by simpa using h.strings
  globals := by
    intro g hg
    simp only [Program.eraseEnums_globals, Array.toList_map, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact GlobalWT.eraseEnums t p (h.globals g hg) H
  functions := by
    intro f hf
    simp only [Program.eraseEnums_functions, Array.toList_map, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact FunctionWT.eraseEnums t p (h.functions f hf) H
  sharedNames := by
    simpa [Program.eraseEnums_sharedGlobals, Program.eraseEnums_sharedFunctions, Array.toList_map,
      Function.comp_def] using h.sharedNames
  sharedGlobals := by
    intro g hg
    simp only [Program.eraseEnums_sharedGlobals, Array.toList_map, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact GlobalWT.eraseEnums t p (h.sharedGlobals g hg) H
  sharedFunctions := by
    intro f hf
    simp only [Program.eraseEnums_sharedFunctions, Array.toList_map, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact FunctionWT.eraseEnums t p (h.sharedFunctions f hf) H
  sharedGlobalsOK := by
    intro g hg
    simp only [Program.eraseEnums_sharedGlobals, Array.toList_map, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    rw [sharedGlobalOK_eraseEnums]; exact h.sharedGlobalsOK g hg
  sharedFunctionsOK := by
    intro f hf
    simp only [Program.eraseEnums_sharedFunctions, Array.toList_map, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    rw [sharedFunctionOK_eraseEnums]; exact h.sharedFunctionsOK f hf
  typedefs := by
    intro td htd
    simp only [Program.eraseEnums_typedefs, Array.toList_map, List.mem_map] at htd
    obtain ⟨td, htd, rfl⟩ := htd
    simpa [tyOK_pe, tyOK_eraseEnums H] using h.typedefs td htd
  vmStatics := by
    intro g hg hvm
    simp only [Program.eraseEnums_globals, Array.toList_map, List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    rw [programVMStatics_pe]
    simpa using h.vmStatics g hg (by simpa using hvm)
  fileAsms := by simpa using h.fileAsms

end LeanCFrontend.Check
