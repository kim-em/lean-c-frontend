/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.EraseEnums.Shape

/-!
# Erasing enumerated types: the values `WellTyped` computes (issue #374)

The functions of `WellTyped` that compute values from expressions and the
program tables (members, paths, bit-fields, constant expressions, pointer
constants), in a program and its erasure, and the environment of the
erased program (`Env.eraseEnums`).
-/

set_option linter.unusedSimpArgs false

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-! ### Program tables -/

section
variable (p : Program)

theorem Program.eraseEnums_composites_getElem? (c : CompositeId) :
    p.eraseEnums.composites[c]? = (p.composites[c]?).map (Composite.eraseEnums p.enums) := by
  simp

theorem memberOf_pe (c : CompositeId) (i : Nat) :
    memberOf p.eraseEnums c i =
      (memberOf p c i).map fun Cm => (Cm.1.eraseEnums p.enums, Cm.2.eraseEnums p.enums) := by
  unfold memberOf
  rw [Program.eraseEnums_composites_getElem?]
  cases p.composites[c]? with
  | none => rfl
  | some C => simp [Option.map_map, Function.comp_def]

theorem pathType_pe : ∀ (ty : CType) (path : List SubobjectStep),
    pathType p.eraseEnums (ty.eraseEnums p.enums) path = (pathType p ty path).map (CType.eraseEnums p.enums)
  | ty, [] => by simp [pathType]
  | ty, .element i :: rest => by
    cases ty with
    | array e n =>
      rcases e with ⟨el, q, w⟩
      cases n <;> simp [pathType]
      split <;> simp [pathType_pe el rest]
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h, pathType]
    | _ => simp [pathType]
  | ty, .member c i :: rest => by
    simp only [pathType, CType.nonAtomic_eraseEnums]
    cases hn : ty.nonAtomic with
    | composite c' =>
      simp only [CType.eraseEnums_composite]
      split
      · rw [memberOf_pe]
        cases memberOf p c i with
        | none => rfl
        | some Cm =>
          simp only [Option.map_some, Composite.eraseEnums_complete, Member.designates_eraseEnums]
          by_cases h : (Cm.1.complete && Cm.2.designates) = true
          · simp only [h, ↓reduceIte, Member.eraseEnums_type, QualType.eraseEnums_ty]
            exact pathType_pe _ rest
          · simp [h]
      · rfl
    | enum id =>
      rcases CType.eraseEnums_enum_cases (es := p.enums) id with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> simp [h]
    | _ => simp

theorem weakUndefined_pe (s : String) : weakUndefined p.eraseEnums s = weakUndefined p s := by
  simp [weakUndefined, Array.any_map, Function.comp_def, GlobalVar.eraseEnums, FunctionDecl.eraseEnums]

theorem constInit_pe (s : String) :
    constInit p.eraseEnums s = (constInit p s).map (StaticInit.eraseEnums p.enums) := by
  unfold constInit
  rw [Program.eraseEnums_globals, Array.find?_map]
  cases h : p.globals.find? (·.symbol = s) with
  | none =>
    have : Array.find? ((fun x => decide (x.symbol = s)) ∘ GlobalVar.eraseEnums p.enums) p.globals = none := by
      rw [← h]; congr
    simp [this]
  | some g =>
    have : Array.find? ((fun x => decide (x.symbol = s)) ∘ GlobalVar.eraseEnums p.enums) p.globals = some g := by
      rw [← h]; congr
    simp only [this, Option.map_some]
    simp only [GlobalVar.eraseEnums, QualType.eraseEnums_quals]
    split <;> simp [Option.map_map, Function.comp_def, GlobalInit.eraseEnums]

end

/-! ### Environments -/

/-- The environment of the erased program: its program, automatic objects
and return type erased. -/
def Env.eraseEnums (Γ : Env) : Env :=
  { Γ with prog := Γ.prog.eraseEnums, vars := Γ.vars.map (LocalVar.eraseEnums Γ.prog.enums),
           ret := Γ.ret.eraseEnums Γ.prog.enums }

namespace Env
variable (Γ : Env)
@[simp] theorem eraseEnums_target : Γ.eraseEnums.target = Γ.target := rfl
@[simp] theorem eraseEnums_prog : Γ.eraseEnums.prog = Γ.prog.eraseEnums := rfl
@[simp] theorem eraseEnums_vars : Γ.eraseEnums.vars = Γ.vars.map (LocalVar.eraseEnums Γ.prog.enums) := rfl
@[simp] theorem eraseEnums_ret : Γ.eraseEnums.ret = Γ.ret.eraseEnums Γ.prog.enums := rfl
@[simp] theorem eraseEnums_scope : Γ.eraseEnums.scope = Γ.scope := rfl
@[simp] theorem eraseEnums_variadic : Γ.eraseEnums.variadic = Γ.variadic := rfl
@[simp] theorem eraseEnums_inlineOnly : Γ.eraseEnums.inlineOnly = Γ.inlineOnly := rfl
@[simp] theorem eraseEnums_labels : Γ.eraseEnums.labels = Γ.labels := rfl
@[simp] theorem eraseEnums_vmLive : Γ.eraseEnums.vmLive = Γ.vmLive := rfl
@[simp] theorem eraseEnums_blockLive : Γ.eraseEnums.blockLive = Γ.blockLive := rfl
@[simp] theorem eraseEnums_blockLocals : Γ.eraseEnums.blockLocals = Γ.blockLocals := rfl
@[simp] theorem eraseEnums_breakLive : Γ.eraseEnums.breakLive = Γ.breakLive := rfl
@[simp] theorem eraseEnums_continueLive : Γ.eraseEnums.continueLive = Γ.continueLive := rfl
@[simp] theorem eraseEnums_frees : Γ.eraseEnums.frees = Γ.frees := rfl
@[simp] theorem eraseEnums_canBreak : Γ.eraseEnums.canBreak = Γ.canBreak := rfl
@[simp] theorem eraseEnums_canContinue : Γ.eraseEnums.canContinue = Γ.canContinue := rfl
@[simp] theorem eraseEnums_switchKind : Γ.eraseEnums.switchKind = Γ.switchKind := rfl
@[simp] theorem eraseEnums_fnSymbol : Γ.eraseEnums.fnSymbol = Γ.fnSymbol := rfl
@[simp] theorem eraseEnums_fnLabels : Γ.eraseEnums.fnLabels = Γ.fnLabels := rfl

theorem eraseEnums_enterBlock (locals : Array String) :
    (Γ.enterBlock locals).eraseEnums = Γ.eraseEnums.enterBlock locals := rfl
theorem eraseEnums_enterLoop : Γ.enterLoop.eraseEnums = Γ.eraseEnums.enterLoop := rfl
theorem eraseEnums_enterSwitch (k : IntKind) : (Γ.enterSwitch k).eraseEnums = Γ.eraseEnums.enterSwitch k := rfl
theorem eraseEnums_after (s : Stmt) : (Γ.after s).eraseEnums = Γ.eraseEnums.after (s.eraseEnums Γ.prog.enums) := by
  simp only [Env.after, Env.eraseEnums, Live.after_eraseEnums]
theorem eraseEnums_enterStmtExpr (locals : Array String) (body : Array Stmt) :
    (Γ.enterStmtExpr locals body).eraseEnums =
      Γ.eraseEnums.enterStmtExpr locals (body.map (Stmt.eraseEnums Γ.prog.enums)) := by
  simp only [Env.enterStmtExpr, Env.eraseEnums, Array.toList_map, labelsOf_eraseEnums]
theorem eraseEnums_frees_set (fs : List String) :
    ({ Γ with frees := fs } : Env).eraseEnums = { Γ.eraseEnums with frees := fs } := rfl
end Env

/-! ### Locals -/

section
variable (Γ : Env)

theorem LocalVar.find?_eraseEnums (n : String) :
    (Γ.vars.map (LocalVar.eraseEnums Γ.prog.enums)).find? (·.name == n) =
      (Γ.vars.find? (·.name == n)).map (LocalVar.eraseEnums Γ.prog.enums) := by
  rw [List.find?_map]; rfl

theorem isRegVar_eraseEnums (n : String) : isRegVar Γ.eraseEnums n = isRegVar Γ n := by
  simp only [isRegVar, Env.eraseEnums_vars, LocalVar.find?_eraseEnums]
  cases Γ.vars.find? (·.name == n) <;> simp

theorem isRegVarExpr_eraseEnums (x : Expr) :
    isRegVarExpr Γ.eraseEnums (x.eraseEnums Γ.prog.enums) = isRegVarExpr Γ x := by
  rcases x with ⟨n, T, c, l⟩
  cases n <;> try rfl
  rename_i v; cases v <;> try rfl
  simp [isRegVarExpr, isRegVar_eraseEnums]

theorem asmPinOf_eraseEnums (x : Expr) :
    asmPinOf Γ.eraseEnums (x.eraseEnums Γ.prog.enums) = asmPinOf Γ x := by
  have key : ∀ n : String, ((Γ.eraseEnums.vars.find? (·.name == n)).bind fun v => v.asmRegister.map (n, ·)) =
      ((Γ.vars.find? (·.name == n)).bind fun v => v.asmRegister.map (n, ·)) := by
    intro n
    simp only [Env.eraseEnums_vars, LocalVar.find?_eraseEnums]
    cases Γ.vars.find? (·.name == n) <;> simp
  rcases x with ⟨n, T, c, l⟩
  cases n <;> try rfl
  · rename_i v; cases v <;> try rfl
    simp only [asmPinOf]; exact key _
  · rename_i k y fc fe _
    cases k <;> try rfl
    rcases y with ⟨ny, Ty, cy, ly⟩
    cases ny <;> try rfl
    rename_i v; cases v <;> try rfl
    simp only [asmPinOf]; exact key _

theorem asmMentionsOf_eraseEnums (x : Expr) :
    asmMentionsOf Γ.eraseEnums (x.eraseEnums Γ.prog.enums) = asmMentionsOf Γ x := by
  simp only [asmMentionsOf, asmPinOf_eraseEnums]
  have : isRegVar Γ.eraseEnums = isRegVar Γ := funext (isRegVar_eraseEnums Γ)
  rw [this, namesLocalE_eraseEnums]

theorem asmPinOutputs_eraseEnums (a : AsmInfo) (outs : Array Expr) :
    asmPinOutputs Γ.eraseEnums a (outs.map (Expr.eraseEnums Γ.prog.enums)) = asmPinOutputs Γ a outs := by
  simp only [asmPinOutputs, Array.toList_map, List.zip_map_right, List.map_map]
  congr 1; funext ox
  simp [asmPinOf_eraseEnums, asmMentionsOf_eraseEnums]

theorem asmPinInputs_eraseEnums (a : AsmInfo) (ins : Array Expr) :
    asmPinInputs Γ.eraseEnums a (ins.map (Expr.eraseEnums Γ.prog.enums)) = asmPinInputs Γ a ins := by
  simp only [asmPinInputs, Array.toList_map, List.zip_map_right, List.map_map]
  congr 1; funext ix
  simp [asmPinOf_eraseEnums, asmMentionsOf_eraseEnums]

end

end LeanCFrontend.Check
