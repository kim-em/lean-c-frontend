/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Soundness

/-!
# The checker in parts

`WellTyped t p` is the facts about the program as a whole and a judgement
for each object and function. Each has a checker of its own here, sound on
its own, and `wellTyped_of_parts` assembles `WellTyped t p` from them, so
that a proof by reduction of a large frozen program (issue #269) is many
small `decide +kernel`s, which Lean checks in parallel, each in little
memory, rather than one:

* `checkProgramFacts t p`: everything but the objects and functions;
* `checkGlobalsFrom t p i n`, `checkFunctionsFrom t p i n`: the objects
  and functions `i` to `i + n - 1` (and `checkSharedGlobalsFrom`,
  `checkSharedFunctionsFrom`, for the other names of the symbols);
* `GlobalsFrom t p i` and the others: the judgements from `i` on, which
  `globalsFrom_step` extends down by a chunk and `globalsFrom_done` starts
  at the end.

A consumer proves, for a frozen `P` (`docs/INTERFACE.md`, *Proofs by
reduction*):

    theorem facts : checkProgramFacts .x86_64_linux P = true := by decide +kernel
    theorem f0 : checkFunctionsFrom .x86_64_linux P 0 100 = true := by decide +kernel
    theorem f1 : checkFunctionsFrom .x86_64_linux P 100 100 = true := by decide +kernel
    ...
    theorem wt : WellTyped .x86_64_linux P :=
      wellTyped_of_parts facts
        (globalsFrom_step g0 (globalsFrom_done (by decide +kernel)))
        (functionsFrom_step f0 (functionsFrom_step f1 (... (functionsFrom_done (by decide +kernel)))))
        (sharedGlobalsFrom_done (by decide +kernel)) (sharedFunctionsFrom_done (by decide +kernel))

Each part builds the program's symbol table (`programCtx`) again: the
kernel shares no reduction between two declarations.
-/

namespace LeanCFrontend.Check

open LeanCFrontend.Ast

/-- The facts about the program as a whole: `WellTyped` but for the
objects' and functions' judgements. -/
def checkProgramFacts (t : Target) (p : Program) : Bool :=
  (checkProgramPre t p).isOk && (checkSharedNames p).isOk &&
    (checkProgramPost t p (globalTypes t p) (nonVMTypes p)).isOk

/-- The check of an object, as `checkWellTyped` does it. -/
def checkGlobalPart (t : Target) (p : Program) (g : GlobalVar) : Bool :=
  (checkGlobal (programCtx t p (globalTypes t p) (nonVMTypes p)) (threadLocalSymbols p)
    (.ofList (threadLocalSymbols p)) (.ofList (weakUndefinedSymbols p)) (globalTypes t p) (nonVMTypes p)
    g).isOk

/-- The check of a function, as `checkWellTyped` does it. -/
def checkFunctionPart (t : Target) (p : Program) (f : FunctionDecl) : Bool :=
  (checkFunction (programCtx t p (globalTypes t p) (nonVMTypes p)) f).isOk

/-- The elements `i` to `i + n - 1` of a list. -/
def chunk {α : Type} (l : List α) (i n : Nat) : List α := (l.drop i).take n

/-! The checks of a chunk build the program's context once, outside the
predicate (`checkGlobalPart` and `checkFunctionPart` with the context
let-bound, which the compiled code then builds once for the chunk; the
compiler would move it into a function of the entry, rebuilding it for
each, if it were the body of a definition of arity 2). -/

/-- `checkGlobalPart t p` on `xs`, the context built once. -/
def checkGlobalsIn (t : Target) (p : Program) (xs : List GlobalVar) : Bool :=
  let tys := globalTypes t p
  let vms := nonVMTypes p
  let C := programCtx t p tys vms
  let tls := threadLocalSymbols p
  let tlsSet : KSet := .ofList tls
  let weak : KSet := .ofList (weakUndefinedSymbols p)
  xs.all fun g => (checkGlobal C tls tlsSet weak tys vms g).isOk

/-- `checkFunctionPart t p` on `xs`, the context built once. -/
def checkFunctionsIn (t : Target) (p : Program) (xs : List FunctionDecl) : Bool :=
  let C := programCtx t p (globalTypes t p) (nonVMTypes p)
  xs.all fun f => (checkFunction C f).isOk

theorem checkGlobalsIn_eq (t : Target) (p : Program) (xs : List GlobalVar) :
    checkGlobalsIn t p xs = xs.all (checkGlobalPart t p) := rfl

theorem checkFunctionsIn_eq (t : Target) (p : Program) (xs : List FunctionDecl) :
    checkFunctionsIn t p xs = xs.all (checkFunctionPart t p) := rfl

def checkGlobalsFrom (t : Target) (p : Program) (i n : Nat) : Bool :=
  checkGlobalsIn t p (chunk p.globals.toList i n)

def checkFunctionsFrom (t : Target) (p : Program) (i n : Nat) : Bool :=
  checkFunctionsIn t p (chunk p.functions.toList i n)

def checkSharedGlobalsFrom (t : Target) (p : Program) (i n : Nat) : Bool :=
  checkGlobalsIn t p (chunk p.sharedGlobals.toList i n)

def checkSharedFunctionsFrom (t : Target) (p : Program) (i n : Nat) : Bool :=
  checkFunctionsIn t p (chunk p.sharedFunctions.toList i n)

theorem isOk_eq_ok {x : Check} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error _ => simp [Except.isOk, Except.toBool] at h

theorem programFacts_sound {t : Target} {p : Program} (h : checkProgramFacts t p = true) :
    checkProgramPre t p = .ok () ∧ checkSharedNames p = .ok () ∧
      checkProgramPost t p (globalTypes t p) (nonVMTypes p) = .ok () := by
  simp only [checkProgramFacts, Bool.and_eq_true] at h
  exact ⟨isOk_eq_ok h.1.1, isOk_eq_ok h.1.2, isOk_eq_ok h.2⟩

theorem globalPart_sound {t : Target} {p : Program} {g : GlobalVar} (h : checkGlobalPart t p g = true) :
    GlobalWT t p g :=
  checkGlobal_sound (programCtx_valid t p _ _) rfl g (isOk_eq_ok h)

theorem functionPart_sound {t : Target} {p : Program} {f : FunctionDecl}
    (h : checkFunctionPart t p f = true) : FunctionWT t p f :=
  checkFunction_sound (programCtx_valid t p _ _) f (isOk_eq_ok h)

/-! ## Chunks -/

/-- `P` holds for the elements of `l` from `i` on. -/
def AllFrom {α : Type} (P : α → Prop) (l : List α) (i : Nat) : Prop := ∀ x ∈ l.drop i, P x

theorem AllFrom.done {α : Type} {P : α → Prop} {l : List α} {i : Nat} (h : l.length ≤ i) :
    AllFrom P l i := by
  intro x hx
  simp [List.drop_eq_nil_of_le h] at hx

theorem AllFrom.step {α : Type} {P : α → Prop} {c : α → Bool} (hc : ∀ x, c x = true → P x)
    {l : List α} {i n : Nat} (h : (chunk l i n).all c = true) (h' : AllFrom P l (i + n)) :
    AllFrom P l i := by
  intro x hx
  rw [← List.take_append_drop n (l.drop i), List.drop_drop] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hc x (List.all_eq_true.1 h x hx)
  · exact h' x (Nat.add_comm n i ▸ hx)

theorem AllFrom.all {α : Type} {P : α → Prop} {l : List α} (h : AllFrom P l 0) : ∀ x ∈ l, P x :=
  fun x hx => h x (by simpa using hx)

/-- The objects of `p` from `i` on are well typed. -/
abbrev GlobalsFrom (t : Target) (p : Program) (i : Nat) : Prop :=
  AllFrom (GlobalWT t p) p.globals.toList i

abbrev FunctionsFrom (t : Target) (p : Program) (i : Nat) : Prop :=
  AllFrom (FunctionWT t p) p.functions.toList i

abbrev SharedGlobalsFrom (t : Target) (p : Program) (i : Nat) : Prop :=
  AllFrom (GlobalWT t p) p.sharedGlobals.toList i

abbrev SharedFunctionsFrom (t : Target) (p : Program) (i : Nat) : Prop :=
  AllFrom (FunctionWT t p) p.sharedFunctions.toList i

variable {t : Target} {p : Program}

theorem globalsFrom_done {i : Nat} (h : p.globals.size ≤ i) : GlobalsFrom t p i :=
  AllFrom.done (by simpa using h)

theorem functionsFrom_done {i : Nat} (h : p.functions.size ≤ i) : FunctionsFrom t p i :=
  AllFrom.done (by simpa using h)

theorem sharedGlobalsFrom_done {i : Nat} (h : p.sharedGlobals.size ≤ i) : SharedGlobalsFrom t p i :=
  AllFrom.done (by simpa using h)

theorem sharedFunctionsFrom_done {i : Nat} (h : p.sharedFunctions.size ≤ i) :
    SharedFunctionsFrom t p i :=
  AllFrom.done (by simpa using h)

theorem globalsFrom_step {i n : Nat} (h : checkGlobalsFrom t p i n = true)
    (h' : GlobalsFrom t p (i + n)) : GlobalsFrom t p i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

theorem functionsFrom_step {i n : Nat} (h : checkFunctionsFrom t p i n = true)
    (h' : FunctionsFrom t p (i + n)) : FunctionsFrom t p i :=
  AllFrom.step (fun _ => functionPart_sound) h h'

theorem sharedGlobalsFrom_step {i n : Nat} (h : checkSharedGlobalsFrom t p i n = true)
    (h' : SharedGlobalsFrom t p (i + n)) : SharedGlobalsFrom t p i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

theorem sharedFunctionsFrom_step {i n : Nat} (h : checkSharedFunctionsFrom t p i n = true)
    (h' : SharedFunctionsFrom t p (i + n)) : SharedFunctionsFrom t p i :=
  AllFrom.step (fun _ => functionPart_sound) h h'

/-- **The compositional entry**: `WellTyped t p` from the facts about the
program as a whole and the judgements of its objects and functions (each
list from its start, `GlobalsFrom t p 0` and so on). -/
theorem wellTyped_of_parts (hF : checkProgramFacts t p = true) (hg : GlobalsFrom t p 0)
    (hf : FunctionsFrom t p 0) (hsg : SharedGlobalsFrom t p 0) (hsf : SharedFunctionsFrom t p 0) :
    WellTyped t p :=
  let ⟨hpre, hn, hpost⟩ := programFacts_sound hF
  wellTyped_of_facts hpre hn hpost hg.all hf.all hsg.all hsf.all

end LeanCFrontend.Check
