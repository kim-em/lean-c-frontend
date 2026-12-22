/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# A program as a header program and a tail (issue #409)

A translation unit that includes a header, elaborated, is the program of
the header alone (the *header program* `H`) followed by the unit's own
declarations: the same type tables and target, and each of `H`'s lists
followed by more entries. `Program.extend H t` is that program for the
tail `t`; `Program.tailOf? H u` finds the tail of `u` when `u` is
`H.extend t` for one (and says why not otherwise). The embedder freezes
such a unit as `H.extend t`, with `H` a constant of its own
(`docs/INTERFACE.md`, *Units on a header program*), so that its proofs
concern the tail only (`LeanCFrontend.Check.Header`).
-/

namespace LeanCFrontend.Ast

/-- What a translation unit adds to a header program: the entries after
the header program's in each of the program's lists. The type tables,
target and embedder builtins are the header program's. -/
structure Tail where
  globals : Array GlobalVar := #[]
  functions : Array FunctionDecl := #[]
  strings : Array StringData := #[]
  typedefs : Array (String × QualType) := #[]
  fileAsms : Array FileAsm := #[]
  pragmas : Array Pragma := #[]
  sharedGlobals : Array GlobalVar := #[]
  sharedFunctions : Array FunctionDecl := #[]
  /-- The unit's uses (`Program.usedExternals`), all of them: a sorted set,
  not a list the header program's continue, so it replaces theirs (the
  uses of the header's own code are among the unit's). -/
  usedExternals : Array String := #[]
  /-- The order of the unit's positions (`Program.sections`, #402): the
  unit's own, which replaces the header program's. -/
  sections : Array (String × Nat) := #[]
  deriving Repr, Inhabited, BEq

/-- The program `p` followed by the tail `t`: `p`'s target, type tables and
embedder builtins, and each of `p`'s lists followed by `t`'s, and `t`'s uses and sections (`Tail.usedExternals`, `Tail.sections`). (The arrays
are built from their lists, which the kernel reduces to `p`'s list
followed by `t`'s without walking either.) -/
def Program.extend (p : Program) (t : Tail) : Program :=
  { p with
    globals := ⟨p.globals.toList ++ t.globals.toList⟩
    functions := ⟨p.functions.toList ++ t.functions.toList⟩
    strings := ⟨p.strings.toList ++ t.strings.toList⟩
    typedefs := ⟨p.typedefs.toList ++ t.typedefs.toList⟩
    fileAsms := ⟨p.fileAsms.toList ++ t.fileAsms.toList⟩
    pragmas := ⟨p.pragmas.toList ++ t.pragmas.toList⟩
    sharedGlobals := ⟨p.sharedGlobals.toList ++ t.sharedGlobals.toList⟩
    sharedFunctions := ⟨p.sharedFunctions.toList ++ t.sharedFunctions.toList⟩
    usedExternals := t.usedExternals
    sections := t.sections }

@[simp] theorem Program.extend_target (p : Program) (t : Tail) : (p.extend t).target = p.target := rfl
@[simp] theorem Program.extend_composites (p : Program) (t : Tail) :
    (p.extend t).composites = p.composites := rfl
@[simp] theorem Program.extend_enums (p : Program) (t : Tail) : (p.extend t).enums = p.enums := rfl
@[simp] theorem Program.extend_builtins (p : Program) (t : Tail) : (p.extend t).builtins = p.builtins := rfl
@[simp] theorem Program.extend_globals (p : Program) (t : Tail) :
    (p.extend t).globals.toList = p.globals.toList ++ t.globals.toList := rfl
@[simp] theorem Program.extend_functions (p : Program) (t : Tail) :
    (p.extend t).functions.toList = p.functions.toList ++ t.functions.toList := rfl
@[simp] theorem Program.extend_strings (p : Program) (t : Tail) :
    (p.extend t).strings.toList = p.strings.toList ++ t.strings.toList := rfl
@[simp] theorem Program.extend_typedefs (p : Program) (t : Tail) :
    (p.extend t).typedefs.toList = p.typedefs.toList ++ t.typedefs.toList := rfl
@[simp] theorem Program.extend_fileAsms (p : Program) (t : Tail) :
    (p.extend t).fileAsms.toList = p.fileAsms.toList ++ t.fileAsms.toList := rfl
@[simp] theorem Program.extend_sharedGlobals (p : Program) (t : Tail) :
    (p.extend t).sharedGlobals.toList = p.sharedGlobals.toList ++ t.sharedGlobals.toList := rfl
@[simp] theorem Program.extend_sharedFunctions (p : Program) (t : Tail) :
    (p.extend t).sharedFunctions.toList = p.sharedFunctions.toList ++ t.sharedFunctions.toList := rfl

end LeanCFrontend.Ast
