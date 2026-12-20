/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# The calls the builtin lowering generates

The lowering of the atomic operations on objects that are not lock-free
calls the generic `libatomic` helpers (docs/AST.md, *Atomics*), as GCC
does. Those calls are ordinary external calls, and the program may call
the same symbols itself, so the AST marks the calls the lowering made:
`ExprNode.call`'s `generated` (#228, decision 58; docs/AST.md, *Calls the
lowering generates*). `Program.helperSites` lists them; `WellTyped`
requires each to be a direct call of one of `generatedHelpers` with its
type (`Check.generatedCallOK`).
-/

namespace LeanCFrontend.Ast

/-- The generic `libatomic` helpers whose calls the lowering marks as
generated. (`__atomic_is_lock_free`, which the lowering also calls, is not
among them.) -/
def generatedHelpers : List String :=
  ["__atomic_load", "__atomic_store", "__atomic_exchange", "__atomic_compare_exchange"]

/-- The prototype of the generic `libatomic` function `name`, with `size_t`
the integer kind `sizeT` (the libatomic ABI: every argument after the size
is a pointer, the orders are `int`s); none for any other name.
* `void __atomic_load (size_t, void *obj, void *ret, int order)`
* `void __atomic_store (size_t, void *obj, void *val, int order)`
* `void __atomic_exchange (size_t, void *obj, void *val, void *ret, int order)`
* `_Bool __atomic_compare_exchange (size_t, void *obj, void *expected, void *desired, int success, int failure)`
* `_Bool __atomic_is_lock_free (size_t, void *obj)` -/
def libatomicType (sizeT : IntKind) (name : String) : Option FunType :=
  let sz : QualType := .ofType (.int sizeT)
  let vp : QualType := .ofType (.pointer (.ofType .void))
  let i : QualType := .ofType (.int .int)
  let v : QualType := .ofType .void
  let b : QualType := .ofType (.int .bool)
  match name with
  | "__atomic_load" | "__atomic_store" => some (.mk v [sz, vp, vp, i] false true)
  | "__atomic_exchange" => some (.mk v [sz, vp, vp, vp, i] false true)
  | "__atomic_compare_exchange" => some (.mk b [sz, vp, vp, vp, i, i] false true)
  | "__atomic_is_lock_free" => some (.mk b [sz, vp] false true)
  | _ => none

/-- The symbol a direct call's callee names: the decayed designator of a
function, `.var (.global s _)`, or the decayed designator of a function
declared without a prototype converted to a pointer to a prototype (as
the lowering calls a helper the program declares so, `Elab.externCall`);
none for any other callee, among them a function with a prototype
converted to another. -/
def Expr.directCallee? (fn : Expr) : Option String :=
  let designator (g : Expr) : Option String :=
    match g.node with
    | .var (.global s _) => some s
    | _ => none
  match fn.node with
  | .conv .functionDecay g _ _ _ => designator g
  | .conv .pointerToPointer h _ _ _ =>
    match h.node with
    | .conv .functionDecay g _ _ _ =>
      match g.ty.ty with
      | .function f => if f.prototyped then none else designator g
      | _ => none
    | _ => none
  | _ => none

/-- Whether `s` is `h`, or `h` renamed by the linker as an identifier of
internal linkage of a unit (`Link.link`: `h@N`, `N` decimal digits). -/
def isLinkNameOf : List Char → List Char → Bool
  | [], [] => true
  | [], '@' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | c :: h, d :: s => c == d && isLinkNameOf h s
  | _, _ => false

/-- The helper of `generatedHelpers` that the symbol `s` is, itself or as
the linker renames it (`isLinkNameOf`); none for any other symbol. -/
def generatedHelperOf? (s : String) : Option String :=
  generatedHelpers.find? fun h => isLinkNameOf h.toList s.toList

/-- A call the lowering generated (`ExprNode.call` with `generated`). -/
structure HelperSite where
  /-- The symbol of the function whose body has the call. -/
  function : String
  /-- The helper the call names (`Expr.directCallee?`, as
  `generatedHelperOf?` reads it after linking; empty for a callee that is
  not a direct call of a helper, which `WellTyped` refuses). -/
  helper : String
  /-- The position of the call (`Expr.loc`). -/
  loc : SrcPos
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The calls the lowering generated: in the bodies of `functions`, then
in those of `sharedFunctions` (the inline definitions under another name
of a symbol), in order and, in each body, outermost and leftmost first
(`foldS`). -/
def Program.helperSites (p : Program) : Array HelperSite :=
  (p.functions ++ p.sharedFunctions).foldl (init := #[]) fun acc f =>
    match f.body with
    | some b =>
      foldS (fun acc e => match e.node with
          | .call fn _ _ true =>
            acc.push { function := f.symbol, loc := e.loc,
                       helper := (fn.directCallee?.bind generatedHelperOf?).getD "" }
          | _ => acc)
        (fun acc _ => acc) acc b.body
    | none => acc

end LeanCFrontend.Ast
