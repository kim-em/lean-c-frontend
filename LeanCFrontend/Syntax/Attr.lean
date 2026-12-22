/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Syntax.Cst

/-!
# The arguments GCC 14 accepts for the attributes it knows

The numbers of arguments of GNU attributes, and the checks of the C23
attribute syntax that GCC 14 makes wherever an attribute is written, for
the parser (statements, whose attributes it drops) and the elaborator
(#376).
-/

namespace LeanCFrontend.Syntax

/-- `__name__` is the same attribute as `name`. -/
def normAttrName (n : String) : String :=
  if n.length > 4 && n.startsWith "__" && n.endsWith "__" then
    String.ofList ((n.toList.drop 2).take (n.length - 4))
  else n

/-- Whether the attributes `attrs` of a null statement make it a
statement of its own in GCC 14 (black-box tests, #457): `fallthrough`
(`__attribute__((fallthrough))`, `[[fallthrough]]`, `[[gnu::fallthrough]]`)
or GNU `assume` (`__attribute__((assume(e)))`, `[[gnu::assume(e)]]`, but
not `[[assume(e)]]`), with any others; GCC ignores the rest (`[[]]`,
`__attribute__((hot))`, `[[maybe_unused]]`, `[[clang::fallthrough]]`).
Such a statement after the value of a statement expression ends it, as an
expression statement of type `void` would: `({ 1L;
__attribute__((fallthrough)); })` is `void`, `({ 1L; [[]]; })` a
`long`. -/
def attrsMakeStmt (attrs : Array Attribute) : Bool :=
  attrs.any fun a => match a with
    | .mk _ ns name _ std =>
    let n := normAttrName name
    let gnuNs := ns == some "gnu" || ns == some "__gnu__"
    (n == "fallthrough" && (!std || ns.isNone || gnuNs)) || (n == "assume" && (!std || gnuNs))

/-- The numbers of arguments GCC 14 accepts for the GNU attributes it
knows on every target: `(name, least, most)`, `none` for no limit. GCC
rejects any other count, with "wrong number of arguments specified for
'NAME' attribute" (#376). Found by black-box tests on x86-64 (GCC 14)
and AArch64 (GCC 15), on a function, an object and a structure, with
each count from 0 to 6 and 12: the names are those among the identifiers
in the strings of GCC's `cc1` that GCC takes as an attribute with a
limited number of arguments (it reports a wrong number for 13 arguments
or for none), each on both targets. Writing no parentheses and writing
empty ones are both 0 arguments. `x86AttrArities` has the x86-64 ones; the
other target-specific attributes (`ms_abi`, `regparm`, `interrupt`, ...)
are rejected whatever their arguments (`Elab.rejectedAttrs`). With them
`assume`, one argument, which GCC 14 counts on a declaration, a member, a
label and a null statement (and not on another statement or a declaration
that declares nothing, where it ignores it; black-box tests, #520). -/
def gnuAttrArities : List (String × Nat × Option Nat) :=
  (["noreturn", "packed", "weak", "used", "unused", "always_inline", "noinline", "gnu_inline",
    "transparent_union", "common", "nocommon", "pure", "const", "returns_twice",
    "warn_unused_result", "cold", "hot", "may_alias", "nothrow", "leaf", "returns_nonnull",
    "noclone", "noipa", "flatten", "artificial", "externally_visible", "no_reorder", "nonstring",
    "designated_init", "fallthrough", "no_instrument_function", "no_sanitize_address", "noplt",
    "retain", "no_stack_protector", "stack_protect", "uninitialized", "no_icf", "warn_unused",
    "tainted_args", "noinit", "persistent", "no_split_stack", "no_profile_instrument_function",
    "no_stack_limit", "expected_throw", "nocf_check", "indirect_return",
    "no_address_safety_analysis", "no_sanitize_coverage", "no_sanitize_thread",
    "no_sanitize_undefined", "objc_root_class", "transaction_callable",
    "transaction_may_cancel_outer", "transaction_pure", "transaction_safe",
    "transaction_safe_dynamic", "transaction_unsafe", "vector_mask", "volatile"].map (·, 0, some 0)) ++
  (["aligned", "strub", "constructor", "destructor", "weakref", "deprecated", "unavailable",
    "sentinel", "warn_if_not_aligned", "simd"].map (·, 0, some 1)) ++
  (["malloc", "hardbool"].map (·, 0, some 2)) ++
  (["section", "alias", "visibility", "mode", "tls_model", "vector_size",
    "scalar_storage_order", "ifunc", "cleanup", "copy", "alloc_align", "format_arg", "error",
    "warning", "zero_call_used_regs", "null_terminated_string_arg", "strict_flex_array",
    "fd_arg", "fd_arg_read", "fd_arg_write", "objc_nullability", "signed_bool_precision",
    "target_version", "transaction_wrap", "assume"].map
    (·, 1, some 1)) ++
  (["alloc_size", "assume_aligned", "patchable_function_entry"].map (·, 1, some 2)) ++
  [("access", 1, some 3), ("format", 3, some 3), ("nonnull", 0, none)] ++
  (["target", "target_clones", "symver", "optimize", "no_sanitize"].map (·, 1, none))

/-- The GNU attributes that GCC 14 knows on x86-64 only, with their
numbers of arguments, as in `gnuAttrArities` (on AArch64 GCC ignores
them as unknown). -/
def x86AttrArities : List (String × Nat × Option Nat) :=
  [("callee_pop_aggregate_return", 1, some 1), ("fentry_name", 1, some 1),
   ("fentry_section", 1, some 1), ("ms_hook_prologue", 0, some 0),
   ("nodirect_extern_access", 0, some 0)]

/-- The numbers of arguments GCC 14 accepts for the GNU attribute `n`
(normalised), on x86-64 when `x86` (`gnuAttrArities`, `x86AttrArities`). -/
def gnuAttrArity? (n : String) (x86 : Bool) : Option (Nat × Option Nat) :=
  (gnuAttrArities.find? (·.1 == n)).map (·.2) <|>
    if x86 then (x86AttrArities.find? (·.1 == n)).map (·.2) else none

/-- The standard attributes that take no arguments. -/
def noArgStdAttrs : List String := ["noreturn", "_Noreturn", "maybe_unused", "fallthrough"]

/-- The error GCC 14 reports for the arguments of a C23 attribute
`[[ns::name(args)]]` wherever it is written, before it decides whether
the attribute applies (even on a statement, where it is then ignored):
arguments to one that takes none ("'n' attribute does not take any
arguments": the standard ones of `noArgStdAttrs`, and the `gnu::` ones
that take none), and empty parentheses on a `gnu::` attribute or on
`deprecated` or `nodiscard` ("parentheses must be omitted if attribute
argument list is empty", also for `gnu::assume`). Counts beyond these
are checked where GCC processes the attribute. -/
def c23AttrSyntaxError? (ns : Option String) (name : String) (args : AttrArgs) (x86 : Bool) :
    Option String :=
  let n := normAttrName name
  let empty := match args with
    | .exprs es => es.isEmpty
    | .tokens ts => ts.isEmpty
    | .none => false
  if args matches .none then none
  else if ns == some "gnu" || ns == some "__gnu__" then
    match gnuAttrArity? n x86 with
    | some (_, some 0) => some s!"'{n}' attribute does not take any arguments"
    | some _ => if empty then some "parentheses must be omitted if attribute argument list is empty" else none
    | none => none
  else if ns.isNone then
    if noArgStdAttrs.contains n then some s!"'{n}' attribute does not take any arguments"
    else if (n == "deprecated" || n == "nodiscard") && empty then
      some "parentheses must be omitted if attribute argument list is empty"
    else none
  else none

/-- The x86-64 attributes GCC 14 knows besides those of `gnuAttrArities`
and `x86AttrArities`, which the frontend rejects wherever they apply
(`Elab.rejectedAttrs`); on AArch64 GCC ignores them as unknown (black-box
tests, #548). -/
def x86OtherAttrs : List String :=
  ["ms_abi", "sysv_abi", "regparm", "stdcall", "fastcall", "thiscall", "cdecl", "ms_struct",
   "gcc_struct", "interrupt", "naked", "sseregparm", "force_align_arg_pointer",
   "no_caller_saved_registers", "no_callee_saved_registers", "indirect_branch",
   "function_return"]

/-- Whether GCC 14 knows the GNU attribute `n` (normalised), on x86-64 when
`x86`. -/
def gnuAttrKnown (n : String) (x86 : Bool) : Bool :=
  (gnuAttrArity? n x86).isSome || (x86 && x86OtherAttrs.contains n)

/-- The GNU attributes whose first argument GCC 14 takes as an identifier
when it is one, and does not type (`mode (DI)`, `format (printf, 1, 2)`,
`cleanup (f)`, `access (read_only, 1)`; black-box tests, #548). -/
def identFirstAttrs : List String := ["access", "cleanup", "format", "mode"]

/-- The arguments, with their indices, that GCC 14 types of the attribute
`a` where it ignores it (on x86-64 when `x86`): on a statement or a label
(`__attribute__((hot (missing)));` is an error, "'missing' undeclared"),
before the tag of a structure, union or enumeration specifier without a
body, and alone in a parameter list (`Params.empty`). Those of a GNU
attribute GCC knows (`gnuAttrKnown`; `__attribute__` or `[[gnu::...]]`,
when its C23 syntax is right, `c23AttrSyntaxError?`), but for a first
argument that is an identifier of one of `identFirstAttrs`; none of an
attribute GCC does not know (`foo (missing)`) or a standard one. Their
number is not checked there (#548). -/
def ignoredAttrArgs (a : Attribute) (x86 : Bool) : Array (Nat × Expr) :=
  let .mk _ ns name args std := a
  let n := normAttrName name
  if std && !(ns == some "gnu" || ns == some "__gnu__") then #[]
  else if std && (c23AttrSyntaxError? ns name args x86).isSome then #[]
  else if !gnuAttrKnown n x86 then #[]
  else match args with
    | .exprs es => Id.run do
      let mut out := #[]
      for h : i in [0:es.size] do
        let e := es[i]
        if i == 0 && identFirstAttrs.contains n && e matches .ident .. then continue
        out := out.push (i, e)
      return out
    | _ => #[]

end LeanCFrontend.Syntax
