/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# Elaboration profiles

A profile names feature classes that a consumer does not support. The
elaborator rejects each use of a rejected class with an ordinary error
diagnostic, `profile.NAME`, and the preprocessors (both of them) see the
matching predefined macros (`__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__`,
`__STDC_NO_COMPLEX__`, no `__SIZEOF_INT128__`, no `__STDC_IEC_559__`, no
`__GCC_ATOMIC_*` and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N`, and the
frontend's own `__LEAN_C_FRONTEND_NO_LONG_DOUBLE__` and
`__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__`) and feature queries (`__has_builtin`
0 for the libc builtins and for the alloca builtins,
`__has_extension(c_atomic)` 0). One
class, `annex-f`, has no construct to reject and changes only the macros. `docs/INTERFACE.md`,
*Elaboration profiles*, says exactly what each class covers.
-/

namespace LeanCFrontend

/-- A feature class that a profile can reject. -/
inductive ProfileFeature where
  /-- GNU statement expressions `({ ... })`. -/
  | stmtExpr
  /-- A `case` or `default` label that is not directly in the top-level
  statement list of its `switch` body (possibly after other labels). -/
  | unstructuredSwitch
  /-- Variable length arrays and every variably modified type. -/
  | vla
  /-- `_Atomic` (qualifier and specifier) and the atomic builtins, so also
  `<stdatomic.h>`. -/
  | atomics
  /-- `_Thread_local`, `thread_local` and `__thread`. -/
  | threadLocal
  /-- `_Complex`, imaginary constants and `__builtin_complex`, so also
  `<complex.h>`. -/
  | complex
  /-- `__int128`, `__int128_t`, `__uint128_t` and every other way to get
  those types. -/
  | int128
  /-- `long double` in every type position written in the program
  (declarations, casts, `sizeof` and `_Alignof` operands, compound
  literals, `_Generic` associations), on every target, and every value of
  type `long double` (#79). Without the profile, values are supported on a
  target whose `long double` is binary64 (`x86_64-linux-ldbl64`, GCC's
  `-mlong-double-64`), x87 extended (`x86_64-linux`) or binary128
  (`aarch64-linux`) (`Target.floatSupported`); on any other they are
  always rejected, with `unsupported.long-double`. -/
  | longDouble
  /-- `_BitInt` (always rejected, with `unsupported.bitint`, until it is
  supported). -/
  | bitInt
  /-- `__builtin_memcpy` whose size is not an integer constant expression. -/
  | memcpyNonConstant
  /-- Assembler names (GCC's asm labels, `int f(void) __asm__("g");`) on the
  declarations written in the program; those of system headers (glibc's
  `__REDIRECT`) are not rejected. -/
  | asmLabel
  /-- GCC's explicit register variables, local
  (`register long r __asm__("r10");`, `LocalVar.asmRegister`) and global
  (always rejected, with `unsupported.global-register`). -/
  | registerVariable
  /-- A cast to a type that is neither scalar nor `void` (C11 6.5.4p2): the
  cast of a structure or union to its own type, which GCC accepts, and the
  cast to a union type (GCC's extension, never supported: `expr.cast`
  without the profile). -/
  | nonscalarCast
  /-- GCC's types of bit-field widths as `sizeof`, `_Alignof`, `typeof`,
  `__auto_type` and `_Generic` see them: an operand whose type is an
  `IntKind.bits` kind, or which is a bit-field value whose type (GCC's type
  of the field) is not the field's declared type. -/
  | bitFieldType
  /-- GCC's `mode` attribute where it changes the type it applies to
  (`int x __attribute__((mode(DI)))`, a `long`; `double d
  __attribute__((mode(SF)))`, a `float`; `long long y
  __attribute__((mode(DI)))`, a `long`), on declarations, members,
  parameters and typedefs (#114). One that gives the type it applies to
  (`int z __attribute__((mode(SI)))`) is not rejected. -/
  | modeAttr
  /-- The machine-specific constraint letters of `asm` operands (GCC
  manual, *Machine Constraints*), as written: on x86-64 the register
  classes `a`, `b`, `c`, `d`, `S`, `D`, `q` and `x` and the immediate
  `N`; on AArch64 the register class `x` (#114). The generic letters `r`,
  `m`, `i`, `n` and the matching digits stay accepted. -/
  | machineConstraint
  /-- GCC's libc string and memory builtins (`__builtin_strlen`,
  `__builtin_memset`, ..., `Ast.libcBuiltinNames`; #106) and its checking
  builtins (`__builtin___memcpy_chk`, ..., `Ast.chkBuiltinNames`, calls of
  glibc's `__memcpy_chk` and the rest; #100), which are then unknown
  builtins: `__has_builtin` is 0 for them, and a call of one is rejected
  (#114). `__builtin_memcpy` is not among them (`memcpy`). -/
  | libcBuiltin
  /-- The claim of Annex F (IEC 60559) conformance, `__STDC_IEC_559__`. No
  construct of the program is rejected: the class only changes the
  predefined macros (no `__STDC_IEC_559__`, and `__GCC_IEC_559` and
  `__GCC_IEC_559_COMPLEX` 0), for a consumer whose semantics differ from
  Annex F (such as an out-of-range floating-to-integer conversion that is
  undefined, C11 6.3.1.4p1, rather than unspecified with `FE_INVALID`,
  F.4). -/
  | annexF
  /-- A tag body (`struct`, `union` or `enum` with `{`) that the
  elaborator declares out of source order: in the arguments of the atomic
  builtins, and in the operands of `__builtin_va_start` after the first
  (which C23 discards) (`Syntax.NestedTags`). A stopgap of #347, whose
  other positions the elaborator now gets right. -/
  | nestedTagBody
  /-- Formerly a stopgap of #347: a block-scope array of unknown size whose
  initialiser's designators name it. The elaborator now types such an
  initialiser with the array in scope (C11 6.2.1p7), so the class rejects
  nothing; it is kept so that `--reject=array-self-init` still parses. -/
  | arraySelfInit
  /-- GCC's `__builtin_alloca`, `__builtin_alloca_with_align` and
  `__builtin_alloca_with_align_and_max`, and in the GNU dialects the calls
  of `alloca` that GCC treats as the builtin (glibc's `<alloca.h>` defines
  `alloca` as `__builtin_alloca`): storage that lives until the function
  returns (#365). `__has_builtin` is 0 for the three builtins. -/
  | alloca
  /-- GNU `__alignof__` of an indirection whose value depends on how GCC
  folds its pointer operand, or of an expression whose value depends on
  whether GCC gives it an aligned type, in ways the frontend does not
  follow (#356): always rejected, with `unsupported.alignof-expr` (docs/AST.md,
  *Operators*, `alignofType`). -/
  | alignofExpr
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace ProfileFeature

/-- Every feature class, in the order of `docs/INTERFACE.md`. -/
def all : Array ProfileFeature :=
  #[.stmtExpr, .unstructuredSwitch, .vla, .atomics, .threadLocal, .complex, .int128, .longDouble,
    .bitInt, .memcpyNonConstant, .asmLabel, .registerVariable, .nonscalarCast, .bitFieldType,
    .modeAttr, .machineConstraint, .libcBuiltin, .annexF, .nestedTagBody, .arraySelfInit, .alloca,
    .alignofExpr]

/-- The class's name: in `--reject=`, in the JSON form of an environment,
and in its diagnostic's identifier (`profile.NAME`). -/
def name : ProfileFeature → String
  | .stmtExpr => "stmt-expr"
  | .unstructuredSwitch => "switch"
  | .vla => "vla"
  | .atomics => "atomics"
  | .threadLocal => "thread-local"
  | .complex => "complex"
  | .int128 => "int128"
  | .longDouble => "long-double"
  | .bitInt => "bitint"
  | .memcpyNonConstant => "memcpy"
  | .asmLabel => "asm-label"
  | .registerVariable => "register-variable"
  | .nonscalarCast => "nonscalar-cast"
  | .bitFieldType => "bit-field-type"
  | .modeAttr => "mode"
  | .machineConstraint => "machine-constraint"
  | .libcBuiltin => "libc-builtin"
  | .annexF => "annex-f"
  | .nestedTagBody => "nested-tag-body"
  | .arraySelfInit => "array-self-init"
  | .alloca => "alloca"
  | .alignofExpr => "alignof-expr"

instance : ToString ProfileFeature := ⟨name⟩

def ofName? (s : String) : Option ProfileFeature := all.find? (·.name == s)

/-- The identifier of the diagnostic that rejects a use of the class. -/
def diagId (f : ProfileFeature) : String := "profile." ++ f.name

/-- What the class is, for messages. -/
def description : ProfileFeature → String
  | .stmtExpr => "statement expressions"
  | .unstructuredSwitch => "case and default labels outside the top level of the switch body"
  | .vla => "variable length arrays and variably modified types"
  | .atomics => "atomic types and operations"
  | .threadLocal => "thread-local storage"
  | .complex => "complex types"
  | .int128 => "__int128"
  | .longDouble => "long double"
  | .bitInt => "_BitInt"
  | .memcpyNonConstant => "__builtin_memcpy with a size that is not an integer constant expression"
  | .asmLabel => "assembler names on declarations"
  | .registerVariable => "explicit register variables"
  | .nonscalarCast => "casts to a type that is neither scalar nor void"
  | .bitFieldType => "GCC's types of bit-field widths"
  | .modeAttr => "mode attributes that change the type"
  | .machineConstraint => "machine-specific asm constraint letters"
  | .libcBuiltin => "GCC's libc string, memory and checking builtins"
  | .annexF => "conformance to Annex F (IEC 60559 floating-point arithmetic)"
  | .nestedTagBody => "structure, union and enumeration bodies in nested positions"
  | .arraySelfInit => "nothing (formerly arrays of inferred length whose initializer names the array)"
  | .alloca => "__builtin_alloca and its variants"
  | .alignofExpr => "__alignof__ whose value depends on how GCC folds or types its operand"

end ProfileFeature

/-- An elaboration profile: the feature classes it rejects. The default
rejects nothing. -/
structure Profile where
  /-- The rejected classes, without duplicates, in `ProfileFeature.all`
  order (`Profile.ofList` normalises). -/
  rejected : Array ProfileFeature := #[]
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Profile

/-- The profile rejecting exactly the classes in `fs`. -/
def ofList (fs : List ProfileFeature) : Profile :=
  { rejected := ProfileFeature.all.filter fs.contains }

/-- The profile rejecting every class. -/
def rejectAll : Profile := { rejected := ProfileFeature.all }

/-- Whether the profile rejects `f`. -/
def rejects (p : Profile) (f : ProfileFeature) : Bool := p.rejected.contains f

/-- Also reject `fs`. -/
def add (p : Profile) (fs : List ProfileFeature) : Profile := ofList (p.rejected.toList ++ fs)

/-- Parse the argument of `--reject=`: names separated by commas, or `all`. -/
def parseNames (s : String) : Except String (List ProfileFeature) := do
  let mut out := []
  for n in s.splitOn "," do
    if n == "all" then out := out ++ ProfileFeature.all.toList
    else match ProfileFeature.ofName? n with
      | some f => out := out ++ [f]
      | none =>
        throw s!"unknown feature class '{n}' (expected all or one of \
          {", ".intercalate (ProfileFeature.all.toList.map (·.name))})"
  return out

/-- The message of the diagnostic for a use of `f`. -/
def message (f : ProfileFeature) (what : String := "") : String :=
  let w := if what.isEmpty then "" else s!" ({what})"
  s!"the elaboration profile rejects {f.description}{w}"

end Profile

end LeanCFrontend
