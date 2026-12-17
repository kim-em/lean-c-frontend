/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Types

/-!
# The libc string and memory builtins

GCC has a builtin `__builtin_F` for each of the string and memory functions
`F` below (GCC manual, *Other Builtins*), with the prototype the C library
gives `F`. The frontend elaborates `__builtin_F(args)` as an ordinary call of
the external function `F` with that prototype (`docs/AST.md`, *Builtins*),
which is what GCC emits when it does not expand the builtin inline.

The set and the prototypes are GCC's, found by probing GCC 11, 13 and 15 as
a black box: a builtin exists when calling it is not an implicit
declaration, and its prototype is the one GCC reports for a conflicting
declaration of `F` (`-Wbuiltin-declaration-mismatch`). `__builtin_memcpy`
is not among them: it has its own node (`Builtin.memcpy`).
-/

namespace LeanCFrontend.Ast

/-- The prototype of the libc function `name` that `__builtin_name` calls,
with `size_t` the integer kind `sizeT`; none for a name that is not one of
these builtins. -/
def libcBuiltinType (sizeT : IntKind) (name : String) : Option FunType :=
  let sz : QualType := .ofType (.int sizeT)
  let i : QualType := .ofType (.int .int)
  let v : QualType := .ofType .void
  let vp : QualType := .ofType (.pointer (.ofType .void))
  let cvp : QualType := .ofType (.pointer (.mk .void { const := true } none))
  let cp : QualType := .ofType (.pointer (.ofType (.int .char)))
  let ccp : QualType := .ofType (.pointer (.mk (.int .char) { const := true } none))
  let f (ret : QualType) (ps : List QualType) : Option FunType := some (.mk ret ps false true)
  match name with
  | "memchr" => f vp [cvp, i, sz]
  | "memcmp" | "bcmp" => f i [cvp, cvp, sz]
  | "memmove" | "mempcpy" => f vp [vp, cvp, sz]
  | "memset" => f vp [vp, i, sz]
  | "bzero" => f v [vp, sz]
  | "bcopy" => f v [cvp, vp, sz]
  | "strlen" => f sz [ccp]
  | "strnlen" => f sz [ccp, sz]
  | "strcmp" | "strcasecmp" => f i [ccp, ccp]
  | "strncmp" | "strncasecmp" => f i [ccp, ccp, sz]
  | "strcpy" | "strcat" | "stpcpy" => f cp [cp, ccp]
  | "strncpy" | "strncat" | "stpncpy" => f cp [cp, ccp, sz]
  | "strchr" | "strrchr" | "index" | "rindex" => f cp [ccp, i]
  | "strstr" | "strpbrk" => f cp [ccp, ccp]
  | "strspn" | "strcspn" => f sz [ccp, ccp]
  | "strdup" => f cp [ccp]
  | "strndup" => f cp [ccp, sz]
  | _ => none

/-- The functions of `libcBuiltinType`, in alphabetical order. -/
def libcBuiltinNames : List String :=
  ["bcmp", "bcopy", "bzero", "index", "memchr", "memcmp", "memmove", "mempcpy", "memset",
   "rindex", "stpcpy", "stpncpy", "strcasecmp", "strcat", "strchr", "strcmp", "strcpy",
   "strcspn", "strdup", "strlen", "strncasecmp", "strncat", "strncmp", "strncpy", "strndup",
   "strnlen", "strpbrk", "strrchr", "strspn", "strstr"]

/-- The `<math.h>` functions `F` whose builtins `__builtin_F`,
`__builtin_Ff` and `__builtin_Fl` have nodes of their own
(`Ast.mathBuiltins`), not calls: `fabs`, the roundings to an integral value
and `copysign`. -/
def mathBuiltinNames : List String :=
  ["fabs", "floor", "ceil", "trunc", "round", "rint", "copysign"]

/-- The prototype of the libc function `name` (`__memcpy_chk`, ...) that the
object size checking builtin `__builtin_name` calls (GCC manual, *Object
Size Checking*), with `size_t` the integer kind `sizeT` and `vaList` the
type of a `va_list` parameter (`__builtin_va_list` adjusted as a
parameter); none for a name that is not one of these builtins. The
prototypes are GCC's, found as for `libcBuiltinType` from the types its
diagnostics expect of each argument, as a black box (GCC 11, 13 and 15).
The `FILE *` builtins (`__builtin___fprintf_chk`, `__builtin___vfprintf_chk`)
are not among them: GCC gives that parameter its own type, which no C
declaration of the function has. -/
def chkBuiltinType (sizeT : IntKind) (vaList : QualType) (name : String) : Option FunType :=
  let sz : QualType := .ofType (.int sizeT)
  let i : QualType := .ofType (.int .int)
  let vp : QualType := .ofType (.pointer (.ofType .void))
  let cvp : QualType := .ofType (.pointer (.mk .void { const := true } none))
  let cp : QualType := .ofType (.pointer (.ofType (.int .char)))
  let ccp : QualType := .ofType (.pointer (.mk (.int .char) { const := true } none))
  let f (ret : QualType) (ps : List QualType) : Option FunType := some (.mk ret ps false true)
  let fv (ret : QualType) (ps : List QualType) : Option FunType := some (.mk ret ps true true)
  match name with
  | "__memcpy_chk" | "__memmove_chk" | "__mempcpy_chk" => f vp [vp, cvp, sz, sz]
  | "__memset_chk" => f vp [vp, i, sz, sz]
  | "__strcpy_chk" | "__stpcpy_chk" | "__strcat_chk" => f cp [cp, ccp, sz]
  | "__strncpy_chk" | "__stpncpy_chk" | "__strncat_chk" => f cp [cp, ccp, sz, sz]
  | "__sprintf_chk" => fv i [cp, i, sz, ccp]
  | "__snprintf_chk" => fv i [cp, sz, i, sz, ccp]
  | "__vsprintf_chk" => f i [cp, i, sz, ccp, vaList]
  | "__vsnprintf_chk" => f i [cp, sz, i, sz, ccp, vaList]
  | "__printf_chk" => fv i [i, ccp]
  | "__vprintf_chk" => f i [i, ccp, vaList]
  | _ => none

/-- The functions of `chkBuiltinType`, in alphabetical order. -/
def chkBuiltinNames : List String :=
  ["__memcpy_chk", "__memmove_chk", "__mempcpy_chk", "__memset_chk", "__printf_chk",
   "__snprintf_chk", "__sprintf_chk", "__stpcpy_chk", "__stpncpy_chk", "__strcat_chk",
   "__strcpy_chk", "__strncat_chk", "__strncpy_chk", "__vprintf_chk", "__vsnprintf_chk",
   "__vsprintf_chk"]

end LeanCFrontend.Ast
