/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend.Ast.Types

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

namespace CFrontend.Ast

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

end CFrontend.Ast
