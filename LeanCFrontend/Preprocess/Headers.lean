/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Version

/-!
# The frontend's own headers

Headers that this frontend supplies itself, in place of the host's, because
the host's version cannot be preprocessed for this frontend (see
`docs/PREPROCESSING.md`, *The frontend's headers*). They are written into a
cache directory, which the external preprocessor searches as a system
directory after the `C_INCLUDE_PATH` directories and before the host
compiler's own search list (as a compiler's builtin headers are).

* `<float.h>` and `<limits.h>`: the host compiler's (`#include_next`),
  with `FLT_ROUNDS` the constant 1 (Clang's uses `__builtin_flt_rounds`)
  and no `BITINT_MAXWIDTH` (Clang's defines it in C23 even without
  `_BitInt`).
* `<stdarg.h>`: the host compiler's, with C23's `va_start(ap, ...)` as
  `__builtin_va_start(ap, 0)` (GCC 15's uses `__builtin_c23_va_start`).
* `<stddef.h>`: the host compiler's, with C23's `nullptr_t` where the host's
  has none (GCC 11, Clang 15).
* `<tgmath.h>`: glibc's version needs either `__builtin_tgmath` (GCC 8 and
  later), or a GNU C version that also makes glibc declare `_Float128`, and
  complex types, none of which this frontend accepts. This one is written
  from C11 7.25 with generic selections (C11 6.5.1.1), for real arguments.
-/

namespace LeanCFrontend.Headers

/-- The text of `<tgmath.h>`. -/
def tgmath : String := r##"/* Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <tgmath.h> for lean-c-frontend: the type-generic macros of C11 and C17
   7.25, for real floating and integer arguments.

   The frontend predefines __STDC_NO_COMPLEX__, so there are no complex
   types (C11 6.10.8.3) and <complex.h> is not included; the macros of
   7.25p4 select among the real functions of <math.h> only, and those of
   7.25p6 (carg, cimag, conj, cproj, creal) are not defined.

   For each generic parameter, an argument of type long double selects the
   function with suffix l; otherwise an argument of type double or of an
   integer type selects the function without suffix; otherwise (all the
   arguments are float) the function with suffix f (7.25p3). The selection
   is a generic selection (6.5.1.1), whose controlling expressions are not
   evaluated, so each argument is evaluated exactly once. */

#ifndef __LEAN_CFRONT_TGMATH_H
#define __LEAN_CFRONT_TGMATH_H 1

#include <math.h>

/* A constant whose type stands for the type that the argument X
   determines: int for float, long for double and the integer types, and
   long long for long double. These are integer constants, so the dispatch
   never involves a value of a floating type, and in particular no long
   double value when no argument is long double (the frontend rejects long
   double values; docs/PREPROCESSING.md). The usual arithmetic conversions
   on these constants give the constant for several arguments (the one of
   the highest rank: long long if any argument is long double, otherwise
   long if any is double or of an integer type, otherwise int), so each
   argument appears once in the controlling expression and once in the
   call. long and long long are distinct types even where they have the
   same representation, and a generic selection tells them apart.

   Each argument therefore appears twice in the expansion, which is the
   fewest possible in C11 and C17: a generic selection does not evaluate
   its controlling expression, so the value needs a second occurrence, and
   neither standard has a declaration whose type is inferred from its
   initialiser that could hold it. A nested call such as sin(sin(x))
   doubles the text of the inner call at each level; the frontend limits
   the size of the preprocessed text (docs/PREPROCESSING.md).

   Every macro below passes each argument, to these helpers and to the
   selected function, in parentheses, so that an argument whose expansion
   contains a comma that is not inside parentheses (a compound literal,
   (struct s){1, 2}.a, or a comma expression, f(), 1.0f, from a macro) is
   still one argument of the helper when the helper's invocation is
   rescanned, and one argument of the function. */
#define __lean_cfront_tg_w(X) _Generic((X), float: 0, long double: 0LL, default: 0L)

/* The function F, F##f or F##l for the type that the constant W stands for. */
#define __lean_cfront_tg(F, W) _Generic((W), int: F##f, long long: F##l, default: F)
#define __lean_cfront_tg_1(F, X) _Generic((X), float: F##f, long double: F##l, default: F)
#define __lean_cfront_tg_2(F, X, Y) \
  __lean_cfront_tg(F, __lean_cfront_tg_w(X) + __lean_cfront_tg_w(Y))
#define __lean_cfront_tg_3(F, X, Y, Z) \
  __lean_cfront_tg(F, __lean_cfront_tg_w(X) + __lean_cfront_tg_w(Y) + __lean_cfront_tg_w(Z))

/* 7.25p4: the functions of <math.h> that have complex counterparts. */
#define acos(X) __lean_cfront_tg_1(acos, (X))((X))
#define asin(X) __lean_cfront_tg_1(asin, (X))((X))
#define atan(X) __lean_cfront_tg_1(atan, (X))((X))
#define acosh(X) __lean_cfront_tg_1(acosh, (X))((X))
#define asinh(X) __lean_cfront_tg_1(asinh, (X))((X))
#define atanh(X) __lean_cfront_tg_1(atanh, (X))((X))
#define cos(X) __lean_cfront_tg_1(cos, (X))((X))
#define sin(X) __lean_cfront_tg_1(sin, (X))((X))
#define tan(X) __lean_cfront_tg_1(tan, (X))((X))
#define cosh(X) __lean_cfront_tg_1(cosh, (X))((X))
#define sinh(X) __lean_cfront_tg_1(sinh, (X))((X))
#define tanh(X) __lean_cfront_tg_1(tanh, (X))((X))
#define exp(X) __lean_cfront_tg_1(exp, (X))((X))
#define log(X) __lean_cfront_tg_1(log, (X))((X))
#define pow(X, Y) __lean_cfront_tg_2(pow, (X), (Y))((X), (Y))
#define sqrt(X) __lean_cfront_tg_1(sqrt, (X))((X))
#define fabs(X) __lean_cfront_tg_1(fabs, (X))((X))

/* 7.25p5: the functions of <math.h> without complex counterparts. */
#define atan2(X, Y) __lean_cfront_tg_2(atan2, (X), (Y))((X), (Y))
#define cbrt(X) __lean_cfront_tg_1(cbrt, (X))((X))
#define ceil(X) __lean_cfront_tg_1(ceil, (X))((X))
#define copysign(X, Y) __lean_cfront_tg_2(copysign, (X), (Y))((X), (Y))
#define erf(X) __lean_cfront_tg_1(erf, (X))((X))
#define erfc(X) __lean_cfront_tg_1(erfc, (X))((X))
#define exp2(X) __lean_cfront_tg_1(exp2, (X))((X))
#define expm1(X) __lean_cfront_tg_1(expm1, (X))((X))
#define fdim(X, Y) __lean_cfront_tg_2(fdim, (X), (Y))((X), (Y))
#define floor(X) __lean_cfront_tg_1(floor, (X))((X))
#define fma(X, Y, Z) __lean_cfront_tg_3(fma, (X), (Y), (Z))((X), (Y), (Z))
#define fmax(X, Y) __lean_cfront_tg_2(fmax, (X), (Y))((X), (Y))
#define fmin(X, Y) __lean_cfront_tg_2(fmin, (X), (Y))((X), (Y))
#define fmod(X, Y) __lean_cfront_tg_2(fmod, (X), (Y))((X), (Y))
#define frexp(X, E) __lean_cfront_tg_1(frexp, (X))((X), (E))
#define hypot(X, Y) __lean_cfront_tg_2(hypot, (X), (Y))((X), (Y))
#define ilogb(X) __lean_cfront_tg_1(ilogb, (X))((X))
#define ldexp(X, E) __lean_cfront_tg_1(ldexp, (X))((X), (E))
#define lgamma(X) __lean_cfront_tg_1(lgamma, (X))((X))
#define llrint(X) __lean_cfront_tg_1(llrint, (X))((X))
#define llround(X) __lean_cfront_tg_1(llround, (X))((X))
#define log10(X) __lean_cfront_tg_1(log10, (X))((X))
#define log1p(X) __lean_cfront_tg_1(log1p, (X))((X))
#define log2(X) __lean_cfront_tg_1(log2, (X))((X))
#define logb(X) __lean_cfront_tg_1(logb, (X))((X))
#define lrint(X) __lean_cfront_tg_1(lrint, (X))((X))
#define lround(X) __lean_cfront_tg_1(lround, (X))((X))
#define nearbyint(X) __lean_cfront_tg_1(nearbyint, (X))((X))
#define nextafter(X, Y) __lean_cfront_tg_2(nextafter, (X), (Y))((X), (Y))
#define nexttoward(X, Y) __lean_cfront_tg_1(nexttoward, (X))((X), (Y))
#define remainder(X, Y) __lean_cfront_tg_2(remainder, (X), (Y))((X), (Y))
#define remquo(X, Y, Q) __lean_cfront_tg_2(remquo, (X), (Y))((X), (Y), (Q))
#define rint(X) __lean_cfront_tg_1(rint, (X))((X))
#define round(X) __lean_cfront_tg_1(round, (X))((X))
#define scalbn(X, N) __lean_cfront_tg_1(scalbn, (X))((X), (N))
#define scalbln(X, N) __lean_cfront_tg_1(scalbln, (X))((X), (N))
#define tgamma(X) __lean_cfront_tg_1(tgamma, (X))((X))
#define trunc(X) __lean_cfront_tg_1(trunc, (X))((X))

#endif
"##

/-- The text of `<float.h>`: the host compiler's, with `FLT_ROUNDS` an
integer constant. -/
def float : String := r##"/* Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <float.h> for lean-c-frontend: the host compiler's <float.h>, which
   takes its values from the frontend's predefined macros, with one
   change.

   FLT_ROUNDS (C11 5.2.4.2.2p8) is 1, rounding to nearest, as GCC's
   <float.h> defines it. Clang's defines it as (__builtin_flt_rounds()),
   which is not among the builtins this frontend accepts
   (docs/PREPROCESSING.md). Like GCC, the frontend does not support
   FENV_ACCESS: constant evaluation rounds to nearest, and so does the
   interpreter.

   There is no include guard: the host's header has its own, and the
   change is made again at each inclusion. */

#include_next <float.h>

#undef FLT_ROUNDS
#define FLT_ROUNDS 1
"##

/-- The text of `<limits.h>`: the host compiler's, without a dangling
`BITINT_MAXWIDTH`. -/
def limits : String := r##"/* Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <limits.h> for lean-c-frontend: the host compiler's <limits.h>, which
   takes its values from the frontend's predefined macros, with one
   change.

   _BitInt is not in the frontend's C23 subset, so it does not predefine
   __BITINT_MAXWIDTH__, and BITINT_MAXWIDTH (C23 5.2.5.3.2) must not be
   defined either: code that tests #ifdef BITINT_MAXWIDTH must take its
   path without _BitInt. GCC's <limits.h> defines BITINT_MAXWIDTH only
   when __BITINT_MAXWIDTH__ is defined, but Clang's defines it in every
   C23 mode, as __BITINT_MAXWIDTH__ whether or not that is defined. In
   C11 and C17 the name is not reserved, so a program's own macro of that
   name is left alone.

   There is no include guard: the host's header has its own, and the
   change is made again at each inclusion. */

#include_next <limits.h>

#if !defined __BITINT_MAXWIDTH__ && defined __STDC_VERSION__ && __STDC_VERSION__ > 201710L
#undef BITINT_MAXWIDTH
#endif
"##

/-- The text of `<stdarg.h>`: the host compiler's, with the C23 `va_start`
on `__builtin_va_start`. -/
def stdarg : String := r##"/* Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <stdarg.h> for lean-c-frontend: the host compiler's <stdarg.h>, with one
   change in C23.

   In C23, va_start takes the va_list and any further arguments, which are
   neither used nor evaluated (C23 7.16.1.4): va_start(ap) and
   va_start(ap, last) both start the variable arguments. Here it expands
   to __builtin_va_start(ap, 0), the varargs builtin that the frontend
   accepts (docs/PREPROCESSING.md), as GCC 13's <stdarg.h> does in C23.
   GCC 15's expands to __builtin_c23_va_start, which the frontend does not
   accept, and GCC 11's and Clang 15's accept only va_start(ap, last).

   The change is made only when the whole header is requested: glibc's
   headers include <stdarg.h> with __need___va_list defined for the type
   alone, and va_start is then not the frontend's to define. There is no
   include guard: the host's header has its own, and the change is made
   again at each inclusion. */

#if defined __STDC_VERSION__ && __STDC_VERSION__ > 201710L && !defined __need___va_list
#include_next <stdarg.h>
#undef va_start
#define va_start(v, ...) __builtin_va_start(v, 0)
#else
#include_next <stdarg.h>
#endif
"##

/-- The text of `<stddef.h>`: the host compiler's, with C23's `nullptr_t`
where the host's has none. -/
def stddef : String := r##"/* Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <stddef.h> for lean-c-frontend: the host compiler's <stddef.h>, with one
   addition in C23.

   C23 7.21 declares nullptr_t, the type of nullptr, in <stddef.h>. GCC 13
   and later declare it there (guarded by _GCC_NULLPTR_T); GCC 11 and Clang
   15, which preprocess C23 as -std=c2x, do not. Here it is declared as
   typeof(nullptr) when the host's header has not declared it.

   The declaration is made only when the whole header is requested: glibc's
   headers include <stddef.h> with __need_size_t and the like defined for
   one type alone, and nullptr_t is then not declared. There is no include
   guard: the host's header has its own, and the addition has its own
   guard. */

#if defined __STDC_VERSION__ && __STDC_VERSION__ > 201710L && !defined __need_size_t \
    && !defined __need_ptrdiff_t && !defined __need_wchar_t && !defined __need_wint_t \
    && !defined __need_NULL
#include_next <stddef.h>
#if !defined _GCC_NULLPTR_T && !defined __LEAN_CFRONT_NULLPTR_T
#define __LEAN_CFRONT_NULLPTR_T 1
typedef typeof(nullptr) nullptr_t;
#endif
#else
#include_next <stddef.h>
#endif
"##

/-- The headers, as `(file name, text)` pairs. -/
def headers : List (String × String) :=
  [("float.h", float), ("limits.h", limits), ("stdarg.h", stdarg), ("stddef.h", stddef),
   ("tgmath.h", tgmath)]

/-- The name of the cache subdirectory for this version and these headers:
a different text gives a different directory. -/
def dirName : String :=
  let h := hash (String.join (headers.map fun (n, t) => n ++ "\x00" ++ t ++ "\x00"))
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  s!"include-{versionString}-{hex}"

/-- The directory that holds the headers: `lean-c-frontend/<dirName>` under
`$XDG_CACHE_HOME`, or under `$HOME/.cache`. -/
def directory : IO (Except String System.FilePath) := do
  let nonEmpty (v : Option String) := v.bind fun d => if d.isEmpty then none else some d
  match nonEmpty (← IO.getEnv "XDG_CACHE_HOME"), nonEmpty (← IO.getEnv "HOME") with
  | some c, _ => return .ok (System.FilePath.mk c / "lean-c-frontend" / dirName)
  | none, some h => return .ok (System.FilePath.mk h / ".cache" / "lean-c-frontend" / dirName)
  | none, none => return .error "neither XDG_CACHE_HOME nor HOME is set, so the frontend's \
      own headers cannot be written"

/-- A fresh suffix for a temporary file name: the process identifier and 64
random bits, so that no two calls share a temporary file, in one process
or in several. -/
def uniqueSuffix : IO String := do
  let bytes ← IO.getRandomBytes 8
  let hex := bytes.foldl (init := "") fun s b =>
    let h := String.ofList (Nat.toDigits 16 b.toNat)
    s ++ (if h.length < 2 then "0" ++ h else h)
  return s!"{← IO.Process.getPID}-{hex}"

/-- Write the headers into `dir`, unless they are already there with the
right text, and return the directory. Each file is written under a
temporary name of its own (`uniqueSuffix`) and then renamed, so concurrent
calls, in one process or in several, never see a partial file and never
rename each other's temporary file. -/
def materialiseIn (dir : System.FilePath) : IO (Except String String) := do
  try
    IO.FS.createDirAll dir
    for (name, text) in headers do
      let path := dir / name
      let current ← try some <$> IO.FS.readFile path catch _ => pure none
      if current != some text then
        let tmp := dir / s!"{name}.tmp-{← uniqueSuffix}"
        IO.FS.writeFile tmp text
        IO.FS.rename tmp path
    return .ok dir.toString
  catch e =>
    return .error s!"cannot write the frontend's own headers into '{dir}': {e}"

/-- Write the headers into `directory` (see `materialiseIn`). -/
def materialise : IO (Except String String) := do
  match ← directory with
  | .error e => return .error e
  | .ok dir => materialiseIn dir

end LeanCFrontend.Headers
