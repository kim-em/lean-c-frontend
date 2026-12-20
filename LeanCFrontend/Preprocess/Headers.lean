/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Version
import LeanCFrontend.Target
import LeanCFrontend.Ast.LibcBuiltins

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
* `<math.h>`: glibc's, with the classification and comparison macros on
  functions written in C (glibc's use GCC builtins, and calls of `long
  double` functions for every argument type); or, with the setting
  `Env.minimalMath` (`--minimal-math`), its minimal version (`mathMinimal`,
  in the header set `headersFor true`): glibc's with `isnan` and `signbit`
  alone, on functions that read the bits, with no pragma and no builtin.
* `<tgmath.h>`: glibc's version needs either `__builtin_tgmath` (GCC 8 and
  later), or a GNU C version that also makes glibc declare `_Float128`,
  neither of which this frontend accepts. This one is written from C11 7.25
  with generic selections (C11 6.5.1.1), for real and complex arguments.
* `<complex.h>`: glibc's (`#include_next`), with C11's `CMPLX`, `CMPLXF`
  and `CMPLXL` (7.3.9.3), which glibc defines only for GCC 4.7 and later
  (the frontend presents itself as GCC 4.2.1), as `__builtin_complex`.
-/

namespace LeanCFrontend.Headers

/-- The text of `<tgmath.h>`. -/
def tgmath : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <tgmath.h> for CFrontend: the type-generic macros of C11 and C17
   7.25, for real floating, complex and integer arguments.

   The macros of 7.25p4 select the complex function of <complex.h> when
   any generic argument is complex (fabs selects cabs), and otherwise the
   real function of <math.h>; those of 7.25p5 take real arguments only;
   those of 7.25p6 (carg, cimag, conj, cproj, creal) always select the
   complex function.

   For each generic parameter, an argument of type long double selects the
   function with suffix l; otherwise an argument of type double or of an
   integer type selects the function without suffix; otherwise (all the
   arguments are float) the function with suffix f (7.25p3). The selection
   is a generic selection (6.5.1.1), whose controlling expressions are not
   evaluated, so each argument is evaluated exactly once. */

#ifndef __LEAN_CFRONT_TGMATH_H
#define __LEAN_CFRONT_TGMATH_H 1

#include <math.h>
#include <complex.h>

/* A constant whose type stands for the type that the argument X
   determines: int for float, long for double and the integer types, and
   long long for long double. These are integer constants, so the dispatch
   never involves a value of a floating type, and in particular no long
   double value when no argument is long double (the frontend rejects long
   double values on a target whose long double format it does not have;
   docs/PREPROCESSING.md). The usual arithmetic conversions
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
/* The association T: E of a long double type T, which a profile that
   rejects long double (__LEAN_C_FRONTEND_NO_LONG_DOUBLE__) leaves out: no
   long double value can reach the macros then, and their expansion in the
   program's file would spell the type, which the profile rejects there
   (#119). */
#ifdef __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
#define __lean_cfront_tg_ld(T, E)
#else
#define __lean_cfront_tg_ld(T, E) T: E,
#endif
#define __lean_cfront_tg_w(X) _Generic((X), float: 0, __lean_cfront_tg_ld(long double, 0LL) default: 0L)

/* The function F, F##f or F##l for the type that the constant W stands for. */
#define __lean_cfront_tg(F, W) _Generic((W), int: F##f, long long: F##l, default: F)
#define __lean_cfront_tg_1(F, X) _Generic((X), float: F##f, __lean_cfront_tg_ld(long double, F##l) default: F)
#define __lean_cfront_tg_2(F, X, Y) \
  __lean_cfront_tg(F, __lean_cfront_tg_w(X) + __lean_cfront_tg_w(Y))
#define __lean_cfront_tg_3(F, X, Y, Z) \
  __lean_cfront_tg(F, __lean_cfront_tg_w(X) + __lean_cfront_tg_w(Y) + __lean_cfront_tg_w(Z))

/* The real function F or the complex function C for one argument X: the
f, unsuffixed or l version for float, double (or an integer type) and
long double, and their complex types. */
#define __lean_cfront_tgc_1(F, C, X) _Generic((X), float: F##f, __lean_cfront_tg_ld(long double, F##l) \
  float _Complex: C##f, double _Complex: C, __lean_cfront_tg_ld(long double _Complex, C##l) default: F)

/* For several arguments, an integer constant whose value stands for the
   type that each argument determines, as bits: 1 for float, 3 for double
   and the integer types, 7 for long double, plus 8 for a complex type.
   The bitwise or of those of the arguments has the bits of the highest
   precision and the complex bit if any argument is complex (7.25p3), and a
   generic selection on a pointer to an array of that length picks the
   function. */
#define __lean_cfront_tgc_w(X) _Generic((X), float: 1, __lean_cfront_tg_ld(long double, 7) \
  float _Complex: 9, double _Complex: 11, __lean_cfront_tg_ld(long double _Complex, 15) default: 3)
#define __lean_cfront_tgc(F, C, W) _Generic((char (*)[W])0, char (*)[1]: F##f, \
  char (*)[3]: F, char (*)[7]: F##l, char (*)[9]: C##f, char (*)[11]: C, char (*)[15]: C##l)
#define __lean_cfront_tgc_2(F, C, X, Y) \
  __lean_cfront_tgc(F, C, __lean_cfront_tgc_w(X) | __lean_cfront_tgc_w(Y))

/* 7.25p4: the functions of <math.h> that have complex counterparts. */
#define acos(X) __lean_cfront_tgc_1(acos, cacos, (X))((X))
#define asin(X) __lean_cfront_tgc_1(asin, casin, (X))((X))
#define atan(X) __lean_cfront_tgc_1(atan, catan, (X))((X))
#define acosh(X) __lean_cfront_tgc_1(acosh, cacosh, (X))((X))
#define asinh(X) __lean_cfront_tgc_1(asinh, casinh, (X))((X))
#define atanh(X) __lean_cfront_tgc_1(atanh, catanh, (X))((X))
#define cos(X) __lean_cfront_tgc_1(cos, ccos, (X))((X))
#define sin(X) __lean_cfront_tgc_1(sin, csin, (X))((X))
#define tan(X) __lean_cfront_tgc_1(tan, ctan, (X))((X))
#define cosh(X) __lean_cfront_tgc_1(cosh, ccosh, (X))((X))
#define sinh(X) __lean_cfront_tgc_1(sinh, csinh, (X))((X))
#define tanh(X) __lean_cfront_tgc_1(tanh, ctanh, (X))((X))
#define exp(X) __lean_cfront_tgc_1(exp, cexp, (X))((X))
#define log(X) __lean_cfront_tgc_1(log, clog, (X))((X))
#define pow(X, Y) __lean_cfront_tgc_2(pow, cpow, (X), (Y))((X), (Y))
#define sqrt(X) __lean_cfront_tgc_1(sqrt, csqrt, (X))((X))
#define fabs(X) __lean_cfront_tgc_1(fabs, cabs, (X))((X))

/* 7.25p6: the functions of <complex.h> without real counterparts; a real
   argument selects the function of its complex type. */
#define carg(X) __lean_cfront_tgc_1(carg, carg, (X))((X))
#define cimag(X) __lean_cfront_tgc_1(cimag, cimag, (X))((X))
#define conj(X) __lean_cfront_tgc_1(conj, conj, (X))((X))
#define cproj(X) __lean_cfront_tgc_1(cproj, cproj, (X))((X))
#define creal(X) __lean_cfront_tgc_1(creal, creal, (X))((X))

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
def float : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <float.h> for CFrontend: the host compiler's <float.h>, which
   takes its values from the frontend's predefined macros, with one
   change.

   FLT_ROUNDS (C11 5.2.4.2.2p8) is 1, rounding to nearest, as GCC's
   <float.h> defines it. Clang's defines it as (__builtin_flt_rounds()),
   which is not among the builtins this frontend accepts
   (docs/PREPROCESSING.md). Like GCC's, it stays 1 when a program
   changes the rounding mode under #pragma STDC FENV_ACCESS ON (whose
   operations the interpreter rounds in that mode); constant evaluation
   rounds to nearest.

   There is no include guard: the host's header has its own, and the
   change is made again at each inclusion. */

#include_next <float.h>

#undef FLT_ROUNDS
#define FLT_ROUNDS 1
"##

/-- The text of `<complex.h>`: glibc's, with `CMPLX`. -/
def complex : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <complex.h> for CFrontend: the host's <complex.h>, with the macros
   CMPLX, CMPLXF and CMPLXL of C11 7.3.9.3, which glibc defines only for
   GCC 4.7 and later, and the frontend presents itself as GCC 4.2.1
   (docs/PREPROCESSING.md). They are __builtin_complex, as in glibc, so
   that CMPLX(0.0, INFINITY) is exact.

   There is no include guard: the host's header has its own. */

#include_next <complex.h>

#ifndef CMPLX
#define CMPLX(x, y) __builtin_complex ((double) (x), (double) (y))
#endif
#ifndef CMPLXF
#define CMPLXF(x, y) __builtin_complex ((float) (x), (float) (y))
#endif
#ifndef CMPLXL
#define CMPLXL(x, y) __builtin_complex ((long double) (x), (long double) (y))
#endif
"##

/-- The text of `<limits.h>`: the host compiler's, without a dangling
`BITINT_MAXWIDTH`. -/
def limits : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <limits.h> for CFrontend: the host compiler's <limits.h>, which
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
def stdarg : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <stdarg.h> for CFrontend: the host compiler's <stdarg.h>, with one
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
def stddef : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <stddef.h> for CFrontend: the host compiler's <stddef.h>, with one
   addition in C23.

   C23 7.21 declares nullptr_t, the type of nullptr, in <stddef.h>. GCC 13
   and later declare it there (and define _GCC_NULLPTR_T), as do recent
   Clang releases (Clang 21 defines _NULLPTR_T); GCC 11 and Clang 15,
   which preprocess C23 as -std=c2x, do not. Here it is declared as
   typeof(nullptr) when the host's header has not declared it.

   The declaration is made when the whole header is requested, or
   nullptr_t alone (__need_nullptr_t, as Clang's headers allow), but not
   when another single type or macro is: glibc's headers include <stddef.h>
   with __need_size_t and the like defined, and Clang's also accept
   __need_rsize_t, __need_max_align_t, __need_offsetof and
   __need_unreachable. There is no include guard: the host's header has its
   own, and the addition has its own guard. */

#if defined __STDC_VERSION__ && __STDC_VERSION__ > 201710L && (defined __need_nullptr_t \
    || (!defined __need_size_t && !defined __need_ptrdiff_t && !defined __need_wchar_t \
        && !defined __need_wint_t && !defined __need_NULL && !defined __need_rsize_t \
        && !defined __need_max_align_t && !defined __need_offsetof \
        && !defined __need_unreachable))
#include_next <stddef.h>
#if !defined _GCC_NULLPTR_T && !defined _NULLPTR_T && !defined __LEAN_CFRONT_NULLPTR_T
#define __LEAN_CFRONT_NULLPTR_T 1
typedef typeof(nullptr) nullptr_t;
#endif
#else
#include_next <stddef.h>
#endif
"##

/-- The text of `<math.h>`: glibc's, with the classification and comparison
macros of C11 7.12.3 and 7.12.14 on functions written in C. -/
def math : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* <math.h> for CFrontend: glibc's <math.h>, with the macros of C11
   7.12.3 (fpclassify, isfinite, isinf, isnan, isnormal, signbit) and 7.12.14
   (isgreater, isgreaterequal, isless, islessequal, islessgreater,
   isunordered) defined here.

   glibc defines the comparison macros as GCC builtins (__builtin_isgreater
   and the like), which are not among the builtins this frontend accepts
   (docs/PREPROCESSING.md), and the classification macros as a choice by
   sizeof among calls of its functions for float, double and long double:
   the long double call, __finitel (x) for example, is in the expansion even
   for a float argument, and converts it to long double, a value this
   frontend rejects.

   Here each macro is a generic selection (C11 6.5.1.1) of a function, which
   is then called with the argument: the functions below, written in C,
   for float and double (and other real types, as double), and for long
   double glibc's own (__fpclassifyl, __finitel, __isinfl, __isnanl,
   __signbitl), or, for the comparisons, the functions declared below,
   which are never defined. A long double argument is a long double value,
   which the frontend rejects anyway, unless long double is binary64: then
   it is classified and compared as double (below), or binary128 or x87
   extended: then by functions written in C below, from its value and its
   bits. An unselected association names a
   function and has no value, so no long double value appears unless the
   argument is one. Each argument is evaluated once. The comparisons use
   double for float arguments too, which compares the same values.

   The comparison functions are quiet, as C11 7.12.14 requires: a NaN
   argument does not raise the invalid floating-point exception. The
   macros that C23 adds
   (iscanonical, issignaling, issubnormal, iszero, iseqsig) are not in the
   frontend's C23 subset and are glibc's. */

#include_next <math.h>

#ifndef __LEAN_CFRONT_MATH_H
#define __LEAN_CFRONT_MATH_H 1

/* Each function's body starts with #pragma STDC FENV_ROUND FE_DYNAMIC
   and #pragma STDC FENV_ACCESS ON (C11 7.6.1p2, C23 7.6.2: each to the end
   of that compound statement), so that a call in a rounding mode other
   than to nearest, valid in the scope of FENV_ACCESS ON, does not execute
   floating-point operations translated with it off, whatever the pragmas'
   state where the header is included: FE_DYNAMIC first ends the scope of
   a FENV_ROUND FE_TONEAREST there, with which FENV_ACCESS ON may not be in
   effect (PLAN.md). The functions only compare, negate and classify,
   which are exact, so no rounding mode changes their results, and raise
   no exception the macros may not. */
static inline int __lean_cfront_fpclassifyf (float __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x ? FP_NAN
    : __x == __builtin_inff () || __x == -__builtin_inff () ? FP_INFINITE
    : __x == 0 ? FP_ZERO
    : (__x < 0 ? -__x : __x) < __FLT_MIN__ ? FP_SUBNORMAL : FP_NORMAL;
}
static inline int __lean_cfront_fpclassify (double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x ? FP_NAN
    : __x == __builtin_inf () || __x == -__builtin_inf () ? FP_INFINITE
    : __x == 0 ? FP_ZERO
    : (__x < 0 ? -__x : __x) < __DBL_MIN__ ? FP_SUBNORMAL : FP_NORMAL;
}
static inline int __lean_cfront_isfinitef (float __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __x && __x != __builtin_inff () && __x != -__builtin_inff ();
}
static inline int __lean_cfront_isfinite (double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __x && __x != __builtin_inf () && __x != -__builtin_inf ();
}
static inline int __lean_cfront_isinff (float __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __builtin_inff () ? 1 : __x == -__builtin_inff () ? -1 : 0;
}
static inline int __lean_cfront_isinf (double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __builtin_inf () ? 1 : __x == -__builtin_inf () ? -1 : 0;
}
static inline int __lean_cfront_isnanf (float __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x;
}
static inline int __lean_cfront_isnan (double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x;
}
/* The sign bit, of zeros and NaNs too, through the representation
   (C11 6.5.2.3: a union member reinterprets the bytes). */
static inline int __lean_cfront_signbitf (float __x) {
  union { float __f; unsigned int __u; } __v = { __x };
  return (int) (__v.__u >> 31);
}
static inline int __lean_cfront_signbit (double __x) {
  union { double __f; unsigned long long __u; } __v = { __x };
  return (int) (__v.__u >> 63);
}
/* The comparisons are quiet (C11 7.12.14): a NaN operand is detected with
   != first, which never raises the invalid floating-point exception (IEC
   60559), and the relational operators, which raise it for a NaN, are only
   applied to numbers. */
static inline int __lean_cfront_isunordered (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x || __y != __y;
}
static inline int __lean_cfront_isgreater (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunordered (__x, __y) ? 0 : __x > __y;
}
static inline int __lean_cfront_isgreaterequal (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunordered (__x, __y) ? 0 : __x >= __y;
}
static inline int __lean_cfront_isless (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunordered (__x, __y) ? 0 : __x < __y;
}
static inline int __lean_cfront_islessequal (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunordered (__x, __y) ? 0 : __x <= __y;
}
static inline int __lean_cfront_islessgreater (double __x, double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunordered (__x, __y) ? 0 : __x != __y;
}
extern int __lean_cfront_isgreaterl (long double, long double);
extern int __lean_cfront_isgreaterequall (long double, long double);
extern int __lean_cfront_islessl (long double, long double);
extern int __lean_cfront_islessequall (long double, long double);
extern int __lean_cfront_islessgreaterl (long double, long double);
extern int __lean_cfront_isunorderedl (long double, long double);

#if __LDBL_MANT_DIG__ == 53
/* A binary64 long double (GCC's -mlong-double-64, the target
   x86_64-linux-ldbl64) has double's format, so its values convert to
   double exactly and are classified and compared as double: glibc's long
   double functions take the x87 format. */
#define __lean_cfront_class(F, L, X) \
  _Generic ((X), float: __lean_cfront_##F##f, default: __lean_cfront_##F) ((X))
#define __lean_cfront_cmp(F, X, Y) __lean_cfront_##F ((X), (Y))
#elif (__LDBL_MANT_DIG__ == 113 || __LDBL_MANT_DIG__ == 64) \
    && !defined __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
/* A binary128 long double (aarch64-linux) or an x87 extended one
   (x86_64-linux): classified and compared by the functions below, written
   in C as the ones for double are; the sign is read from the byte that
   holds it and the exponent's high bits (byte 15 of binary128, byte 9 of
   the x87 format), which a NaN's payload does not reach. An x87 encoding
   that no operation produces (an unnormal, a pseudo-infinity or a
   pseudo-NaN) compares unordered, so it is classified as a NaN, as GCC's
   comparisons see it; a pseudo-denormal has the value of a normal number. A profile that rejects long double
   (__LEAN_C_FRONTEND_NO_LONG_DOUBLE__) leaves them out, since their bodies
   use long double values: a long double argument is then rejected anyway,
   and the declarations below suffice. */
static inline int __lean_cfront_fpclassifyl (long double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x ? FP_NAN
    : __x == __builtin_infl () || __x == -__builtin_infl () ? FP_INFINITE
    : __x == 0 ? FP_ZERO
    : (__x < 0 ? -__x : __x) < __LDBL_MIN__ ? FP_SUBNORMAL : FP_NORMAL;
}
static inline int __lean_cfront_isfinitel (long double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __x && __x != __builtin_infl () && __x != -__builtin_infl ();
}
static inline int __lean_cfront_isinfl (long double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x == __builtin_infl () ? 1 : __x == -__builtin_infl () ? -1 : 0;
}
static inline int __lean_cfront_isnanl (long double __x) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x;
}
static inline int __lean_cfront_signbitl (long double __x) {
  union { long double __f; unsigned char __c[16]; } __v = { __x };
  return __v.__c[__LDBL_MANT_DIG__ == 64 ? 9 : 15] >> 7;
}
static inline int __lean_cfront_isunorderedl2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __x != __x || __y != __y;
}
static inline int __lean_cfront_isgreaterl2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunorderedl2 (__x, __y) ? 0 : __x > __y;
}
static inline int __lean_cfront_isgreaterequall2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunorderedl2 (__x, __y) ? 0 : __x >= __y;
}
static inline int __lean_cfront_islessl2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunorderedl2 (__x, __y) ? 0 : __x < __y;
}
static inline int __lean_cfront_islessequall2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunorderedl2 (__x, __y) ? 0 : __x <= __y;
}
static inline int __lean_cfront_islessgreaterl2 (long double __x, long double __y) {
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
  return __lean_cfront_isunorderedl2 (__x, __y) ? 0 : __x != __y;
}
#define __lean_cfront_class(F, L, X) \
  _Generic ((X), float: __lean_cfront_##F##f, long double: __lean_cfront_##F##l, \
    default: __lean_cfront_##F) ((X))
#define __lean_cfront_cmp(F, X, Y) \
  _Generic ((X) + (Y), long double: __lean_cfront_##F##l2, default: __lean_cfront_##F) ((X), (Y))
#elif defined __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
/* A profile that rejects long double: no long double value can reach the
   macros (its expression is rejected), so they have no long double
   association. Their expansion in the program's file then does not spell
   the type, which the profile would reject there (#119). */
#define __lean_cfront_class(F, L, X) \
  _Generic ((X), float: __lean_cfront_##F##f, default: __lean_cfront_##F) ((X))
#define __lean_cfront_cmp(F, X, Y) __lean_cfront_##F ((X), (Y))
#else
#define __lean_cfront_class(F, L, X) \
  _Generic ((X), float: __lean_cfront_##F##f, long double: L, default: __lean_cfront_##F) ((X))
#define __lean_cfront_cmp(F, X, Y) \
  _Generic ((X) + (Y), long double: __lean_cfront_##F##l, default: __lean_cfront_##F) ((X), (Y))
#endif

#undef fpclassify
#undef isfinite
#undef isinf
#undef isnan
#undef isnormal
#undef signbit
#undef isgreater
#undef isgreaterequal
#undef isless
#undef islessequal
#undef islessgreater
#undef isunordered
#define fpclassify(x) __lean_cfront_class (fpclassify, __fpclassifyl, (x))
#define isfinite(x) __lean_cfront_class (isfinite, __finitel, (x))
#define isinf(x) __lean_cfront_class (isinf, __isinfl, (x))
#define isnan(x) __lean_cfront_class (isnan, __isnanl, (x))
#define isnormal(x) (fpclassify (x) == FP_NORMAL)
#define signbit(x) __lean_cfront_class (signbit, __signbitl, (x))
#define isgreater(x, y) __lean_cfront_cmp (isgreater, (x), (y))
#define isgreaterequal(x, y) __lean_cfront_cmp (isgreaterequal, (x), (y))
#define isless(x, y) __lean_cfront_cmp (isless, (x), (y))
#define islessequal(x, y) __lean_cfront_cmp (islessequal, (x), (y))
#define islessgreater(x, y) __lean_cfront_cmp (islessgreater, (x), (y))
#define isunordered(x, y) __lean_cfront_cmp (isunordered, (x), (y))

#endif
"##

/-- The text of the minimal `<math.h>` (`headersFor true`, the setting
`Env.minimalMath`): glibc's, with `isnan` and `signbit` alone defined here,
on functions that read the bits of the argument, with no pragma and no
builtin. -/
def mathMinimal : String := r##"/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* The minimal <math.h> for CFrontend, served in place of the full one with
   the setting minimalMath (--minimal-math, or the manifest member
   "minimalMath"), under which the frontend also predefines
   __LEAN_C_FRONTEND_MINIMAL_MATH__ (1): glibc's <math.h>, with only isnan
   and signbit (C11 7.12.3.4 and 7.12.3.6) defined here, each a generic
   selection (C11 6.5.1.1) of a function that reads the bits of its
   argument through a union (C11 6.5.2.3), with no pragma, no builtin and
   no floating-point operation, so it raises no floating-point exception
   and no rounding mode changes it. isnan is 1 for every NaN, quiet or
   signalling, of either sign and any payload, and 0 otherwise; signbit is
   the sign bit, of zeros and NaNs too (C11 7.12.3.6), as GCC's builtins
   give them. Each reads the byte that holds the sign and the exponent's
   high bits first, and signbit reads only it, so the bytes of a NaN's
   payload are read only by isnan, and only when those bits are all ones.

   Everything else is glibc's <math.h>. For this frontend, which presents
   itself as GCC 4.2.1, glibc defines fpclassify, isfinite, isinf and
   isnormal as calls of its own functions (__fpclassifyf, __fpclassify,
   __fpclassifyl, __finite..., __isinf...), chosen by sizeof (the long
   double one names its argument converted to long double, which a profile
   that rejects long double rejects), and the comparison macros (isgreater
   and the rest) as GCC builtins, which the frontend rejects
   (docs/PREPROCESSING.md, The frontend's headers). */

#include_next <math.h>

#ifndef __LEAN_CFRONT_MATH_H
#define __LEAN_CFRONT_MATH_H 1

#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define __lean_cfront_top(N) ((N) - 1)
#else
#define __lean_cfront_top(N) 0
#endif
static inline int __lean_cfront_isnanf (float __x) {
  union { float __f; unsigned int __u; unsigned char __c[4]; } __v = { __x };
  return (__v.__c[__lean_cfront_top (4)] & 0x7fu) == 0x7fu
    && (__v.__u & 0x7fffffffu) > 0x7f800000u;
}
static inline int __lean_cfront_isnan (double __x) {
  union { double __f; unsigned long long __u; unsigned char __c[8]; } __v = { __x };
  return (__v.__c[__lean_cfront_top (8)] & 0x7fu) == 0x7fu
    && (__v.__u & 0x7fffffffffffffffull) > 0x7ff0000000000000ull;
}
static inline int __lean_cfront_signbitf (float __x) {
  union { float __f; unsigned char __c[4]; } __v = { __x };
  return __v.__c[__lean_cfront_top (4)] >> 7;
}
static inline int __lean_cfront_signbit (double __x) {
  union { double __f; unsigned char __c[8]; } __v = { __x };
  return __v.__c[__lean_cfront_top (8)] >> 7;
}
#if defined __LEAN_C_FRONTEND_NO_LONG_DOUBLE__
/* A profile that rejects long double: no long double value reaches the
   macros, which have no long double association (as in the full <math.h>). */
#define __lean_cfront_min(F, X) \
  _Generic ((X), float: __lean_cfront_##F##f, default: __lean_cfront_##F) ((X))
#elif __LDBL_MANT_DIG__ == 53 || ((__LDBL_MANT_DIG__ == 64 || __LDBL_MANT_DIG__ == 113) \
    && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
#if __LDBL_MANT_DIG__ == 53
/* A binary64 long double (x86_64-linux-ldbl64): double's encoding. */
static inline int __lean_cfront_isnanl (long double __x) {
  union { long double __f; unsigned long long __u; unsigned char __c[8]; } __v = { __x };
  return (__v.__c[__lean_cfront_top (8)] & 0x7fu) == 0x7fu
    && (__v.__u & 0x7fffffffffffffffull) > 0x7ff0000000000000ull;
}
static inline int __lean_cfront_signbitl (long double __x) {
  union { long double __f; unsigned char __c[8]; } __v = { __x };
  return __v.__c[__lean_cfront_top (8)] >> 7;
}
#elif __LDBL_MANT_DIG__ == 64
/* The x87 extended format (x86_64-linux): bytes 0 to 7 hold the
   significand, with its explicit integer bit (bit 63), and bytes 8 and 9
   the exponent and the sign; bytes 10 to 15 are padding, never read. An
   exponent of all ones is an infinity when the significand is the
   integer bit alone, and otherwise a NaN or an encoding that no operation
   produces (a pseudo-NaN or a pseudo-infinity, integer bit clear); a
   nonzero exponent with the integer bit clear (an unnormal) is such an
   encoding too. They compare unordered, so they are classified as NaNs,
   as GCC's comparisons see them (and the full <math.h> does); a
   pseudo-denormal (exponent zero, integer bit set) has the value of a
   number. */
static inline int __lean_cfront_isnanl (long double __x) {
  union { long double __f; unsigned long long __m; unsigned char __c[16]; } __v = { __x };
  unsigned int __e = (__v.__c[9] & 0x7fu) << 8 | __v.__c[8];
  return __e == 0x7fffu ? __v.__m != 0x8000000000000000ull
    : __e != 0 && __v.__c[7] >> 7 == 0;
}
static inline int __lean_cfront_signbitl (long double __x) {
  union { long double __f; unsigned char __c[16]; } __v = { __x };
  return __v.__c[9] >> 7;
}
#else
/* A binary128 long double (aarch64-linux): bytes 14 and 15 hold the sign
   and the exponent, and bytes 0 to 13 the significand; bytes 8 to 15 are
   the high 64-bit half. A NaN has an exponent of all ones and a nonzero
   significand. */
static inline int __lean_cfront_isnanl (long double __x) {
  union { long double __f; unsigned long long __u[2]; unsigned char __c[16]; } __v = { __x };
  return ((__v.__c[15] & 0x7fu) << 8 | __v.__c[14]) == 0x7fffu
    && ((__v.__u[1] & 0x0000ffffffffffffull) | __v.__u[0]) != 0;
}
static inline int __lean_cfront_signbitl (long double __x) {
  union { long double __f; unsigned char __c[16]; } __v = { __x };
  return __v.__c[15] >> 7;
}
#endif
#define __lean_cfront_min(F, X) \
  _Generic ((X), float: __lean_cfront_##F##f, long double: __lean_cfront_##F##l, \
    default: __lean_cfront_##F) ((X))
#else
/* Another long double format: glibc's functions. */
#define __lean_cfront_min(F, X) \
  _Generic ((X), float: __lean_cfront_##F##f, long double: __##F##l, \
    default: __lean_cfront_##F) ((X))
#endif
#undef isnan
#undef signbit
#define isnan(x) __lean_cfront_min (isnan, (x))
#define signbit(x) __lean_cfront_min (signbit, (x))

#endif
"##

/-- The builtins that the frontend accepts (docs/PREPROCESSING.md, *Builtins
in header macros*): those of PLAN.md, *Accepted language* (with the libc
string and memory builtins, `Ast.libcBuiltinNames`), and the `float` and
`double` constants that the standard headers' macros expand to. -/
def acceptedBuiltins : List String :=
  ["va_list", "va_start", "va_arg", "va_end", "va_copy", "offsetof", "expect", "unreachable",
   "trap", "constant_p", "bswap16", "bswap32", "bswap64", "clz", "clzl", "clzll", "ctz", "ctzl",
   "ctzll", "popcount", "popcountl", "popcountll", "fabs", "sqrt", "memcpy", "add_overflow",
   "sub_overflow", "mul_overflow", "inf", "inff", "huge_val", "huge_valf", "nan",
   "nanf", "complex", "add_overflow_p", "sub_overflow_p", "mul_overflow_p", "object_size",
   "dynamic_object_size", "va_arg_pack", "va_arg_pack_len", "alloca", "alloca_with_align",
   "alloca_with_align_and_max"].map ("__builtin_" ++ ·) ++
  (["add", "sub", "mul"].flatMap fun o =>
    ["s", "u"].flatMap fun s => ["", "l", "ll"].map fun l => s!"__builtin_{s}{o}{l}_overflow") ++
  Ast.libcBuiltinNames.map ("__builtin_" ++ ·) ++
  Ast.chkBuiltinNames.map ("__builtin_" ++ ·) ++
  -- `__builtin_fabs` is above.
  ((Ast.mathBuiltinNames.filter (· != "fabs")).map ("__builtin_" ++ ·)) ++
  Ast.mathBuiltinNames.map (s!"__builtin_{·}f")

/-- The libc string and memory builtins (`Ast.libcBuiltinNames`) and the
checking builtins (`Ast.chkBuiltinNames`, calls of glibc's `__memcpy_chk`
and the rest), which an elaboration profile may reject
(`--reject=libc-builtin`): `__has_builtin` is then 0 for them. -/
def libcBuiltins : List String :=
  (Ast.libcBuiltinNames ++ Ast.chkBuiltinNames).map ("__builtin_" ++ ·)

/-- The macro the external preprocessor gets, after the user's `-D` and
`-U`, when the profile rejects the libc builtins: the features header then
leaves them out of `__has_builtin`, and undefines it. The profile decides,
not `__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__`, which the user may undefine. -/
def noLibcBuiltinsMacro : String := "__lean_cfront_no_libc_builtins"

/-- The alloca builtins, which an elaboration profile may reject
(`--reject=alloca`, #365): `__has_builtin` is then 0 for them. -/
def allocaBuiltins : List String :=
  ["alloca", "alloca_with_align", "alloca_with_align_and_max"].map ("__builtin_" ++ ·)

/-- The macro the external preprocessor gets, after the user's `-D` and
`-U`, when the profile rejects the alloca builtins: the features header
then leaves them out of `__has_builtin`, and undefines it. -/
def noAllocaMacro : String := "__lean_cfront_no_alloca"

/-- The macro the external preprocessor gets, after the user's `-D` and
`-U`, when the profile rejects atomics (`--reject=atomics`): the features
header then leaves `__has_extension(c_atomic)` 0, and undefines it. The
profile decides, not `__STDC_NO_ATOMICS__`, which the user may undefine. -/
def noAtomicsMacro : String := "__lean_cfront_no_atomics"

/-- The `long double` constants, and the `l` variants of the math builtins
(`__builtin_fabsl`, `__builtin_floorl`, ...), which the frontend accepts only on a target
whose `long double` values it has (`Target.longDoubleValues`: binary64, x87 extended or
binary128): `__has_builtin` is 1 for them there, and 0 elsewhere (the
features header tests `__LDBL_MANT_DIG__`). -/
def longDoubleBuiltins : List String :=
  ["infl", "huge_vall", "nanl"].map ("__builtin_" ++ ·) ++
  Ast.mathBuiltinNames.map (s!"__builtin_{·}l")

/-- Clang's elementwise minimum and maximum builtins (PLAN.md, *Accepted
language*), which the frontend accepts only with the option
`Env.elementwiseBuiltins` (`--elementwise-builtins`): `__has_builtin` is 1
for them then, and 0 otherwise, in both preprocessors. -/
def elementwiseBuiltins : List String :=
  ["minimum", "maximum", "minimumnum", "maximumnum"].map ("__builtin_elementwise_" ++ ·)

/-- The macro the external preprocessor gets, after the user's `-D` and
`-U`, with the option `Env.elementwiseBuiltins`: the features header then
includes the elementwise builtins in `__has_builtin`, and undefines it.
The option decides, whatever the user defines. -/
def elementwiseBuiltinsMacro : String := "__lean_cfront_elementwise_builtins"

/-- The macros through which the external preprocessor's command line
tells the features header the profile's and the options' answers
(`noLibcBuiltinsMacro`, `noAtomicsMacro`, `elementwiseBuiltinsMacro`,
`noAllocaMacro`).
They are private to the frontend: the header removes them, and the
built-in preprocessor removes a user's `-D` of them after the user's
options, so no source sees them with either preprocessor. -/
def privateFlags : List String :=
  [noLibcBuiltinsMacro, noAtomicsMacro, elementwiseBuiltinsMacro, noAllocaMacro]

/-- The builtins that the frontend accepts for target `t`, without the libc
builtins when the profile rejects them (`noLibc`), with the elementwise
builtins when the option accepts them (`elementwise`), and without the
alloca builtins when the profile rejects them (`noAlloca`). -/
def acceptedBuiltinsFor (t : Target) (noLibc : Bool := false) (elementwise : Bool := false)
    (noAlloca : Bool := false) : List String :=
  let bs := if noLibc then acceptedBuiltins.filter (!libcBuiltins.contains ·) else acceptedBuiltins
  let bs := if noAlloca then bs.filter (!allocaBuiltins.contains ·) else bs
  let bs := if t.longDoubleValues then bs ++ longDoubleBuiltins else bs
  if elementwise then bs ++ elementwiseBuiltins else bs

/-- The name of the file that every preprocessing command includes first
(`-include`), with `features`. -/
def featuresName : String := "__lean_cfront_features.h"

/-- The text of `featuresName`: `__has_builtin`, `__has_extension` and
`__has_feature` describe this frontend, not the host compiler. -/
def features : String :=
  "/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under the Apache License 2.0, see the file LICENSE. */

/* Included first by every preprocessing command of CFrontend
   (-include). The host preprocessor evaluates __has_builtin,
   __has_extension and __has_feature itself, for the host compiler; here
   they are redefined to describe this frontend (docs/PREPROCESSING.md,
   Feature queries):

   - __has_builtin(B) is 1 exactly for the builtins that the frontend
     accepts (Builtins in header macros), and 0 for any other name;
   - __has_extension(X) is 1 for c_atomic (_Atomic and the __c11_atomic
     builtins, milestone 9), unless the profile rejects atomics, and 0 for
     any other name;
   - __has_feature(X) is 0: the frontend claims no feature through it;
   - __building_module(X) is 0: Clang's operator (1 only while Clang
     builds module X), which Clang's own headers test in #if; the
     frontend builds no modules.

   It is a system header, so that the host does not warn about the
   redefinitions, and it is read once: an explicit #include of it after
   the -include is skipped, so that the answers stay the profile's (the
   built-in preprocessor skips it too). */
#pragma GCC system_header
#pragma once

#undef __has_builtin
#define __has_builtin(B) __lean_cfront_has_builtin_##B
#undef __has_extension
#define __has_extension(X) __lean_cfront_has_extension_##X
#undef __has_feature
#define __has_feature(X) 0
#undef __building_module
#define __building_module(X) 0
" ++ String.join (acceptedBuiltins.filter (fun b => !libcBuiltins.contains b && !allocaBuiltins.contains b)
    |>.map fun b => s!"#define __lean_cfront_has_builtin_{b} 1\n") ++
  "/* The libc string and memory builtins, unless the profile rejects them
   (--reject=libc-builtin): the frontend then passes " ++ noLibcBuiltinsMacro ++ "
   after the user's -D and -U options, so that the profile alone decides,
   and it is removed here. */
#ifndef " ++ noLibcBuiltinsMacro ++ "
" ++ String.join (libcBuiltins.map fun b => s!"#define __lean_cfront_has_builtin_{b} 1\n") ++
  "#endif
#undef " ++ noLibcBuiltinsMacro ++ "
" ++
  "/* c_atomic is 1, and 0 when the profile rejects atomics
   (--reject=atomics): the frontend then passes " ++ noAtomicsMacro ++ "
   after the user's -D and -U options, so that the profile alone decides,
   and it is removed here. */
#undef __lean_cfront_has_extension_c_atomic
#ifndef " ++ noAtomicsMacro ++ "
#define __lean_cfront_has_extension_c_atomic 1
#else
#define __lean_cfront_has_extension_c_atomic 0
#endif
#undef " ++ noAtomicsMacro ++ "
" ++
  "/* The alloca builtins, unless the profile rejects them (--reject=alloca):
   the frontend then passes " ++ noAllocaMacro ++ " after the user's -D and
   -U options, so that the profile alone decides, and it is removed here. */
#ifndef " ++ noAllocaMacro ++ "
" ++ String.join (allocaBuiltins.map fun b => s!"#define __lean_cfront_has_builtin_{b} 1\n") ++
  "#endif
#undef " ++ noAllocaMacro ++ "
" ++
  "/* Clang's elementwise minimum and maximum builtins, with the option that
   accepts them (--elementwise-builtins): the frontend then passes
   " ++ elementwiseBuiltinsMacro ++ " after the user's -D and -U options,
   so that the option alone decides, and it is removed here. */
#ifdef " ++ elementwiseBuiltinsMacro ++ "
" ++ String.join (elementwiseBuiltins.map fun b => s!"#define __lean_cfront_has_builtin_{b} 1\n") ++
  "#endif
#undef " ++ elementwiseBuiltinsMacro ++ "
" ++
  "/* The long double constants and the l variants of the math builtins
   (fabsl, floorl, ...), accepted where long double is binary64
   (x86_64-linux-ldbl64), x87 extended (x86_64-linux) or binary128
   (aarch64-linux). */
#if __LDBL_MANT_DIG__ == 53 || __LDBL_MANT_DIG__ == 64 || __LDBL_MANT_DIG__ == 113
" ++ String.join (longDoubleBuiltins.map fun b => s!"#define __lean_cfront_has_builtin_{b} 1\n") ++
  "#endif
"

/-- The directory the frontend's own headers are presumed to be in (#290):
the name of `<stdarg.h>` in line markers, positions and the AST's files
table is `<cfrontend-include>/stdarg.h`, wherever the headers are cached
(`directory`), so that no output depends on `$HOME` or `$XDG_CACHE_HOME`.
No file on the disk has this name. -/
def presumedDir : String := "<cfrontend-include>"

/-- The headers, as `(file name, text)` pairs. -/
def headers : List (String × String) :=
  [("complex.h", complex), ("float.h", float), ("limits.h", limits), ("math.h", math), ("stdarg.h", stdarg),
   ("stddef.h", stddef), ("tgmath.h", tgmath), (featuresName, features)]

/-- The headers of the setting `Env.minimalMath` (`minimal`): `headers`,
with the minimal `<math.h>` (`mathMinimal`) for `minimal`. The two sets
have the same names. -/
def headersFor (minimal : Bool) : List (String × String) :=
  if minimal then headers.map fun (n, t) => if n == "math.h" then (n, mathMinimal) else (n, t)
  else headers

/-- The name of the cache subdirectory for this version and the headers
`hs`: a different text gives a different directory. The hash has 16
hexadecimal digits, leading zeros included, so that the directory's path,
which every offset after an include of one of the headers counts, has one
length whatever the text (#365). -/
def dirNameOf (hs : List (String × String)) : String :=
  let h := hash (String.join (hs.map fun (n, t) => n ++ "\x00" ++ t ++ "\x00"))
  let digits := Nat.toDigits 16 h.toNat
  let hex := String.ofList (List.replicate (16 - digits.length) '0' ++ digits)
  s!"include-{versionString}-{hex}"

/-- The name of the cache subdirectory for this version and these headers:
a different text gives a different directory. -/
def dirName : String := dirNameOf headers

/-- The name of the cache subdirectory of `headersFor minimal`. -/
def dirNameFor (minimal : Bool) : String := if minimal then dirNameOf (headersFor true) else dirName

/-- The directory of the minimal headers (`headersFor true`) that goes
with the directory `dir` of the headers: its sibling `dirNameFor true`,
so that the probed environment, which names `dir` alone, names it too. -/
def minimalSibling (dir : String) : String :=
  let d := if dir.all (· == '/') then dir else (dir.dropEndWhile (· == '/')).toString
  match (System.FilePath.mk d).parent with
  | some p => (p / dirNameFor true).toString
  | none => dirNameFor true

/-- The directory that holds the headers (`headersFor minimal`):
`cfrontend/<dirNameFor minimal>` under `$XDG_CACHE_HOME`, or under
`$HOME/.cache`. -/
def directory (minimal : Bool := false) : IO (Except String System.FilePath) := do
  let nonEmpty (v : Option String) := v.bind fun d => if d.isEmpty then none else some d
  match nonEmpty (← IO.getEnv "XDG_CACHE_HOME"), nonEmpty (← IO.getEnv "HOME") with
  | some c, _ => return .ok (System.FilePath.mk c / "cfrontend" / dirNameFor minimal)
  | none, some h => return .ok (System.FilePath.mk h / ".cache" / "cfrontend" / dirNameFor minimal)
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

/-- The directory of the temporary files of `materialiseIn dir`: a sibling
of `dir` (`dir.tmp`), so that `dir` never holds anything but the headers,
even while they are written. -/
def tmpDirOf (dir : System.FilePath) : System.FilePath :=
  -- Without its trailing slashes, `d/` is `d`, whose sibling is `d.tmp`.
  let s := dir.toString
  let s := if s.all (· == '/') then s else (s.dropEndWhile (· == '/')).toString
  System.FilePath.mk (s ++ ".tmp")

/-- The entries of `dir` that are not the headers, as regular files of
their names (none for a directory that holds the headers alone): another
file, a directory (`host/`, of an older layout), a symbolic link, even to
the right text. -/
def strangers (dir : System.FilePath) : IO (Array String) := do
  let mut out := #[]
  for e in ← dir.readDir do
    let md ← try some <$> e.path.symlinkMetadata catch _ => pure none
    unless headers.any (·.1 == e.fileName) && md.map (·.type) == some .file do
      out := out.push e.fileName
  return out.qsort (· < ·)

/-- Write the headers (`headersFor minimal`) into `dir`, unless they are already there with the
right text, and return the directory, which must then hold nothing else
(#243): the external preprocessor searches it as a system directory, so a
file placed there (`site-length.h`) would be found by `#include
<site-length.h>`. An entry that is not one of the headers, as a regular
file, is an error naming it, which tells to remove it; a header that is a
symbolic link is replaced by the file. Each file is written under a
temporary name of its own (`uniqueSuffix`), in the sibling directory
`tmpDirOf dir`, and then renamed into `dir`, so concurrent calls, in one
process or in several, never see a partial file, never rename each other's
temporary file, and never see a temporary file in `dir`. (The built-in
preprocessor serves the headers from memory and never reads this
directory: `Env.frontendPath?`.) -/
def materialiseIn (dir : System.FilePath) (minimal : Bool := false) : IO (Except String String) := do
  try
    IO.FS.createDirAll dir
    let tmpDir := tmpDirOf dir
    IO.FS.createDirAll tmpDir
    for (name, text) in headersFor minimal do
      let path := dir / name
      let isFile ← try pure ((← path.symlinkMetadata).type == .file) catch _ => pure false
      let current ← if isFile then try some <$> IO.FS.readFile path catch _ => pure none else pure none
      if current != some text then
        let tmp := tmpDir / s!"{name}.tmp-{← uniqueSuffix}"
        IO.FS.writeFile tmp text
        IO.FS.rename tmp path
    let extra ← strangers dir
    unless extra.isEmpty do
      return .error s!"the directory of the frontend's own headers '{dir}' must hold them alone, \
        but it also has {", ".intercalate (extra.toList.map (s!"'{·}'"))}, which the external \
        preprocessor would find; remove {if extra.size == 1 then "it" else "them"}"
    return .ok dir.toString
  catch e =>
    return .error s!"cannot write the frontend's own headers into '{dir}': {e}"

/-- Why the directory `dir` is not exactly the headers (`headersFor minimal`), if it is not: an
entry that is not one of them as a regular file (`strangers`), or a header
whose bytes differ. Nothing is written. The external preprocessor checks
it before and after each run of the host compiler (`ExternalCpp.run`), so
that a file added after the probe, by another process, is refused rather
than found. -/
def validate (dir : String) (minimal : Bool := false) : IO (Option String) := do
  try
    let extra ← strangers dir
    unless extra.isEmpty do
      return some s!"the directory of the frontend's own headers '{dir}' must hold them alone, \
        but it now also has {", ".intercalate (extra.toList.map (s!"'{·}'"))}, which the external \
        preprocessor would find; remove {if extra.size == 1 then "it" else "them"}"
    for (name, text) in headersFor minimal do
      let b ← try some <$> IO.FS.readBinFile (System.FilePath.mk dir / name) catch _ => pure none
      unless b == some text.toUTF8 do
        return some s!"the frontend's header '{name}' in '{dir}' is missing or has other bytes than the frontend's"
    return none
  catch e => return some s!"cannot check the directory of the frontend's own headers '{dir}': {e}"

/-- Write the headers (`headersFor minimal`) into `directory minimal` (see
`materialiseIn`). -/
def materialise (minimal : Bool := false) : IO (Except String String) := do
  match ← directory minimal with
  | .error e => return .error e
  | .ok dir => materialiseIn dir minimal

end LeanCFrontend.Headers
