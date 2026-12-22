/* lean-cfront: -std=c17 */
/* The <math.h> builtins with nodes of their own (#230; docs/AST.md,
   Builtins), in an ISO dialect: each spelling, its type, and the
   conversion of its arguments to that type. */
double d(double x, double y) {
  return __builtin_floor(x) + __builtin_ceil(x) + __builtin_trunc(x) + __builtin_round(x) +
    __builtin_rint(x) + __builtin_fabs(x) + __builtin_copysign(x, y);
}
float f(float x, float y) {
  return __builtin_floorf(x) + __builtin_ceilf(x) + __builtin_truncf(x) + __builtin_roundf(x) +
    __builtin_rintf(x) + __builtin_fabsf(x) + __builtin_copysignf(x, y);
}
long double l(long double x, long double y) {
  return __builtin_floorl(x) + __builtin_ceill(x) + __builtin_truncl(x) + __builtin_roundl(x) +
    __builtin_rintl(x) + __builtin_fabsl(x) + __builtin_copysignl(x, y);
}
double conv(int i, float x) { return __builtin_floor(i) + __builtin_copysign(x, -1); }
float narrow(double x) { return __builtin_truncf(x); }
_Static_assert(__builtin_types_compatible_p(__typeof__(__builtin_floorf(1)), float), "float");
