/* The <math.h> builtins with nodes of their own (#230; docs/AST.md,
   Builtins): __builtin_floor, ceil, trunc, round and rint, copysign and
   fabs, in their double, float (f) and long double (l) forms, on halfway
   cases, signed zeros, values beyond the formats' integral range,
   infinities and NaNs. GCC at -O0 calls libm for the roundings. */
#include <stdio.h>
#include <string.h>

static void pd(const char *w, double x) {
  unsigned long long u;
  memcpy(&u, &x, sizeof u);
  printf("%s %a %llx\n", w, x, u);
}

static void pf(const char *w, float x) {
  unsigned u;
  memcpy(&u, &x, sizeof u);
  printf("%s %a %x\n", w, (double)x, u);
}

static void pl(const char *w, long double x) { printf("%s %La\n", w, x); }

int main(void) {
  double v[] = { 2.5, -2.5, 0.5, -0.5, 1.5, -1.5, 0.0, -0.0, 3.0, -7.25, 1e300, -1e-300,
                 4503599627370495.5, -4503599627370495.5, 9007199254740993.0,
                 1.0 / 0.0, -1.0 / 0.0, 0.49999999999999994, 8388607.5, -8388608.5 };
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) {
    double x = v[i];
    pd("floor", __builtin_floor(x));
    pd("ceil", __builtin_ceil(x));
    pd("trunc", __builtin_trunc(x));
    pd("round", __builtin_round(x));
    pd("rint", __builtin_rint(x));
    pd("fabs", __builtin_fabs(x));
    pd("copysign", __builtin_copysign(3.0, x));
    pd("copysign-neg", __builtin_copysign(x, -1.0));
    float f = (float)x;
    pf("floorf", __builtin_floorf(f));
    pf("ceilf", __builtin_ceilf(f));
    pf("truncf", __builtin_truncf(f));
    pf("roundf", __builtin_roundf(f));
    pf("rintf", __builtin_rintf(f));
    pf("fabsf", __builtin_fabsf(f));
    pf("copysignf", __builtin_copysignf(2.0f, f));
    long double l = x * 1.25L;
    pl("floorl", __builtin_floorl(l));
    pl("ceill", __builtin_ceill(l));
    pl("truncl", __builtin_truncl(l));
    pl("roundl", __builtin_roundl(l));
    pl("rintl", __builtin_rintl(l));
    pl("fabsl", __builtin_fabsl(l));
    pl("copysignl", __builtin_copysignl(2.0L, l));
  }
  /* The sign of a NaN, which copysign sets and fabs clears. */
  double nan = __builtin_nan(""), m = __builtin_copysign(nan, -1.0), a = __builtin_fabs(m);
  unsigned char mb[8], ab[8];
  memcpy(mb, &m, 8);
  memcpy(ab, &a, 8);
  printf("%d %d\n", mb[7] >> 7, ab[7] >> 7);
  /* The arguments convert to the parameter type. */
  pd("int", __builtin_floor(7));
  pf("double", __builtin_floorf(2.75));
  return (int)__builtin_round(2.5);
}
