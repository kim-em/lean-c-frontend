/* The exceptions of Clang's elementwise minimum and maximum builtins, in
   the scope of FENV_ACCESS ON: IEEE 754-2019 raises invalid exactly when an
   operand is a signalling NaN, and nothing else, and a NaN result is quiet
   (tested with `r == r`, which raises invalid only for a signalling NaN).
   A call whose result is discarded still raises. flags.out is IEEE's
   answer; the bundled Clang departs from it (flags.clang, docs/INTERP.md):
   it raises invalid for a quiet NaN operand too, returns a signalling NaN
   operand unquietened, and removes a call whose result is discarded. */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON

static double u2d(unsigned long long u) { double d; memcpy(&d, &u, sizeof d); return d; }
static float u2f(unsigned u) { float f; memcpy(&f, &u, sizeof f); return f; }

static const char *ops[] = { "minimum", "maximum", "minimumnum", "maximumnum" };

static double appd(int op, double a, double b) {
  switch (op) {
  case 0: return __builtin_elementwise_minimum(a, b);
  case 1: return __builtin_elementwise_maximum(a, b);
  case 2: return __builtin_elementwise_minimumnum(a, b);
  default: return __builtin_elementwise_maximumnum(a, b);
  }
}
static float appf(int op, float a, float b) {
  switch (op) {
  case 0: return __builtin_elementwise_minimum(a, b);
  case 1: return __builtin_elementwise_maximum(a, b);
  case 2: return __builtin_elementwise_minimumnum(a, b);
  default: return __builtin_elementwise_maximumnum(a, b);
  }
}

/* The exceptions raised, as letters. */
static void flags(char *out) {
  int e = fetestexcept(FE_ALL_EXCEPT);
  out[0] = e & FE_INVALID ? 'i' : '-'; out[1] = e & FE_DIVBYZERO ? 'z' : '-';
  out[2] = e & FE_OVERFLOW ? 'o' : '-'; out[3] = e & FE_UNDERFLOW ? 'u' : '-';
  out[4] = e & FE_INEXACT ? 'x' : '-'; out[5] = 0;
}

static void reportd(int op, const char *a, const char *b, double r) {
  char f[6];
  flags(f);
  if (r == r) { printf("%s(%s,%s): %s %g\n", ops[op], a, b, f, r); return; }
  feclearexcept(FE_ALL_EXCEPT);
  int eq = r == r;
  printf("%s(%s,%s): %s nan %s\n", ops[op], a, b, f,
         fetestexcept(FE_INVALID) || eq ? "signalling" : "quiet");
}

static void reportf(int op, const char *a, const char *b, float r) {
  char f[6];
  flags(f);
  if (r == r) { printf("f %s(%s,%s): %s %g\n", ops[op], a, b, f, (double)r); return; }
  feclearexcept(FE_ALL_EXCEPT);
  int eq = r == r;
  printf("f %s(%s,%s): %s nan %s\n", ops[op], a, b, f,
         fetestexcept(FE_INVALID) || eq ? "signalling" : "quiet");
}

int main(void) {
  double dv[5];
  float fv[5];
  dv[0] = u2d(0x7ff4000000000000ull); dv[1] = u2d(0x7ff8000000000000ull); dv[2] = 1.0;
  dv[3] = -0.0; dv[4] = u2d(0x0000000000000001ull);
  fv[0] = u2f(0x7fa00000u); fv[1] = u2f(0x7fc00000u); fv[2] = 1.0f; fv[3] = -0.0f;
  fv[4] = u2f(0x00000001u);
  const char *names[] = { "s", "q", "1", "-0", "tiny" };
  for (int op = 0; op < 4; op++)
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) {
        feclearexcept(FE_ALL_EXCEPT);
        double r = appd(op, dv[i], dv[j]);
        reportd(op, names[i], names[j], r);
        feclearexcept(FE_ALL_EXCEPT);
        float rf = appf(op, fv[i], fv[j]);
        reportf(op, names[i], names[j], rf);
      }
  /* Discarded results still raise. */
  volatile double s = dv[0], one = 1.0;
  char f[6];
  feclearexcept(FE_ALL_EXCEPT);
  (void)__builtin_elementwise_minimumnum(s, one);
  flags(f);
  printf("discarded minimumnum(s,1): %s\n", f);
  feclearexcept(FE_ALL_EXCEPT);
  __builtin_elementwise_maximum(one, s);
  flags(f);
  printf("discarded maximum(1,s): %s\n", f);
  return 0;
}
