/* Clang's elementwise minimum and maximum builtins on quiet and signalling
   NaN operands, outside the scope of FENV_ACCESS: minimum and maximum give
   a NaN when an operand is one, minimumNumber and maximumNumber give the
   number when only one operand is a NaN (a signalling one included), and a
   NaN when both are. NaN results are tested with `r != r`, since their
   payloads are unspecified. */
#include <stdio.h>
#include <string.h>

static double u2d(unsigned long long u) { double d; memcpy(&d, &u, sizeof d); return d; }
static float u2f(unsigned u) { float f; memcpy(&f, &u, sizeof f); return f; }
static unsigned long long d2u(double d) { unsigned long long u; memcpy(&u, &d, sizeof u); return u; }
static unsigned f2u(float f) { unsigned u; memcpy(&u, &f, sizeof u); return u; }

static void showd(const char *op, const char *a, const char *b, double r) {
  if (r != r) printf("%s(%s,%s) nan\n", op, a, b); else printf("%s(%s,%s) %llx\n", op, a, b, d2u(r));
}
static void showf(const char *what, float r) {
  if (r != r) printf("%s nan\n", what); else printf("%s %x\n", what, f2u(r));
}

int main(void) {
  volatile double q = u2d(0x7ff8000000000000ull), nq = u2d(0xfff8000000000001ull),
    s = u2d(0x7ff4000000000000ull), one = 1.0, nz = -0.0;
  volatile float qf = u2f(0x7fc00000u), sf = u2f(0x7fa00000u), onef = 1.0f, nzf = -0.0f;
  const double ops[] = { q, nq, s, one, nz };
  const char *names[] = { "q", "-q", "s", "1", "-0" };
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++) {
      volatile double a = ops[i], b = ops[j];
      showd("minimum", names[i], names[j], __builtin_elementwise_minimum(a, b));
      showd("maximum", names[i], names[j], __builtin_elementwise_maximum(a, b));
      showd("minimumnum", names[i], names[j], __builtin_elementwise_minimumnum(a, b));
      showd("maximumnum", names[i], names[j], __builtin_elementwise_maximumnum(a, b));
    }
  showf("f minimum(q,1)", __builtin_elementwise_minimum(qf, onef));
  showf("f maximum(1,s)", __builtin_elementwise_maximum(onef, sf));
  showf("f minimumnum(s,-0)", __builtin_elementwise_minimumnum(sf, nzf));
  showf("f maximumnum(-0,q)", __builtin_elementwise_maximumnum(nzf, qf));
  showf("f minimumnum(q,s)", __builtin_elementwise_minimumnum(qf, sf));
  return 0;
}
