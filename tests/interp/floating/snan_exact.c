/* expect-floating: forced */
/* The exact operations (-x, fabs, copysign, conj, a conversion to the
   operand's own type) give exactly one permitted result for every operand,
   signalling NaNs included (#127): none is free. The comparisons are not
   counted either. The program exits 0. */
#include <complex.h>
#include <string.h>
int main(void) {
  unsigned long long u = 0x7ff0000000000001ULL;
  unsigned v = 0x7f800001u;
  double x;
  float f;
  memcpy(&x, &u, sizeof x);
  memcpy(&f, &v, sizeof f);
  double n = -x;
  float nf = -f;
  double a = __builtin_fabs(n);
  float af = __builtin_fabsf(nf);
  double c = __builtin_copysign(x, n);
  float cf = __builtin_copysignf(f, nf);
  double s = (double)x;
  float sf = (float)f;
  double _Complex z = 1.0 + 0.0 * I;
  __imag__ z = x;
  double _Complex w = conj(z);
  double _Complex mz = -z;
  return (n == n) + (__builtin_copysign(1.0, n) != -1.0) +
         (a == a) + (__builtin_copysign(1.0, a) != 1.0) +
         (af == af) + (__builtin_copysignf(1.0f, af) != 1.0f) +
         (c == c) + (__builtin_copysign(1.0, c) != -1.0) +
         (cf == cf) + (__builtin_copysignf(1.0f, cf) != -1.0f) +
         (__builtin_copysign(1.0, __builtin_copysign(2.0, n)) != -1.0) +
         (s == s) + (sf == sf) +
         (__imag__ w == __imag__ w) + (__builtin_copysign(1.0, __imag__ w) != -1.0) +
         (__real__ w != 1.0) + (__real__ mz != -1.0) +
         (__builtin_copysign(1.0, __imag__ mz) != -1.0);
}
