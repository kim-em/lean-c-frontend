/* Signalling-NaN operands of the exact operations (-x, fabs, copysign,
   conj, a same-type conversion): one permitted result each (#127), so
   the interpreter must agree with GCC exactly. The checks of
   tests/interp/floating/snan_exact.c and snan_exact_ld.c, printed. The
   interpreter does not let a program read a NaN's payload bytes, so the
   result encodings are compared with GCC's by tests/interp/exact-nan.sh. */
#include <stdio.h>
#include <complex.h>
#include <string.h>
static int dbl(void) {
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
static int ldbl(void) {
  unsigned char b[16] = {0};
  unsigned char p[16] = {0};
  long double x, y;
  /* signalling NaN: exponent all ones, integer bit set, quiet bit clear */
  b[0] = 1; b[7] = 0x80; b[8] = 0xff; b[9] = 0x7f;
  /* pseudo-NaN: exponent all ones, integer bit clear */
  p[0] = 1; p[8] = 0xff; p[9] = 0x7f;
  memcpy(&x, b, 10);
  memcpy(&y, p, 10);
  long double n = -x;
  long double a = __builtin_fabsl(n);
  long double c = __builtin_copysignl(y, n);
  long double s = (long double)x;
  long double t = (long double)y;
  return (n == n) + (__builtin_copysignl(1.0L, n) != -1.0L) +
         (a == a) + (__builtin_copysignl(1.0L, a) != 1.0L) +
         (__builtin_copysignl(1.0L, c) != -1.0L) + (s == s) +
         (t == t) + (__builtin_copysignl(1.0L, t) != 1.0L);
}
int main(void) {
  printf("%d %d\n", dbl(), ldbl());
  return 0;
}
