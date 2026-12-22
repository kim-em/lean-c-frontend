/* expect-floating: forced */
/* x87 long double: -x, fabsl, copysignl and a conversion to long double
   of a signalling NaN, and of an unsupported encoding (a pseudo-NaN, with
   the explicit integer bit clear), are exact (#127). The program exits 0. */
#include <string.h>
int main(void) {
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
         (__builtin_copysignl(1.0L, c) != -1.0L) + (s == s);
}
