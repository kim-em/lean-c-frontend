/* Floating arithmetic and conversions. */
#include <stdio.h>
float half(float f) { return f / 2; }
int main(void) {
  float f = 1.5f;
  double d = 0.1;
  double e = 1e300;
  float tiny = 1e-40f;
  int i = 7;
  printf("%.9g %.17g %.17g\n", f * 3, d + 0.2, e * 10 / 10);
  printf("%.9g %.17g\n", half(3), (double)tiny);
  printf("%d %d %u\n", (int)-2.7, (int)2.7, (unsigned)3.99);
  printf("%.17g %.9g\n", i / 2.0, (float)i / 3);
  printf("%d %d %d\n", d < f, f == 1.5, 0.1f == 0.1);
  double neg = -0.0;
  printf("%g %g\n", neg, -neg);
  long long big = 9007199254740993LL;
  printf("%.17g %lld\n", (double)big, (long long)(double)big);
  f += 1; f *= 2.5; d -= f;
  printf("%.9g %.17g\n", f, d);
  float g = 0x1.fffffep+127f;
  printf("%.9g %a\n", g, 0x1.8p-3);
  return (int)(f * 2);
}
