/* Float/double/int conversions and comparisons. */
#include <stdio.h>
int main(void) {
  float f = 0.1f; double d = f;
  printf("%.12f %d\n", d, d == 0.1);
  double big = 1e20; float fb = (float)big; printf("%g\n", fb);
  printf("%d %d %d\n", (int)-0.9, (int)2147483647.0, (int)-2147483648.0);
  printf("%u %lu\n", (unsigned)4294967295.0, (unsigned long)1.8e19);
  long long ll = (long long)-9.2e18; printf("%lld\n", ll);
  printf("%f %f\n", (double)123456789, (float)123456789);
  unsigned long ul = 18446744073709551615UL; printf("%.1f\n", (double)ul);
  float acc = 0; for (int i = 0; i < 10; i++) acc += 0.1f; printf("%.9g %d\n", acc, acc == 1.0f);
  double h = 0; for (int i = 0; i < 10; i++) h += 0.1; printf("%.17g\n", h);
  printf("%d %d %d\n", 1.0 < 2.0f, -0.0 == 0.0, 3.0 >= 3);
  printf("%g %g\n", 7.0 / 2, (double)(7 / 2));
  _Bool b = 0.0; _Bool b2 = -0.5; printf("%d %d\n", b, b2);
  float sub = 1e-45f; printf("%g\n", sub);
  return (int)(2.5 * 4);
}
