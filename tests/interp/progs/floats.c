/* Float and double arithmetic, conversions and printing. */
#include <stdio.h>
int main(void) {
  double a = 1.0 / 3.0, b = 0.1 + 0.2;
  printf("%f %e %g\n", a, a, a);
  printf("%.17g %d\n", b, b == 0.3);
  float f = 1.0f / 3.0f;
  printf("%.10f %f\n", f, (double)f * 3);
  printf("%g %g %g %g\n", 100000.0, 1000000.0, 1e-4, 1e-5);
  printf("%.3e %.0f %.0f %.0f\n", 12345.678, 0.5, 1.5, 2.5);
  printf("%8.3f|%-8.2f|%+.1f|% .2f|%08.2f\n", 3.14159, 2.5, 7.25, 1.0, -3.5);
  printf("%#g %#.0f %G %E\n", 1.0, 3.0, 1e-10, 123.0);
  int i = (int)3.99, j = (int)-3.99; unsigned u = (unsigned)4e9;
  printf("%d %d %u\n", i, j, u);
  double big = 9007199254740993.0; long long ll = 9007199254740993LL;
  printf("%.1f %.1f\n", big, (double)ll);
  float g = 16777217; printf("%.1f\n", g);
  printf("%g\n", __builtin_sqrt(2.0));
  printf("%g %g\n", __builtin_fabs(-2.5), -0.0);
  double z = 0.0; printf("%f %f\n", 1.0 / z, -1.0 / z);
  printf("%d %d %d\n", a < b, a > b, a != a);
  printf("%f\n", 1e300 * 1e10);
  printf("%.20f\n", 1e-300 * 1e-20);
  printf("%g\n", 5e-324);
  float h = 1e38f; h *= 10; printf("%f\n", h);
  printf("%.3f\n", (float)0.1 + (float)0.2);
  return 0;
}
