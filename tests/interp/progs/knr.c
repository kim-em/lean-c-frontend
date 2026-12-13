/* K&R-style definitions with promoted parameters. */
#include <stdio.h>
int kadd(a, b) int a; int b; { return a + b; }
double kf(f, c, s) float f; char c; short s; { return f * 2 + c + s; }
int kdefault(x) int x; { return x * 3; }
int fwd();
int main(void) {
  printf("%d\n", kadd(2, 3));
  printf("%g\n", kf(1.25f, 'A', (short)-1));
  printf("%d %d\n", kdefault(4), fwd(5));
  printf("%zu\n", sizeof(kf(1, 2, 3)));
  return 0;
}
int fwd(n) int n; { return n + 100; }
