/* GNU statement expressions. */
#include <stdio.h>
#define MAX(a, b) ({ __typeof__(a) _a = (a); __typeof__(b) _b = (b); _a > _b ? _a : _b; })
int calls;
int f(int x) { calls++; return x; }
int main(void) {
  int m = MAX(f(3), f(7));
  int v = ({ int t = 5; t * t; });
  ({ printf("void stmt expr\n"); });
  int w = ({ int acc = 0; for (int i = 0; i < 4; i++) acc += i; acc; }) + 1;
  double d = ({ 1.5; }) * 2;
  struct sa { int a; } s = ({ struct sa tmp = { 8 }; tmp; });
  printf("%d %d %d %d %g %d\n", m, calls, v, w, d, s.a);
  int z = ({ int q = 1; if (q) q = 2; q; });
  ({ int unused = 0; (void)unused; if (z) { } });
  return z + m;
}
