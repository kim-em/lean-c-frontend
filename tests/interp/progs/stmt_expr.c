/* GNU statement expressions. */
#include <stdio.h>
#define MAX(a, b) ({ __typeof__(a) _a = (a); __typeof__(b) _b = (b); _a > _b ? _a : _b; })
int main(void) {
  int i = 3, j = 7;
  int m = MAX(i++, j++);
  printf("%d %d %d\n", m, i, j);
  int v = ({ int t = 0; for (int k = 0; k < 5; k++) t += k; t; });
  printf("%d\n", v);
  ({ puts("void stmt expr"); });
  int w = ({ int a = 2; ({ int b = a * 10; b + 1; }); });
  printf("%d\n", w);
  return 0;
}
