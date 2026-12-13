/* Comma, conditional and logical operators with side effects. */
#include <stdio.h>
static int calls;
static int t(int v) { calls++; return v; }
int main(void) {
  int i = 0;
  int a = (i++, i++, i);
  printf("%d %d\n", a, i);
  int r = t(0) && t(1); printf("%d %d\n", r, calls);
  r = t(1) || t(1); printf("%d %d\n", r, calls);
  r = t(0) ? t(5) : t(6); printf("%d %d\n", r, calls);
  int x = 5; int y = x > 3 ? x++ : x--; printf("%d %d\n", x, y);
  int j = 0; int s = 0; while (j < 10 && (s += j, ++j)) ; printf("%d %d\n", j, s);
  int p = 1; p = p++ ? 10 : 20; printf("%d\n", p);
  int k = 0; k = (k++, k + 5);
  printf("%d\n", k);
  return 0;
}
