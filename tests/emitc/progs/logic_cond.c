/* Short-circuit operators, conditional operator, comma operator. */
#include <stdio.h>
int trace;
int t(int v) { trace = trace * 10 + v; return v; }
int main(void) {
  int r1 = t(0) && t(1);
  int r2 = t(2) || t(3);
  int r3 = (t(4), t(5));
  printf("%d %d %d %d\n", r1, r2, r3, trace);
  int *p = 0; int x = 3;
  int *q = x ? &x : p;
  const char *s = x > 2 ? "big" : "small";
  double d = x ? 1 : 2.5;
  printf("%d %s %g\n", *q, s, d);
  int a = 0, b = 0;
  x ? (a = 1) : (b = 1);
  printf("%d %d %d\n", a, b, !p && q);
  void *v = x ? (void *)q : (int *)0;
  printf("%d\n", v == q);
  long w = (x--, x--, x);
  return (int)w + (p ? 1 : 0);
}
