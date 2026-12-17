/* Automatic initialisers whose steps are in initialiser-list order (C11
   6.7.9p19, issue #166) rather than layout order: designators against
   layout, nested designators, GNU ranges (their value evaluated once),
   overrides, strings, unions, compound literals and volatile objects. The
   values do not depend on the order, which docs/AST.md fixes and GCC does
   not follow; the steps' order itself is tested on the AST
   (tests/LeanCFrontendTests/Bodies.lean, tests/json/run.sh). */
#include <stdio.h>
struct P { int x, y; };
struct Q { struct P p; int z; char s[4]; };
union U { int i; char c; };
int n;
int next(void) { return ++n; }
int sum(const int *a, int k) { int t = 0; for (int i = 0; i < k; i++) t = t * 10 + a[i]; return t; }
int main(void) {
  int a[2] = { [1] = 2, [0] = 1 };
  int b[5] = { [4] = 1, [0 ... 2] = next(), [1] = 3 };
  int c[4] = { [2] = 1, 2, [0] = 3 };
  struct Q q = { .z = 1, .p.y = 2, .p.x = 3, .s = "ab", .s[0] = 'z' };
  struct Q r = { .s = "xyz", .z = 5, .p = { .y = 1 } };
  struct P ps[3] = { [2].y = 4, [0 ... 1] = { next(), 6 }, [2].x = 7 };
  union U u = { .c = 9, .i = 300 };
  volatile int v[3] = { [2] = 5, [0] = 6 };
  volatile struct P vp = { .y = 1, .x = 2 };
  int *lit = (int[3]){ [2] = 7, [0] = next() };
  const int k[3] = { [2] = 9, [1] = 8 };
  const struct P cp = { .y = 4, .x = next() };
  printf("%d %d %d\n", sum(a, 2), sum(b, 5), sum(c, 4));
  printf("%d %d %d %s\n", q.p.x, q.p.y, q.z, q.s);
  printf("%d %d %d %s\n", r.p.x, r.p.y, r.z, r.s);
  printf("%d %d %d %d %d %d\n", ps[0].x, ps[0].y, ps[1].x, ps[1].y, ps[2].x, ps[2].y);
  printf("%d %d %d %d %d %d\n", u.i, v[0], v[1], v[2], vp.x, vp.y);
  printf("%d %d %d %d %d %d\n", sum(lit, 3), sum(k, 3), cp.x, cp.y, n, (int)sizeof b);
  return 0;
}
