/* A variably modified parameter whose bound is behind a function type or
   an atomic pointer, and that the body reads the bound of, is split: the
   body recomputes the bound from the incoming parameter's type, through a
   call (and an atomic read) in the branch of `0 ? ... : 0` that is not
   evaluated, rather than evaluating the size expression again (#217). */
#include <stdio.h>
struct S { int x; };
static int hits;
static int a3[3];
static int (*get(void))[3] { return &a3; }
static int (*get2(int i, struct S s, double d, int *p, ...))[3] { return &a3; }
static int (*getk())[3] { return &a3; }
static int count(int n) { hits++; return n; }
int f(int n, int (*(*p)(void))[count(n)]) { return sizeof *p() / sizeof (*p())[0] + n; }
int g(int n, int (*(*p)(int, struct S, double, int *, ...))[count(n)]) {
  return sizeof *(*p)(0, (struct S){0}, 0, 0) / sizeof (int);
}
int h(int n, int (*(*p)())[count(n)]) { return sizeof *p() / sizeof (int); }
int k(int n, int (*_Atomic p)[count(n)]) { return sizeof *p / sizeof (*p)[0]; }
/* With a later parameter sharing the bound. */
int f2(int n, int (*(*p)(void))[count(n)], __typeof__(p) q) { return sizeof *q() / sizeof (int) + (p == q); }
int k2(int n, int (*_Atomic p)[count(n)], __typeof__(p) q) { return sizeof *q / sizeof (*q)[0] + (p == q); }
int v2(int n, int (*volatile _Atomic p)[count(n)]) { return sizeof *p / sizeof (*p)[0]; }
int main(void) {
  printf("%d %d %d\n", f(3, get), g(3, get2), h(3, getk));
  printf("%d\n", k(3, &a3));
  printf("%d %d %d\n", f2(3, get, get), k2(3, &a3, &a3), v2(3, &a3));
  printf("%d\n", hits);
  return 0;
}
