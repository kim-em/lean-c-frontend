/* K&R definitions with parameters of variably modified type are printed in
   K&R form, each parameter declared with its declared type, in the order
   the entry sets their bounds: the outermost bound of an array parameter
   (`[2]`, `[m]`, `[static 2]`) stays on it, which an incoming pointer to
   an incomplete array could not keep (#216). */
#include <stdio.h>
static char log_[32];
static int li;
static int mark(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
int f(a, n) int n; int a[2][n]; { return sizeof *a + n; }
int g(a, m, n) int m, n; int a[m][n]; { return sizeof *a; }
int h(a, n) int n; int a[static 2][n]; { return sizeof *a; }
/* Not split: the body does not read the bounds. */
int k(a, n) int n; int a[3][n]; { return a != 0; }
/* Declared in another order than the identifier list, with promoted
   parameters, and two variable dimensions (a `void *` incoming one). */
int r(p, c, q, n, x) char c; float x; int n; int (*q)[mark('a', n)]; int (*p)[mark('b', n)][mark('c', n)]; {
  return (int)(sizeof *q + sizeof *p) + c + (int)x;
}
/* A later parameter sharing a bound, and a volatile one. */
int s(p, n, q) int n; int (*volatile p)[mark('d', n)]; __typeof__(*p) *q; {
  return (int)(sizeof *q / sizeof (*q)[0]) + (p == q);
}
/* A pointer to a function returning a pointer to a variable length array. */
static int a3[3];
static int (*get(void))[3] { return &a3; }
int t(fp, n) int n; int (*(*fp)(void))[n]; { return (int)(sizeof *fp() / sizeof (int)); }
int main(void) {
  int x[2][3];
  int y[2][2][3];
  printf("%d %d %d %d\n", f(x, 3), g(x, 2, 3), h(x, 3), k(x, 3));
  printf("%d ", r(y, 'A', x, 3, 1.5f)); show();
  printf("%d ", s(x, 3, x)); show();
  printf("%d\n", t(get, 3));
  return 0;
}
