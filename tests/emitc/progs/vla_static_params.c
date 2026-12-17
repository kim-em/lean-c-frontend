/* Parameters declared with [static n] (#148): the elaborated parameter
   keeps the minimum, and --emit=c prints the array declarator again, with
   the pointer's qualifiers in the brackets. */
#include <stdio.h>

static int sum(int a[static 3]) { return a[0] + a[1] + a[2]; }
static int corner(int n, int b[const static 2][n]) { return b[1][n - 1]; }
static int last(int n, int c[restrict static 4]) { return c[3] + n; }
static int deref(int *d[static 1]) { return *d[0]; }
static int atom(int e[_Atomic static 2]) { return e[1]; }
static int vla_min(int n, int f[static n]) { return f[n - 1]; }
/* The largest length GCC accepts with a variable length array element,
   which --emit=c prints as a constant that elaborates again. */
int widest(int n, int g[static 9223372036854775807][n]) { return g != 0; }

int main(void) {
  int x[4][2] = {{1, 2}, {3, 4}, {5, 6}, {7, 8}};
  int z[5] = {1, 2, 3, 4, 5};
  int *q = z;
  int *qs[1] = {q};
  int y[3] = {1, 2, 3};
  printf("%d %d %d %d %d %d\n", sum(y), corner(2, x), last(1, q), deref(qs), atom(y), vla_min(3, y));
  return 0;
}
