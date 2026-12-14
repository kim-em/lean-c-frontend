/* Block-scope statics of variably modified type (lifted, with a `vmStatic`
   statement) of the same name in two units: linking renames the lifted
   objects, and their `vmStatic` statements with them. */
#include <stdio.h>
int other(int n, int m);
static int a[4][4];
static int f(int n, int m) {
  static int (*p)[n][m];
  static int (*q)[n] = (int (*)[n])a;
  if (!p) p = (int (*)[n][m])a;
  (*p)[1][1] += 1;
  return (int)sizeof **p + (int)sizeof *q + (*p)[1][1];
}
int main(void) {
  int r = f(2, 3);
  r += f(2, 3);
  int o = other(3, 2);
  printf("%d %d\n", r, o);
  return 0;
}
