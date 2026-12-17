/* Calls that meet the precondition of [static n] parameters (C11
   6.7.6.3p7): exactly n elements, more, from inside an array, rows of a
   two-dimensional array as variable length array elements, and an array
   of pointers. */
#include <stdio.h>
static int sum3(const int a[static 3]) { return a[0] + a[1] + a[2]; }
static int rows(int n, int a[static 2][n]) { return a[0][0] + a[1][n - 1]; }
static int first(int *p[static 1]) { return *p[0]; }
int main(void) {
  int x[5] = {1, 2, 3, 4, 5};
  int m[3][2] = {{1, 2}, {3, 4}, {5, 6}};
  int *ps[1] = {&x[4]};
  printf("%d %d %d\n", sum3(x), sum3(x + 2), sum3(&x[2]));
  printf("%d %d %d\n", rows(2, m), rows(2, m + 1), first(ps));
  return 0;
}
