/* Array sizes that divide the size of a parameter's variable length array:
   by its element's size, which the output reads back as the parameter's
   bound, and by anything else, which it keeps as written
   (`sizeof *(1 ? p : 0) / 2` is not `sizeof *p / sizeof (*p)[0]`, #198). */
#include <stdio.h>
int f(int n, int (*p)[n]) {
  char a[sizeof *(1 ? p : 0) / 2];
  char b[sizeof *p / 2];
  char c[sizeof *p / sizeof (*p)[0]];
  char d[sizeof *p / sizeof (char[4])];
  return sizeof a + 100 * sizeof b + 10000 * sizeof c + 1000000 * sizeof d;
}
int g(int n, int (*p)[n][n]) {
  char a[sizeof *p / sizeof (*p)[0]];
  char b[sizeof *p / sizeof (int[n])];
  char c[sizeof *p / (2 * sizeof (*p)[0])];
  return sizeof a + 100 * sizeof b + 10000 * sizeof c;
}
int main(void) {
  int x[3], y[4][4];
  printf("%d %d\n", f(3, &x), g(4, &y));
  return 0;
}
