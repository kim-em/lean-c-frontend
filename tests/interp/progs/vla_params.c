/* lean-cfront: --no-check (until the checker covers VLAs). Variably modified parameters: their bounds are evaluated on entry. */
#include <stdio.h>
static int calls;
static int f(int x) { calls++; return x; }
static long sum(int n, int m, int a[n][m]) {
  long s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) s += a[i][j];
  return s + (long)sizeof *a;
}
static void fill(int n, int m, int (*a)[m]) {
  m = 1000;  /* does not change the type of a */
  for (int i = 0; i < n; i++)
    for (int j = 0; j < (int)(sizeof a[0] / sizeof a[0][0]); j++) a[i][j] = i * 10 + j;
}
static int side(int n, int a[f(n)][f(n + 1)]) {
  return (int)(sizeof a[0] / sizeof(int)) + a[1][0];
}
static int rows(int n, int (*a)[n], int (*b)[n]) { return (int)(b - a); }
int main(void) {
  int n = 4, m = 3;
  int a[n][m];
  fill(n, m, a);
  printf("%ld\n", sum(n, m, a));
  int r = side(2, a);
  printf("%d %d\n", r, calls);
  printf("%d\n", rows(m, a, a + 2));
  int x[6][2] = {{0}};
  x[1][0] = 7;
  r = side(1, x);
  printf("%d %d\n", r, calls);
  return 0;
}
