/* Variably modified types through --emit=c: bounds set once, declarations
   after their bounds, parameters whose bounds the body uses, casts and type
   names, statement expressions and jumps out of VLA scopes. */
#include <stdio.h>

static int sum(int n, int m, int a[n][m]) {
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) s += a[i][j] * (int)sizeof a[i];
  return s;
}

static size_t inner(int n, int (*p)[n][n + 1]) { return sizeof **p; }

int main(void) {
  int n = 3, m = 4;
  int a[n][m];
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) a[i][j] = i * m + j;
  printf("%d\n", sum(n, m, a));
  typedef int Row[m];
  m = 9;
  Row r;
  Row *pr = &r;
  printf("%zu %zu %zu\n", sizeof r, sizeof *pr, sizeof(Row[n]));
  int sq[n][n];
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) sq[i][j] = i * n + j;
  void *vs = sq;
  int (*q)[n] = (int (*)[n])vs;
  q++;
  printf("%td %d\n", q - (int (*)[n])vs, (*q)[0]);
  int b[2][n][n + 1];
  printf("%zu\n", inner(n, b));
  int v = ({ int t[n]; t[0] = 5; t[0] + (int)sizeof t; });
  printf("%d\n", v);
  int k = 0;
again:
  if (k < 3) {
    char c[k + 1];
    c[k] = (char)k;
    k++;
    if (c[k - 1] == 1) goto again;
    printf("%zu\n", sizeof c);
    goto again;
  }
  for (int i = 1; i < 5; i++) {
    long l[i];
    if (i == 2) continue;
    if (i == 4) break;
    printf("%zu\n", sizeof l);
  }
  return (int)(sizeof(int[n]) / sizeof(int)) - 3;
}
