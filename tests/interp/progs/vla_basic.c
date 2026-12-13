/* lean-cfront: --no-check (until the checker covers VLAs). Variable length arrays: one and two dimensions, runtime sizeof, pointer
   to VLA arithmetic, typedefs capturing their bounds. */
#include <stdio.h>
#include <stddef.h>
static int get(int x) { return x; }
int main(void) {
  int n = get(5), m = get(3);
  int a[n];
  for (int i = 0; i < n; i++) a[i] = i * i;
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  printf("%d %zu %zu\n", s, sizeof a, sizeof a / sizeof a[0]);
  double b[n][m];
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) b[i][j] = i + j / 4.0;
  printf("%zu %zu %zu\n", sizeof b, sizeof b[0], sizeof b[1][2]);
  double (*p)[m] = b;
  double (*q)[m] = p + 3;
  printf("%td %g %g\n", q - p, q[0][1], (*(p + 1))[2]);
  p++;
  printf("%g\n", p[0][0]);
  p += 2;
  printf("%g %td\n", **p, p - b);
  --p;
  printf("%g\n", p[1][2]);
  q = &b[4];
  printf("%td\n", q - p);
  typedef int Row[m];
  m = 100;
  Row r;
  printf("%zu %zu\n", sizeof r, sizeof(Row));
  Row *rp = (Row *)a;
  printf("%d %d\n", rp[1][0], (*rp)[2]);
  printf("%zu\n", sizeof(int[n][m]));
  char c[get(7)];
  printf("%zu\n", sizeof c);
  ptrdiff_t d = &a[n - 1] - &a[0];
  printf("%td\n", d);
  return (int)(sizeof(b) / 8);
}
