/* Variably modified types: VLA objects, pointers to VLAs, VLA typedefs and
   parameters, `[*]` in prototypes, runtime sizeof, casts and type names,
   and jumps out of the scope of VLAs. */
#include <stddef.h>

int sum(int n, int m, int a[n][m]);
int sum(int, int, int a[*][*]);
void fill(int n, int (*p)[n]);
size_t rows(int n, int a[][n + 1]);

int sum(int n, int m, int a[n][m]) {
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) s += a[i][j];
  return s;
}

void fill(int n, int (*p)[n]) {
  for (int i = 0; i < n; i++) (*p)[i] = i;
}

size_t rows(int n, int a[][n + 1]) { return sizeof a[0] / sizeof a[0][0]; }

ptrdiff_t diff(int n, int k) {
  int a[k][n];
  int (*p)[n] = a;
  int (*q)[n] = a + k;
  p += 1;
  p++;
  return q - p;
}

size_t sizes(int n) {
  typedef char T[n];
  n++;
  T x;
  size_t s = sizeof x + sizeof(T) + sizeof(int[n][2]);
  int (*r)[n] = (int (*)[n])0;
  return s + sizeof *r + _Alignof(int[n]);
}

int jumps(int n) {
  int t = 0;
  for (int i = 0; i < n; i++) {
    double d[i + 1];
    d[i] = i;
    if (i == 1) continue;
    if (i == 3) break;
    t += (int)d[i];
  }
  {
    int v[n];
    v[0] = 1;
    if (n > 5) goto out;
    t += v[0];
  }
out:
  switch (n) {
  case 1: {
    char c[n];
    c[0] = 1;
    return c[0];
  }
  default:
    break;
  }
  return t;
}
