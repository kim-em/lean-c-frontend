/* lean-cfront: --no-check (until the checker covers VLAs). VLAs in loops and nested blocks, left by break, continue, goto and
   return; sizeof with operands that are evaluated (VLA types) or not. */
#include <stdio.h>
static int depth(int n) {
  if (n == 0) return 0;
  int v[n];
  for (int i = 0; i < n; i++) v[i] = n;
  int r = depth(n - 1);
  return r + v[n - 1];
}
static int find(int n, int key) {
  for (int k = 1; k <= n; k++) {
    int t[k];
    for (int i = 0; i < k; i++) t[i] = i * k;
    for (int i = 0; i < k; i++)
      if (t[i] == key) return k;
  }
  return -1;
}
int main(void) {
  int total = 0;
  for (int k = 1; k < 6; k++) {
    char buf[k];
    if (k == 2) continue;
    if (k == 5) break;
    buf[k - 1] = (char)k;
    total += buf[k - 1] + (int)sizeof buf;
  }
  printf("%d\n", total);
  int i = 0;
again:
  {
    int w[i + 1];
    w[i] = i;
    if (i < 4) { i++; goto again; }
    printf("%d %zu\n", w[i], sizeof w);
  }
  int j = 0;
  while (1) {
    int z[3 + j];
    z[0] = j;
    if (++j > 3) goto out;
  }
out:
  printf("%d\n", j);
  printf("%d %d\n", depth(5), find(6, 12));
  int n = 3, cnt = 0;
  int (*p)[n] = 0;
  size_t s1 = sizeof(int[++cnt]);            /* evaluated: VLA type name */
  int arr[2][n];
  p = arr;
  size_t s2 = sizeof(*p);                     /* VLA lvalue, no side effect */
  size_t s3 = sizeof(cnt++);                  /* not evaluated */
  int vv[n][n];
  int k = 0;
  size_t s4 = sizeof vv[k++];                 /* evaluated (VLA operand) */
  printf("%zu %zu %zu %zu %d %d\n", s1, s2, s3, s4, cnt, k);
  int r = ({ int t[n]; t[0] = 4; t[0] + (int)sizeof t; });
  printf("%d\n", r);
  {
    int outer[n];
    outer[0] = 1;
    {
      int inner[n + 1];
      inner[n] = outer[0] + 1;
      printf("%d\n", inner[n]);
    }
  }
  return find(4, 9);
}
