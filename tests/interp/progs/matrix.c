/* Matrix multiplication and two-dimensional arrays. */
#include <stdio.h>
#define N 4
static void mul(int a[N][N], int b[N][N], int c[N][N]) {
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { c[i][j] = 0; for (int k = 0; k < N; k++) c[i][j] += a[i][k] * b[k][j]; }
}
int main(void) {
  int a[N][N], b[N][N], c[N][N];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { a[i][j] = i + j; b[i][j] = i == j ? 2 : (i - j); }
  mul(a, b, c);
  for (int i = 0; i < N; i++) { for (int j = 0; j < N; j++) printf("%4d", c[i][j]); printf("\n"); }
  double d[2][3] = { {1.5, 2.5, 3.5}, {4, 5, 6} }; double s = 0;
  for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) s += d[i][j];
  printf("%.2f\n", s);
  char grid[3][4] = { "abc", "def", "ghi" };
  for (int i = 0; i < 3; i++) printf("%s%c", grid[i], i == 2 ? '\n' : ',');
  return c[3][3] & 0xff;
}
