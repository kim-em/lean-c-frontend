/* Matrix multiplication with doubles and integer checksums. */
#include <stdio.h>
#define N 4
static double a[N][N], b[N][N], c[N][N];
int main(void) {
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) { a[i][j] = i + j * 0.5; b[i][j] = (i == j) ? 2.0 : 0.25; }
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      double s = 0;
      for (int k = 0; k < N; k++) s += a[i][k] * b[k][j];
      c[i][j] = s;
    }
  unsigned long h = 5381;
  for (int i = 0; i < N; i++) {
    for (int j = 0; j < N; j++) { printf("%7.3f", c[i][j]); h = h * 33 + (unsigned long)(c[i][j] * 1000); }
    printf("\n");
  }
  printf("%lu\n", h);
  return (int)(h % 200);
}
