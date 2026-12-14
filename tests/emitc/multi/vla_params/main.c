#include <stdio.h>
#include <stddef.h>
long trace(int n, int m[*][*]);
void fill(int, int cols, int (*)[cols]);
size_t row_bytes(int cols, int (*)[cols]);
int main(void) {
  int a[3][3], b[4][5];
  fill(3, 3, a);
  fill(4, 5, b);
  int n = 5;
  int (*c)[n] = (int (*)[n])b;
  printf("%ld %d %d %zu %zu %d\n", trace(3, a), b[3][4], c[1][1], row_bytes(5, b), row_bytes(3, a), a[2][1]);
  return 0;
}
