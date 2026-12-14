/* Functions with variably modified parameters defined here and called from
   main.c with arrays of several sizes, and a pointer to a VLA type. */
#include <stddef.h>
long trace(int n, int m[n][n]) { long t = 0; for (int i = 0; i < n; i++) t += m[i][i]; return t; }
void fill(int rows, int cols, int (*m)[cols]) {
  for (int i = 0; i < rows; i++)
    for (int j = 0; j < cols; j++) m[i][j] = i * cols + j;
}
size_t row_bytes(int cols, int (*m)[cols]) { return sizeof *m; }
