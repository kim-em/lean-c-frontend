/* Multi-dimensional arrays, sizeof, decay. */
#include <stdio.h>
int sum(int n, int (*m)[3]) {
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < 3; j++) s += m[i][j];
  return s;
}
int first(int v[]) { return v[0]; }
int main(void) {
  int m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
  int flat[] = { 7, 8, 9, 10 };
  char s[] = "abc";
  printf("%d %d %d\n", sum(2, m), first(flat), first(m[1]));
  printf("%zu %zu %zu %zu\n", sizeof m, sizeof m[0], sizeof flat / sizeof flat[0], sizeof s);
  int (*row)[3] = m + 1;
  printf("%d %d\n", (*row)[2], row[0][1]);
  char grid[3][4] = { "ab", "cde", "f" };
  for (int i = 0; i < 3; i++) printf("%s.", grid[i]);
  printf("\n");
  return m[1][1];
}
