/* Arrays as parameters, pointers to arrays and arrays of pointers. */
#include <stdio.h>
static int total(int n, int a[static 1]) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
static void fill(int (*m)[3], int rows) { for (int i = 0; i < rows; i++) for (int j = 0; j < 3; j++) m[i][j] = i - j; }
static const char *names[] = { "zero", "one", "two", NULL };
int main(void) {
  int a[4] = { 1, 2, 3, 4 }; printf("%d\n", total(4, a));
  int m[2][3]; fill(m, 2); printf("%d %d\n", m[0][2], m[1][0]);
  for (const char **p = names; *p; p++) printf("%s ", *p);
  printf("\n%zu\n", sizeof names / sizeof *names);
  int *ptrs[3] = { &a[3], &a[0], &a[1] }; printf("%d\n", *ptrs[0] * 100 + *ptrs[1] * 10 + *ptrs[2]);
  return 0;
}
