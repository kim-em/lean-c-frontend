/* Pointers, arrays and pointer arithmetic. */
#include <stdio.h>
static int sum(const int *p, int n) { int s = 0; while (n--) s += *p++; return s; }
int main(void) {
  int a[10];
  for (int i = 0; i < 10; i++) a[i] = i * i;
  int *p = a, *q = &a[9];
  printf("%ld %d %d\n", (long)(q - p), *(p + 3), q[-1]);
  printf("%d\n", sum(a, 10));
  int *e = a + 10; int n = 0; for (int *r = a; r != e; ++r) n++;
  printf("%d %d\n", n, p < q);
  int **pp = &p; **pp = 42; printf("%d\n", a[0]);
  char s[] = "hello"; char *c = s; c[0] = 'j'; printf("%s %c\n", s, *(c + 4));
  int m[3][4]; for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) m[i][j] = i * 10 + j;
  int (*row)[4] = m + 1; printf("%d %d %zu\n", (*row)[2], m[2][3], sizeof m / sizeof m[0]);
  /* &m[0][0] would point into the row m[0] only (C11 6.5.6p8): flat[5]
     through it is undefined. A pointer converted from m is not limited. */
  int *flat = (int *)m; printf("%d\n", flat[5]);
  void *v = a; int *back = v; printf("%d\n", back[2]);
  printf("%d\n", p == a && (q - 9) == a);
  return 0;
}
