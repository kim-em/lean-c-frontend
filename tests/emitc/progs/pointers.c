/* Pointer arithmetic, pointer difference, comparisons. */
#include <stdio.h>
int main(void) {
  int a[10];
  for (int i = 0; i < 10; i++) a[i] = i * i;
  int *p = a, *q = &a[7];
  printf("%ld %d %d\n", q - p, *(p + 3), q[-2]);
  p += 2; p++; ++p; p -= 1; p--;
  printf("%d %d\n", *p, p < q);
  char *c = (char *)q;
  printf("%ld\n", c - (char *)a);
  int **pp = &p;
  **pp = 100;
  printf("%d %d\n", a[2], 3[a]);
  const int *cp = a;
  printf("%d %d\n", cp == a, cp != 0);
  void *v = a;
  v = (char *)v + 4;
  printf("%d\n", *(int *)v);
  int *null = 0;
  printf("%d\n", null == 0 ? 1 : 2);
  return (int)(q - a);
}
