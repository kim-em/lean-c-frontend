/* expect-ub: dead-object */
#include <stdio.h>
int main(void) {
  int n = 4;
  int *p;
  { int a[n]; a[0] = 1; p = a; }
  printf("%d\n", *p);
  return 0;
}
