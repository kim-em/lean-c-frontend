/* expect-ub: dead-object */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) {
  int n = 4;
  int *p;
  { int a[n]; a[0] = 1; p = a; }
  printf("%d\n", *p);
  return 0;
}
