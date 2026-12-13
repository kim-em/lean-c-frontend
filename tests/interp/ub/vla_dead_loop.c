/* expect-ub: dead-object */
/* lean-cfront: --no-check (until the checker covers VLAs) */
#include <stdio.h>
int main(void) {
  int *p = 0;
  for (int k = 1; k < 3; k++) {
    int a[k];
    a[0] = k;
    if (p) printf("%d\n", *p);
    p = a;
  }
  return 0;
}
