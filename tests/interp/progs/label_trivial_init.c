/* GNU labels as values: label addresses are side-effect free operands of
   an initialiser, so its one call is the only unsequenced effect and the
   exploration has a single schedule. */
#include <stdio.h>

static int n;
static void *count(void) { n++; return 0; }

int main(void) {
  void *a[6] = { &&L, &&L, &&L, &&L, &&L, count() };
  goto *a[0];
L:
  printf("%d %d\n", n, a[5] == 0);
  return 0;
}
