/* expect-ub: use-after-free */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  int *p = malloc(4 * sizeof *p);
  p[0] = 1;
  free(p);
  int *q = p + 1;
  printf("%d\n", q != 0);
  return 0;
}
