/* expect-ub: use-after-free */
/* Comparing a freed pointer, here a copy made before the free. */
#include <stdlib.h>
static int *keep(int *p) { return p; }
int main(void) {
  int *p = malloc(sizeof *p);
  int *q = p;
  free(keep(p));
  return q == 0;
}
