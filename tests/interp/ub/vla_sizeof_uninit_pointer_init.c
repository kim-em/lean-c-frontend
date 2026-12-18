/* expect-ub: indeterminate-read */
/* The same in the pointer's own initialiser, `int (*p)[n] =
   malloc(sizeof *p);` (decision 55, #219): `p` is not yet initialised
   when its initialiser reads it. */
#include <stdlib.h>
int main(void) {
  int n = 4;
  int (*p)[n] = malloc(sizeof *p);
  free(p);
  return 0;
}
