/* expect-ub: use-after-free */
/* Subtracting two pointers into a freed array. */
#include <stdlib.h>
int main(void) {
  int *p = malloc(4 * sizeof *p);
  int *q = p + 3;
  free(p);
  return (int)(q - p);
}
