/* expect-ub: indeterminate-read */
/* The operand of sizeof of variable length array type is evaluated (C17
   6.5.3.4p2), the read of a named pointer included (decision 55, #219):
   `sizeof *p` reads `p`, which is uninitialised here. */
#include <stdlib.h>
int main(void) {
  int n = 4;
  int (*p)[n];
  p = malloc(sizeof *p);
  free(p);
  return 0;
}
