/* expect-ub: indeterminate-read */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  unsigned char *p = malloc(4);
  unsigned char c = p[1];   /* copying an indeterminate byte is allowed */
  printf("%d\n", c + 1);    /* computing with it is not (docs/INTERP.md) */
  free(p);
  return 0;
}
