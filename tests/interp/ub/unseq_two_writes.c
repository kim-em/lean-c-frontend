/* expect-ub: unsequenced */
#include <stdio.h>
int main(void) {
  int i = 0, j = 0;
  int r = (i++, j) + (j, i++);
  printf("%d %d\n", r, i);
  return 0;
}
