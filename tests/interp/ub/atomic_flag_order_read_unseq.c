/* expect-ub: unsequenced */
/* The order of a flag operation that is not a constant is evaluated, a
   plain read included, unsequenced with the pointer (#152). */
#include <stdio.h>
unsigned char flags[4];
int main(void) {
  int i = 1;
  int r = __atomic_test_and_set(&flags[i++], i);
  printf("%d %d\n", r, i);
  return 0;
}
