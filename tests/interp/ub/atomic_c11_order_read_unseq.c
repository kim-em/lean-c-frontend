/* expect-ub: unsequenced */
/* As atomic_order_read_unseq.c, for Clang's `__c11_atomic_fetch_add`, which
   `atomic_fetch_add_explicit` is in Clang's <stdatomic.h> (#152). */
#include <stdio.h>
_Atomic int y;
int main(void) {
  int p = 4;
  int r = __c11_atomic_fetch_add(&y, ++p, p);
  printf("%d %d\n", r, p);
  return 0;
}
