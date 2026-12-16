/* expect-ub: unsequenced */
/* A memory order that is not a constant is evaluated, a plain read
   included, unsequenced with the other operands (#152): `++p` and the read
   of `p` for the order conflict (C11 6.5p2), although the fetch takes the
   order as seq_cst. */
#include <stdio.h>
int x;
int main(void) {
  int p = 4;
  int r = __atomic_fetch_add(&x, ++p, p);
  printf("%d %d %d\n", r, x, p);
  return 0;
}
