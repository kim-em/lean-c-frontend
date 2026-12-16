/* expect-ub: unsequenced */
/* A `weak` argument that is not a constant is taken as strong but still
   evaluated, a plain read included (#158): `w++` and the read of `w` are
   unsequenced arguments (C11 6.5p2, 6.5.2.2p10). */
#include <stdio.h>
int x, w;
int main(void) {
  int e = 0;
  int r = __atomic_compare_exchange_n(&x, &e, w++, w, 5, 5);
  printf("%d %d %d\n", r, x, w);
  return 0;
}
