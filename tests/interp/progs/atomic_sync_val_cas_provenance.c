/* #163: __sync_val_compare_and_swap returns the object's old value, also
   when the exchange happens, not the expected operand: here m[0] + 1 and
   &m[1][0] have the same address and compare equal, but only the second
   may be dereferenced (C11 6.5.6p8), and it is the one returned. */
#include <stdio.h>
int m[2][1] = {{1}, {2}};
int *p;
long l = 5;
int main(void) {
  p = &m[1][0];
  int *r = __sync_val_compare_and_swap(&p, m[0] + 1, &m[1][0]);
  long a = __sync_val_compare_and_swap(&l, 5, 6);
  long b = __sync_val_compare_and_swap(&l, 5, 7);
  printf("%d %d %ld %ld %ld\n", *r, p == &m[1][0], a, b, l);
  return 0;
}
