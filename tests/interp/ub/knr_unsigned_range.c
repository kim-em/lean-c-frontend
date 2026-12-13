/* expect-ub: incompatible-call */
/* A call without a prototype: the int argument -1 is not representable
   in the unsigned parameter (C11 6.5.2.2p6). */
#include <stdio.h>
unsigned twice(u) unsigned u; { return 2 * u; }
int main(void) {
  printf("%u\n", twice(-1));
  return 0;
}
