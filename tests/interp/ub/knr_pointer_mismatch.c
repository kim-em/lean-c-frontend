/* expect-ub: incompatible-call */
/* A call without a prototype: the argument is an int *, the parameter a
   long * (C11 6.5.2.2p6). */
#include <stdio.h>
long get(p) long *p; { return *p; }
int main(void) {
  int x = 3;
  printf("%ld\n", get(&x));
  return 0;
}
