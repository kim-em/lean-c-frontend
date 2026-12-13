/* A call is indeterminately sequenced with each evaluation of a sibling
   operand, so it may come between the two reads of i (C11 6.5.2.2p10). */
#include <stdio.h>
static int i;
static int f(void) { i = 1; return 0; }
int main(void) {
  int r = (i * 10 + i) + f();
  printf("%d\n", r);
  return 0;
}
