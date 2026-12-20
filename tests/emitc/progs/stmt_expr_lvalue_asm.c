/* emitc-target: x86_64-linux */
/* asm operands that are statement expressions of qualified objects are the
   objects, as in GCC 14 (#392): an output writes `x`, a memory input reads
   it. */
#include <stdio.h>
int main(void) {
  volatile int x = 1;
  const int c = 4;
  int y;
  __asm__("movl $5, %0" : "+m"(({ x; })));
  __asm__("movl %1, %0" : "=r"(y) : "m"(({ c; })));
  printf("%d %d\n", x, y);
  return 0;
}
