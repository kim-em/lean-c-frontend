/* expect-unsupported: asm */
/* An asm statement that is executed: the interpreter cannot run assembly
   (PLAN.md, Statements). One that is never reached is no obstacle. */
#include <stdio.h>
static int twice(int x) {
  if (x < 0) __asm__ volatile("ud2");
  int y;
  __asm__("leal (%1,%1), %0" : "=r"(y) : "r"(x));
  return y;
}
int main(void) {
  printf("start\n");
  return twice(21) != 42;
}
