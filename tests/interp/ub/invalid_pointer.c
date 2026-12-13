/* expect-ub: invalid-pointer */
#include <stdio.h>
#include <stdint.h>
int main(void) {
  int *p = (int *)(uintptr_t)0x1234;
  printf("%d\n", *p);
  return 0;
}
