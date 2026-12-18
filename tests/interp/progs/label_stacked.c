/* GNU labels as values: two labels on the same statement have the same
   address, as GCC gives them. */
#include <stdio.h>

static void *volatile pa, *volatile pb, *volatile pc;

int main(void) {
  pa = &&A; pb = &&B; pc = &&C;
  printf("%d %d\n", pa == pb, pa == pc);
  goto *pb;
A: B:
  pa = 0;
C:
  return pa != 0;
}
