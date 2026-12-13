/* The call may come between the two reads of i inside the runtime-scaled
   pointer arithmetic and subtraction (C11 6.5.2.2p10). */
#include <stdio.h>
static int i;
static int f(void) { i = 1; return 0; }
int main(void) {
  int n = 3;
  int a[2][n];
  int r = 5 + (int)((a + i) - (a + i)) + f();
  printf("%d\n", r);
  return 0;
}
