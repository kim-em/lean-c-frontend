/* `r += step(&r)` on a pointer to a variable length array is one
   evaluation (C17 6.5.16.2p3, #142): the call, whose value the store needs,
   comes before the read of r as well, so r ends at a + 3. */
#include <stdio.h>
static int a[6][3];
static int step(int (**q)[3]) { *q = a + 2; return 1; }
int main(void) {
  int n = 3;
  int (*r)[n] = a;
  r += step((int (**)[3])&r);
  printf("%d\n", (int)(r - a));
  return 0;
}
