/* lean-cfront: -std=c17 */
/* GNU extensions inside __extension__ in a strict dialect: statement
   expressions, case ranges in them, zero-length member and local arrays.
   The output must elaborate again in the same dialect. */
#include <stdio.h>
__extension__ struct Z { int n; int tail[0]; };
static int f(int k) {
  int r = __extension__ ({ int x = 2; x + k; });
  r += __extension__ ({ int s = 0; switch (k) { case 1 ... 3: s = 1; break; default: s = 2; } s; });
  __extension__ int z[0];
  __extension__ ({ (void)z; });
  return r + (int)sizeof(struct Z);
}
int main(void) {
  printf("%d %d\n", f(2), f(7));
  return 0;
}
