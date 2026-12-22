/* The value of a GNU statement expression is that of its last item other
   than a null statement, a pragma or a static assertion, as in GCC 14
   (#392): `({ f();; })` is `f()`'s `int`. A `void` one followed by such
   items (as `--emit=c` writes a statement expression with no value) is
   `void` either way. */
#include <stdio.h>
static int f(void) { return 7; }
static void g(int *p) { *p += 1; }
int main(void) {
  int k = 0;
  int y = ({ f();; });
  ({ g(&k);; });
  int z = ({ k; _Static_assert(1, ""); ; });
  int w = ({ int t = k + 1; t * 2;; });
  printf("%d %d %d %d\n", y, k, z, w);
  return 0;
}
