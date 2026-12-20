/* The items after the value of a statement expression (null statements,
   pragmas, static assertions: its value is the last other item, as in
   GCC 14, #392) are after the statements that compute it, with a
   variable length array in the body (the final void call, the store to
   the value temporary) and without; the output of --emit=c is a fixed
   point (Codex review of #392). */
#include <stdio.h>
static int calls;
static void g(int *a) { a[0] = 1; calls++; }
int f(int n) {
  int r = 0;
  ({ int a[n]; g(a); _Pragma("GCC diagnostic push") });
  int q = ({ int a[n]; a[0] = r + calls; a[0] + 1; _Pragma("GCC diagnostic pop") ; });
  int s = ({ r + 2; _Pragma("GCC diagnostic push") _Pragma("GCC diagnostic pop") });
  ({ (void)(r += q); _Static_assert(1, ""); ; });
  return q * 100 + s * 10 + r;
}
int main(void) { printf("%d\n", f(3)); return 0; }
