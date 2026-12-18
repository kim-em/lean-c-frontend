/* expect-ub: use-after-free */
/* also-exit: 0 */
/* The member p may be initialised before release() frees what it points
   to (6.7.9p23), and is never read again: that order is defined. */
#include <stdlib.h>
static int *g;
static int release(void) { free(g); return 0; }
struct S { int *p; int r; };
int main(void) { g = malloc(sizeof *g); int *p = g; struct S s = { p, release() }; return s.r; }
