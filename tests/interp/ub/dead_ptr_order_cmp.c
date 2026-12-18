/* expect-ub: use-after-free */
/* also-exit: 1 */
/* The comparison may be evaluated before the call that frees what p points
   to (C11 6.5.2.2p10): one order is defined, the other undefined. */
#include <stdlib.h>
static int *p;
static int release(void) { free(p); return 0; }
int main(void) { p = malloc(sizeof *p); return (p != 0) + release(); }
