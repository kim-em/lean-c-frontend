/* expect-ub: use-after-free */
/* also-exit: 1 */
/* As dead_ptr_order_cmp.c, with the pointer in an automatic object whose
   address is never taken, read after the call in the operand order. */
#include <stdlib.h>
static void *g;
static int release(void) { free(g); return 0; }
int main(void) { int *p = malloc(sizeof *p); g = p; return release() + (p != 0); }
