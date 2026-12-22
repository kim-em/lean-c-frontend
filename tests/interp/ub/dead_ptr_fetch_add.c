/* expect-ub: use-after-free */
/* __atomic_fetch_add on a pointer object, its operand freeing what it
   points to: the operation uses the pointer after its operands. */
#include <stdlib.h>
static char *p;
static int release(void) { free(p); return 1; }
int main(void) { p = malloc(4); __atomic_fetch_add(&p, release(), __ATOMIC_SEQ_CST); return 0; }
