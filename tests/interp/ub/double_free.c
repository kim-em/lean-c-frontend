/* expect-ub: use-after-free */
/* The second free reads p, which holds a pointer to freed memory: that
   read is already undefined (docs/INTERP.md, Pointers to dead objects). */
#include <stdlib.h>
int main(void) { char *p = malloc(10); free(p); free(p); return 0; }
