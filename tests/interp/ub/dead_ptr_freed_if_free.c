/* expect-ub: use-after-free */
/* Testing a freed pointer is a use of it, even before freeing it again
   (that free alone would be double-free). */
#include <stdlib.h>
int main(void) { int *p = malloc(sizeof *p); free(p); if (p) free(p); return 0; }
