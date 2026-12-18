/* expect-ub: use-after-free */
/* A freed pointer passed to a function other than free is a use of it. */
#include <stdlib.h>
static void *id(void *p) { return p; }
int main(void) { char *p = malloc(4); free(p); free(id(p)); return 0; }
