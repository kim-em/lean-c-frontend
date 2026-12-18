/* expect-ub: use-after-free */
/* A freed pointer's value is indeterminate: testing it is undefined. */
#include <stdlib.h>
int main(void) { int *p = malloc(sizeof *p); free(p); if (p) return 1; return 0; }
