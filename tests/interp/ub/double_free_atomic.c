/* expect-ub: double-free */
/* free of an atomic pointer object holding a freed pointer: free reports it. */
#include <stdlib.h>
int main(void) { _Atomic(void *) p = malloc(4); free(p); free(p); return 0; }
