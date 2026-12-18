/* expect-ub: double-free */
/* free of a copy of a freed pointer, converted to void *: reported by free. */
#include <stdlib.h>
int main(void) { int *p = malloc(sizeof *p); int *q = p; free(p); free((void *)q); return 0; }
