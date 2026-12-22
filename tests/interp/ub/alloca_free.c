/* expect-ub: invalid-free */
/* Storage of __builtin_alloca is not freed by free (#365). */
#include <stdlib.h>
int main(void) { char *p = __builtin_alloca(4); free(p); return 0; }
