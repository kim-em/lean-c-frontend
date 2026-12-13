/* expect-ub: use-after-free */
#include <stdio.h>
#include <stdlib.h>
struct s { unsigned a : 3, b : 5; };
int main(void) { struct s *p = calloc(1, sizeof *p); p->b = 3; free(p); printf("%u\n", p->b); return 0; }
