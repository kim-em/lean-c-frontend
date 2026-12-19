/* The member p is initialised, its value checked and stored, before
   release() frees what it points to: each initialiser value is evaluated
   at its own step, in step order (C11 6.7.9p23 allows it; decision 56),
   and p is never read again, so the program is defined. */
#include <stdlib.h>
static int *g;
static int release(void) { free(g); return 0; }
struct S { int *p; int r; };
int main(void) { g = malloc(sizeof *g); int *p = g; struct S s = { p, release() }; return s.r; }
