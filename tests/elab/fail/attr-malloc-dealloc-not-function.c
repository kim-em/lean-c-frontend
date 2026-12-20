/* expect: attr.bad-argument */
/* A malloc deallocator must be a function (#379 review). */
int x;
void *g(void) __attribute__((malloc(x)));
