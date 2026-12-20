/* expect: attr.bad-argument */
/* Without a position, a malloc deallocator must take a pointer first
   (#379 review). */
void release(int);
void *g(void) __attribute__((malloc(release)));
