/* expect: attr.bad-argument -std=gnu17 */
/* Without a position, a malloc deallocator without a prototype takes no
   pointer first (#379 review). */
void dd();
void *g(void) __attribute__((malloc(dd)));
