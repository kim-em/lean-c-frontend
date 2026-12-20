/* expect: unsupported.attribute */
/* A malloc deallocator written as another expression than a function's
   name (GCC accepts this one; #379 review). */
void release(void *);
void *g(void) __attribute__((malloc(release + 0)));
