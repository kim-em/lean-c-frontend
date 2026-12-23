/* expect: unsupported.alignof-expr at 8:32 */
/* A comparison masked with 0 in `unsigned long`: GCC 14 keeps the side
   effect in place (`p + ((i++ == 1) & 0UL)` is 8), where it moves out that
   of `p + ((i++ == 1) & 0)` and `p + ((int){0} & 0UL)` (1); refused (#555,
   Codex review). */
extern long *p;
extern int i;
unsigned long f(void) { return __alignof__(*(char *)(p + ((i++ == 1) & 0UL))); }
