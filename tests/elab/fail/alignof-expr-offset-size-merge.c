/* expect: unsupported.alignof-expr at 9:32 */
/* An assignment of a constant in an unsigned type as wide as a pointer,
   which GCC 14 keeps in place in `p + (ul = 0)` (8), as the offset is not
   converted, but moves out when it merges the addition with another one
   (`p + (ul = 0) + 1`, `p + i + (ul = 0)` and `&(p + 1)[ul = 0]` are 1),
   though not always (`p + (ul = 0) - 1` is 8): refused (#555). */
extern long *p;
extern unsigned long ul;
unsigned long f(void) { return __alignof__(*(char *)(p + (ul = 0) + 1)); }
