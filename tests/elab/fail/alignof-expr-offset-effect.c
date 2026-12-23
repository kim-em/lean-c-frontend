/* expect: unsupported.alignof-expr at 8:32 */
/* An offset with side effects under arithmetic: GCC 14 moves the side
   effect out of the addition, which makes the alignment 1, for `(i++, 0)
   + 1`, and does not for `1 + (i++, 0)` and `i++ & 1` (8), which the
   frontend does not follow (#458; it follows `i++ & 0`, 1, since #555). */
extern long *p;
extern int i;
unsigned long f(void) { return __alignof__(*(char *)(p + ((i++, 0) + 1))); }
