/* expect: unsupported.alignof-expr at 8:32 */
/* An assignment of a constant that GCC 14 keeps in place in `p + (ul =
   0)` and `p + (ul = 0) + 0` (8), with an addition of 0 between it and
   another addition, which GCC drops before merging the others (`p + (ul =
   0) + 0 + 1` is 1; #555, Codex review). */
extern long *p;
extern unsigned long ul;
unsigned long f(void) { return __alignof__(*(char *)(p + (ul = 0) + 0 + 1)); }
