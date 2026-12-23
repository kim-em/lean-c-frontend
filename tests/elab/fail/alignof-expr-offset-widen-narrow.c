/* expect: unsupported.alignof-expr at 8:32 */
/* A product by 0 in `int`, widened and then narrowed: GCC 14 moves the
   compound literal out of `p + (int)(long)((int){0} * 0)` (1), but not out
   of `p + (int)(long)((unsigned){0} * 0)` (8), nor out of `p +
   (long)((int){0} * 0)` (8); a narrowing conversion of the product alone
   moves it out (`p + (char)((int){0} * 0)` is 1; #555). */
extern long *p;
unsigned long f(void) { return __alignof__(*(char *)(p + (int)(long)((int){0} * 0))); }
