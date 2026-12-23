/* expect: unsupported.alignof-expr at 10:32 */
/* Arithmetic on a mask with 0 in a type as wide as a pointer: GCC 14
   moves the compound literal out of `p + ((long){0} & 0) * 2` (1), as
   the conversion to an unsigned type reaches the mask through the
   product, but not out of `p + ((unsigned long){0} & 0) * 2` (8), nor
   out of `p + ((int){0} & 0) * 2` (8), whose conversion widens; the
   frontend follows `|`, `~` and `&&` over such an offset (8) and other
   operators in a type narrower than a pointer only (#555). */
extern long *p;
unsigned long f(void) { return __alignof__(*(char *)(p + ((long){0} & 0) * 2)); }
