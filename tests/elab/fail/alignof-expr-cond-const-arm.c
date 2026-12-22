/* expect: unsupported.alignof-expr at 6:69 count 1 */
/* The address of a subscript of a conditional with a constant condition
   is that of its arm (0 ? (i++, p) : q is q, 8 in GCC 14); a live arm
   that GCC makes a comma expression is refused (1 in GCC 14). */
long *p, *q; int i;
int f(void) { return __alignof__(*(char *)&(0 ? (i++, p) : q)[0]) + __alignof__(*(char *)&(1 ? (i++, p) : q)[0]); }
