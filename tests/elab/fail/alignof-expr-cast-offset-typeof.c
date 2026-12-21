/* expect: unsupported.alignof-expr at 7:32 */
/* After a `typeof` of an expression, whose type drops the typedef name
   at the top that GCC keeps, the frontend cannot tell GCC 14's type
   identity: `*(char *)(__typeof__(p))((char *)p + 8)` is 8, and would be 1
   with `typedef long *LP; LP p` (#462). */
long *p;
unsigned long g(void) { return __alignof__(*(char *)(__typeof__(p))((char *)p + 8)); }
