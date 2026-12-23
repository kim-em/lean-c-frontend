/* expect: unsupported.alignof-expr at 10:32 */
/* A mask with 0 in an unsigned type as wide as a pointer, cast to the
   type it has: GCC 14 tells `size_t` from `unsigned long` there, which the
   frontend does not, and gives 1 for this and for `(unsigned long)((size_t){0}
   & 0)`, but 8 for `(unsigned long)((unsigned long){0} & 0)` and
   `(size_t)((unsigned long){0} & 0)`, where `p + ((size_t){0} & 0)` is 8
   (#555). */
typedef __SIZE_TYPE__ size_t;
extern long *p;
unsigned long f(void) { return __alignof__(*(char *)(p + (size_t)((size_t){0} & 0))); }
