/* expect: unsupported.alignof-expr at 6:31 */
/* A comma expression whose left operand is a statement expression with a
   declaration besides its value: GCC 14 takes `({ static int s; 0; })` as
   having side effects (1 here), but `({ _Static_assert(1, ""); 0; })` as
   not (8), which the frontend's tree does not tell apart (#447 review). */
long *p; int g(void) { return __alignof__(*(char *)(({ static int s; 0; }), p)); }
