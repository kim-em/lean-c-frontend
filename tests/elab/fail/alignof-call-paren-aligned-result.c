/* expect: unsupported.alignof-expr at 7:43 count 1 */
/* aligned before a function declarator in parentheses applies to its
   result type, as a typedef's would (#543): a call of `f` is 32 in GCC 14
   (alignof_call_result_redecl.c, #548), but one through a pointer of a
   compatible type is refused, as it is for an aligned typedef result. */
int (__attribute__((aligned(32))) f(void));
int (*fp)(void) = f; int g(void) { return __alignof__(fp()); }
