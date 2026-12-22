/* expect: unsupported.alignof-expr at 6:22 count 1 */
/* aligned before a function declarator in parentheses applies to its
   result type, as a typedef's would (#543); __alignof__ of a call of it
   (32 in GCC 14) is refused, as it is for an aligned typedef result. */
int (__attribute__((aligned(32))) f(void));
int g(void) { return __alignof__(f()); }
