/* expect: unsupported.alignof-expr at 7:16 */
/* A call has the result type its function was declared with, aligned
   types included (16 for f), which the function type does not keep; a
   function of a compatible type may have been declared with it (#356). */
typedef long L __attribute__((aligned(16)));
L f(void);
int x = sizeof(__alignof__(f()));
