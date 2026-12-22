/* expect: unsupported.alignof-expr at 9:16 */
/* A call has the result type its function was declared with, aligned
   types included, which the function type does not keep; a function
   declared through a typedef name of function type (16 for f) is refused,
   as one of a compatible type may have been declared with it (#356;
   `L f(void);` gives 16, alignof_call_result_redecl.c, #548). */
typedef long L __attribute__((aligned(16))); typedef L F(void);
F f;
int x = sizeof(__alignof__(f()));
