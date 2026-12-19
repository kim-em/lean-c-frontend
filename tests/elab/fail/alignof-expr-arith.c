/* expect: unsupported.alignof-expr at 7:16 */
/* GCC gives t + u the aligned type of t (16) when it finds the operands'
   types the same type node, which depends on the typedef names they were
   written with (t + 1 is 16, t + 1L is 8 for L t), and the AST does not
   record them all (#356). */
typedef long L __attribute__((aligned(16))); L t;
int x = sizeof(__alignof__(t + 1));
