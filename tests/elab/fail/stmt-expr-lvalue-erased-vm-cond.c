/* expect: unsupported.stmt-expr-lvalue-erased-vm at 5:34 */
/* The same, through a conditional expression whose condition is the
   marked `sizeof` (an integer constant expression), compound-assigned
   (#447). */
int f(int a, int b) { int n = 0; ({ sizeof(int (*)[++n]) ? a : b; }) += 100; return a + n; }
