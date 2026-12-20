/* expect: expr.undeclared -std=c17 at 5:29 */
/* Other than as the callee of a call, the name is undeclared (#398). */
void a(void) { extern int (*fp)(int); }
int k(void) { return fp(1); }
int m(void) { return sizeof fp; }
