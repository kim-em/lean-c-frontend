/* expect: stmt.return-value -std=c17 at 5:16 */
/* 'return' with a void expression in a void function is a GNU extension (#231):
   in an ISO dialect it is the constraint violation of C11 6.8.6.4p1. */
void g(void);
void f(void) { return g(); }
