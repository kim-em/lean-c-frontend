/* expect: expr.cond -std=c17 */
int f(int c) { return 0; }
void g(int c) { c ? f(1) : (void)0; }
