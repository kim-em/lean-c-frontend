/* expect: expr.type count 1 */
/* GCC 14: "void value not ignored as it ought to be" (#520). */
void v(void);
int f(int x) { __attribute__((assume(v()))); return x; }
