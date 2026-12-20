/* expect: init.not-constant */
/* A GNU range initialiser of a block-scope static object with a call that
   is evaluated: not a constant (#439). */
int f(void);
void g(void) { __extension__ static int a[3] = { [0 ... 2] = f() }; (void)a; }
