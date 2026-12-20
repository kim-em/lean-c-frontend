/* expect: init.not-constant */
/* A GNU range initialiser of a block-scope static object that reads an
   object: not a constant (#439). */
int x = 5;
void g(void) { __extension__ static int a[3] = { [0 ... 2] = x }; (void)a; }
