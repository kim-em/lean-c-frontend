/* expect: expr.register-address */
int f(register int n, char (*p)[sizeof &n]) { return n + (int)sizeof *p; }
