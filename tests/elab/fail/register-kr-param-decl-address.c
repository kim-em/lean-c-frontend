/* expect: expr.register-address */
int f(n, p) register int n; char (*p)[sizeof &n]; { return n + (int)sizeof *p; }
