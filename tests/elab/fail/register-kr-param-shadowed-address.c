/* expect: expr.register-address */
int f(x, y) register int x; int y[sizeof ({ int x; 0; }) + sizeof &x]; { return x; }
