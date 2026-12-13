/* expect: expr.compound-literal-vla */
int f(int n) { return (int[n]){1}[0]; }
