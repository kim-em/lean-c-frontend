/* expect: decl.alignas-register */
int f(void) { int a = (typeof(({ register _Alignas(0) int r = 0; r; }))){0}; return a; }
