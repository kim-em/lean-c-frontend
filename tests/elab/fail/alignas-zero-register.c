/* expect: decl.alignas-register */
int f(void) { register _Alignas(0) int r = 0; return r; }
