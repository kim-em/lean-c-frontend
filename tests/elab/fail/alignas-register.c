/* expect: decl.alignas-register */
int f(void) { register _Alignas(8) int r = 0; return r; }
