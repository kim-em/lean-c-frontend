/* expect: unsupported.asm-register */
double f(double d) { register double r __asm__("rax") = d; return r; }
