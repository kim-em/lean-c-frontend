/* expect: unsupported.asm-register */
double f(double d) { register double r __asm__("v20") = d; double y; __asm__("fmov %d0, %d1" : "=w"(y) : "w"(r)); return y; }
