/* expect: unsupported.asm-operand */
long double f(long double x) { __asm__("" : "+r"(x)); return x; }
