/* expect: unsupported.asm-register-operand */
long f(long x) { register long r __asm__("r10") = x; long y; __asm__("" : "=r"(y) : "a"(r)); return y; }
