/* expect: unsupported.asm-register-operand */
long f(long x) { register long a __asm__("r10") = x; register long b __asm__("r10") = x + 1; long y; __asm__("" : "=r"(y) : "r"(a), "r"(b)); return y; }
