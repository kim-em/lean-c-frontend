/* expect: unsupported.asm-register-operand */
long f(long x) { register long a __asm__("rdi") = x; register long b __asm__("rdi"); long c; __asm__("" : "=r"(c), "=r"(b) : "0"(a)); return b + c; }
