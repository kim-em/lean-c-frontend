/* expect: unsupported.asm-register-operand */
/* x + 1 is not a constant, so it must be in rax, where the register variable z is. */
long f(long x) { register long z __asm__("rax") = x; long o; __asm__("" : "=r"(o) : "ai"(x + 1), "r"(z)); return o; }
