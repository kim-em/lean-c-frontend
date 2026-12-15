/* expect: unsupported.asm-register-operand */
/* The matching input y must be in rax, as its output is, where the register variable z is. */
long f(long y, long x) { register long z __asm__("rax") = x; long o; __asm__("" : "=a"(o) : "0"(y), "r"(z)); return o; }
