/* expect: unsupported.asm-register-operand */
/* GCC treats the cast as the variable, in r10, which the asm clobbers. */
long f(long x) { register long r __asm__("r10") = x; long y; __asm__("mov %1, %0" : "=r"(y) : "r"((long)r) : "r10"); return y; }
