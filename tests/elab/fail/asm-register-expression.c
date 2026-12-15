/* expect: unsupported.asm-register-operand */
/* GCC treats `r + 0` (and `!r`, `(int)r`, ...) as the variable, in r10. */
long f(long x) { register long r __asm__("r10") = x; long y; __asm__("mov %1, %0" : "=r"(y) : "r"(r + 0)); return y; }
