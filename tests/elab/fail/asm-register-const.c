/* expect: unsupported.asm-register */
/* GCC may use the constant, not r10, for an asm operand. */
long f(void) { register const long r __asm__("r10") = 5; long y; __asm__("mov %%r10, %0" : "=r"(y) : "r"(r)); return y; }
