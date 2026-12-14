/* expect: unsupported.asm-register */
long f(void) { register long r __asm__("x29"); long y; __asm__("mov %0, %1" : "=r"(y) : "r"(r)); return y; }
