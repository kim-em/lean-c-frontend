/* expect: unsupported.asm-register */
long f(void) { register long r __asm__("rsp"); long y; __asm__("mov %1, %0" : "=r"(y) : "r"(r)); return y; }
