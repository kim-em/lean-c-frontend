/* expect: asm.register-clobber */
long f(long x) { register long r __asm__("x0") = x; long y; __asm__("mov %0, %1" : "=r"(y) : "r"(r) : "w0"); return y; }
