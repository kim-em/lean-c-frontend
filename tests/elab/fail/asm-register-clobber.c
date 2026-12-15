/* expect: asm.register-clobber gcc-c */
long f(long x) { register long r __asm__("rax") = x; long y; __asm__("" : "=r"(y) : "r"(r) : "eax"); return y; }
