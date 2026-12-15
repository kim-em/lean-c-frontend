/* expect: asm.register-name */
long f(long x) { register long r __asm__("rax") = x; return r; }
