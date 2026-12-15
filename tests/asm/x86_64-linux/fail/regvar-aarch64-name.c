/* expect: asm.register-name */
long f(long x) { register long r __asm__("w0") = x; return r; }
