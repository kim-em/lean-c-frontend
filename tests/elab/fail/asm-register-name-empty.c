/* expect: asm.register-name gcc-c */
long f(long x) { register long r __asm__("") = x; return r; }
