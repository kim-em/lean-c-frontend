/* expect: unsupported.asm-register */
long f(long x) { register long r __asm__("mm0") = x; return r; }
