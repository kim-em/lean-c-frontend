/* expect: unsupported.asm-register */
long f(long x) { register long r __asm__("xmm1") = x; return r; }
