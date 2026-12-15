/* expect: unsupported.asm-register */
long f(long x) { register volatile long r __asm__("r10") = x; return r; }
