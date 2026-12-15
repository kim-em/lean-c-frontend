/* expect: unsupported.asm-register */
long f(long x) { register long r __asm__("r10") __attribute__((aligned(16))) = x; return r; }
