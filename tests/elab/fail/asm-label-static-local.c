/* expect: unsupported.asm-label */
long f(void) { static long r __asm__("r10_symbol"); return r; }
