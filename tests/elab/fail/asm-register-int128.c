/* expect: unsupported.asm-register */
long f(void) { register __int128 r __asm__("rax") = 0; return (long)r; }
