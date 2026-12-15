/* expect: asm.string */
long f(long x) { register long r __asm__(L"r10") = x; long y; __asm__("" : "=r"(y) : "r"(r)); return y; }
