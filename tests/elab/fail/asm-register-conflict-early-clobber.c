/* expect: asm.register-conflict gcc-c */
long f(long x) { register long a __asm__("r10") = x; register long b __asm__("r10"); __asm__("" : "=&r"(b) : "r"(a)); return b; }
