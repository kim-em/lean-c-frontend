/* expect: asm.register-conflict gcc-c */
long f(long x) { register long a __asm__("rdi") = x; register long b __asm__("rsi"); __asm__("" : "=r"(b) : "0"(a)); return b; }
