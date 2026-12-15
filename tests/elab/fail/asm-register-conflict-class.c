/* expect: asm.register-conflict gcc-c */
long f(long x) { register long a __asm__("rax") = x; long y; __asm__("" : "=r"(y) : "a"(x + 1), "r"(a)); return y; }
