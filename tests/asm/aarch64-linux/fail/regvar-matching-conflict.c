/* expect: asm.register-conflict */
long f(long x) { register long a __asm__("x0") = x; register long b __asm__("x1"); __asm__("" : "=r"(b) : "0"(a)); return b; }
