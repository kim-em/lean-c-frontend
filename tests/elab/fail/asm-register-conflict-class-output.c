/* expect: asm.register-conflict gcc-c */
long f(void) { register long a __asm__("rax"); long y; __asm__("" : "=a"(y), "=r"(a)); return y + a; }
