/* expect: asm.register-conflict gcc-c */
long f(void) { register long a __asm__("r10"); register long b __asm__("r10"); __asm__("" : "=r"(a), "=r"(b)); return a + b; }
