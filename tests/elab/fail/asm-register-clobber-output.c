/* expect: asm.register-clobber gcc-c */
long f(void) { register long r __asm__("r10"); __asm__("mov $1, %0" : "=r"(r) : : "r10"); return r; }
