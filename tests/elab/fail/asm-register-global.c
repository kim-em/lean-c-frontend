/* expect: unsupported.global-register */
register long g __asm__("r12");
long f(void) { return g; }
