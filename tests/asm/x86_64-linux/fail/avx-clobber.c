/* expect: unsupported.asm-clobber */
void f(void) { __asm__("" : : : "ymm0"); }
