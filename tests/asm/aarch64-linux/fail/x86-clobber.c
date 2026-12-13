/* expect: asm.clobber */
void f(void) { __asm__("" : : : "rax"); }
