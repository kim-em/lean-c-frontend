/* expect: asm.clobber */
void f(void) { __asm__("" : : : "x0"); }
