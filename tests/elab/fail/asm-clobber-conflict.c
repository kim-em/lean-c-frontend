/* expect: asm.clobber-conflict */
void f(int x) { __asm__("" : : "a"(x) : "eax"); }
