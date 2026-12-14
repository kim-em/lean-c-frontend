/* expect: unsupported.asm-clobber-conflict */
int g;
void f(void) { __asm__("# %0" : "=am"(g) : : "eax"); }
