/* expect: unsupported.asm-immediate */
int g;
void f(void) { __asm__ volatile("# %0" : : "i"(&g)); }
