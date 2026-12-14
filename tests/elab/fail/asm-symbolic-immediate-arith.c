/* expect: unsupported.asm-immediate */
int g;
void f(void) { __asm__ volatile("# %c0" : : "i"((long)&g + 4)); }
