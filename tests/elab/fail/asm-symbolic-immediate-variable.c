/* expect: asm.immediate */
void f(int *p) { __asm__ volatile("# %c0" : : "i"(p)); }
