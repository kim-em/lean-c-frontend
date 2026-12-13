/* expect: asm.template */
void f(int a) { __asm__ volatile("# %[a" : : [a] "r"(a)); }
