/* expect: unsupported.asm-template */
void f(int a) { __asm__ volatile("# %; %0" : : "r"(a)); }
