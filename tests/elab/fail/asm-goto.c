/* expect: unsupported.asm-goto */
void f(int x) { __asm__ goto("jmp %l0" : : : : out); out: (void)x; }
