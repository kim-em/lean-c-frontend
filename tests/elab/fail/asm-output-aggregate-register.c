/* expect: unsupported.asm-operand */
struct P { int a, b; };
void f(struct P *p) { __asm__("# %0" : "=rm"(*p)); }
