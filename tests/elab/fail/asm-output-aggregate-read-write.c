/* expect: unsupported.asm-operand */
struct S { long a, b, c; };
void f(struct S *p) { __asm__("# %0" : "+rm"(*p)); }
