/* expect: unsupported.asm-matching */
struct T { long a, b, c; };
void f(struct T *p, long v) { __asm__("# %0 %1" : "=rm"(*p) : "0"(v)); }
