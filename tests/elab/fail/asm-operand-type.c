/* expect: unsupported.asm-operand */
struct P { int a, b; };
struct P f(struct P p) { __asm__("" : "+r"(p)); return p; }
