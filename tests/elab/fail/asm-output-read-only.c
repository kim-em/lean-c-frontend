/* expect: expr.read-only */
const int c = 1;
void f(void) { __asm__("" : "=r"(c)); }
