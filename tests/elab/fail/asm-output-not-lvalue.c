/* expect: expr.not-lvalue */
void f(int x) { __asm__("" : "=r"(x + 1)); }
