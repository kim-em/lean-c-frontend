/* expect: expr.read-only */
const int ca[4];
void f(void) { __asm__ volatile("" : "=m"(ca)); }
