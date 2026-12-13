/* expect: expr.register-address */
void f(register int x) { __asm__ volatile("" : "+m"(x)); }
