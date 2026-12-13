/* expect: expr.register-address */
void f(void) { register int x = 1; __asm__ volatile("" : : "m"(x)); }
