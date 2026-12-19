/* expect: expr.register-address */
void f(void) { register _Complex double z = 0; __asm__ volatile("" : "=m"(__real__ z)); }
