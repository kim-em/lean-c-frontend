/* expect: expr.register-address */
struct s { int a; };
void f(void) { register struct s x = { 1 }; __asm__ volatile("" : : "m"(x.a)); }
