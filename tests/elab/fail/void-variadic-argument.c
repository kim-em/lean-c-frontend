/* expect: expr.void-argument */
/* A variadic argument passes a value (C11 6.5.2.2p4), so it is not void. */
void f(int, ...);
void g(void) { f(1, (void)0); }
