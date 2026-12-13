/* expect: expr.register-address */
void f(x) register int x; { (void)&x; }
