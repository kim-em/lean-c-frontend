/* expect: expr.register-address */
int f(void) { register int r = 0; return _Generic(0, int: r, default: &r); }
