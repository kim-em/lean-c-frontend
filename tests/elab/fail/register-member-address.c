/* expect: expr.register-address */
struct s { int a; };
int *f(void) { register struct s v = { 0 }; return &v.a; }
