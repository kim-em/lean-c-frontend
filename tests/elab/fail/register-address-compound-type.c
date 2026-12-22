/* expect: expr.register-address */
struct S { int m; };
int f(void) { register struct S s; int a = (typeof(({ (void)&s.m; 0; }))){0}; return a; }
