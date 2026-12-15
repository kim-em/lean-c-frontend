/* expect: expr.register-address */
long f(long x) { register long r __asm__("r10") = x; long *p = &r; return *p; }
