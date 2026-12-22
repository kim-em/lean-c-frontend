/* expect: expr.register-address */
int f(void) { register char c = 0; (void) sizeof (__extension__ ({ __asm__ ("" : "+m" (c)); 0; })); return c; }
