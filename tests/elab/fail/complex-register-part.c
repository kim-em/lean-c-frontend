/* expect: expr.register-address */
double *f(void) { register double _Complex z = 0; return &__imag__ z; }
