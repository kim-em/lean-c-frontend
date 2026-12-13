/* expect: unsupported.complex-constant */
static double _Complex z = (__builtin_inf() + __extension__ 1.0i) * (__extension__ 1.0 + __extension__ 1.0i);
