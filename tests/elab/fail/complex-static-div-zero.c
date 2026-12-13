/* expect: unsupported.complex-constant */
static double _Complex z = (1.0 + __extension__ 1.0i) / (0.0 + __extension__ 0.0i);
