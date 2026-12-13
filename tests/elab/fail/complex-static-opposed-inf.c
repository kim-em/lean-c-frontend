/* expect: unsupported.complex-constant */
/* A static product whose imaginary part adds infinities of opposite signs
   (-inf * 1 + 3 * inf) while its real part is not a NaN: GCC's folding of
   this is not established (docs/AST.md). */
static double _Complex z = __builtin_complex(-__builtin_inf(), 3.0) * __builtin_complex(__builtin_inf(), 1.0);
