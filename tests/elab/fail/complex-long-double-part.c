/* expect: unsupported.long-double */
extern long double _Complex z;
double f(void) { return __imag__ z; }
