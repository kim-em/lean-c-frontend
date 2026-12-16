/* A part of a long double _Complex object is a long double value, which
   is supported (milestone 15); the complex value itself is not. */
extern long double _Complex z;
double f(void) { return __imag__ z; }
