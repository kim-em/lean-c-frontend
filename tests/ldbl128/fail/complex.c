/* expect: unsupported.long-double */
long double _Complex z;
long double f(void) { return __real__ (z + 1); }
