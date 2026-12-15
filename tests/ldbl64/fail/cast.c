/* expect: unsupported.long-double */
double f(double x) { return __real__ (long double _Complex)x; }
