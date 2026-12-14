/* expect: unsupported.long-double */
long double l;
double _Complex z;
double g(void) { return __real__ (l + z); }
