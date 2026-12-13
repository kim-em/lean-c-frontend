/* expect: unsupported.long-double */
long double _Complex z;
void f(void) { z = z + 1; }
