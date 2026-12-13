/* expect: unsupported.complex */
double _Complex z;
void f(void) { z = ~z; }
