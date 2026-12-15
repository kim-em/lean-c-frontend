/* expect: unsupported.long-double */
/* The usual arithmetic conversions of a conditional give long double _Complex. */
long double l;
double _Complex z;
void f(int c) { (void)(c ? l : z); }
