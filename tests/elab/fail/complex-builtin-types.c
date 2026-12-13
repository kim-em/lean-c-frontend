/* expect: expr.type */
double _Complex z;
void f(void) { z = __builtin_complex(1.0f, 2.0); }
