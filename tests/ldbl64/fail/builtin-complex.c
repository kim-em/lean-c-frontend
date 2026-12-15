/* expect: unsupported.long-double */
/* __builtin_complex of long double makes a long double _Complex value. */
void f(void) { (void)__builtin_complex(1.0L, 2.0L); }
