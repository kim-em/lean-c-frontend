/* expect: profile.complex plain=unsupported.complex */
long double f(void) { return __imag__ (2.0Li); }
