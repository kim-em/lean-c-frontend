/* expect: profile.complex plain=unsupported.complex */
int f(void) { return __imag__ (2i); }
