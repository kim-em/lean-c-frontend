/* expect: profile.complex at 2:55 */
double f(double a) { return __real__ __builtin_complex(a, a); }
