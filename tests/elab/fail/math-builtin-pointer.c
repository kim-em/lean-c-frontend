/* expect: conv.incompatible */
/* The argument of __builtin_floor converts to double as for a prototype (#230). */
double f(const char *s) { return __builtin_floor(s); }
