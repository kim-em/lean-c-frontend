/* expect: conv.pointer-to-int */
/* The size is converted to size_t as for an argument (#365). */
void *f(char *p) { return __builtin_alloca(p); }
