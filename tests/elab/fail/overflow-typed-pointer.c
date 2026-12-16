/* expect: conv.incompatible-pointer */
int f(long *r) { return __builtin_sadd_overflow(1, 2, r); }
