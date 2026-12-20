/* expect: unsupported.builtin */
/* GCC 14 accepts an old-style definition of strlen after a call of
   __builtin_strlen declared it, which is not modelled (#389 review). */
unsigned long f(const char *p) { return __builtin_strlen(p); }
unsigned long strlen() { return 4; }
