/* expect: unsupported.builtin */
/* GCC 14 checks a prototype after an old-style definition of some of its
   built-in functions, such as __memcpy_chk, against the built-in's
   prototype, which is not modelled (#389). GCC accepts this one. */
void *__memcpy_chk() { return 0; }
void *__memcpy_chk(void *, const void *, unsigned long, unsigned long);
