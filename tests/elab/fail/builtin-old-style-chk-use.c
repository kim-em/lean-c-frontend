/* expect: unsupported.builtin */
/* After an old-style definition of __memcpy_chk, GCC 14 types a use of it
   with its built-in's prototype (it rejects this call, with too few
   arguments), which is not modelled (#389 review). */
void *__memcpy_chk() { return 0; }
void *g(void) { return __memcpy_chk(); }
