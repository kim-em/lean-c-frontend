/* expect: attr.ignored */
/* gcc: 'noreturn' attribute does not apply to types */
/* At a pointer that another pointer follows, noreturn appertains to the
   pointer type (#379). */
int *__attribute__((noreturn)) *g(void);
