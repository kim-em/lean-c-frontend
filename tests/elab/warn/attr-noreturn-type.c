/* expect: attr.ignored */
/* gcc: 'noreturn' attribute does not apply to types */
/* At the start of parentheses before a pointer, noreturn appertains to
   the pointer type (#379). */
int (__attribute__((noreturn)) *g(void));
