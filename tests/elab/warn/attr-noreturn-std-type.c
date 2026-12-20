/* expect: attr.ignored -std=c23 */
/* gcc: 'noreturn' attribute ignored */
/* After the type specifiers, the standard noreturn appertains to the
   type (#379). */
int [[noreturn]] g(void);
