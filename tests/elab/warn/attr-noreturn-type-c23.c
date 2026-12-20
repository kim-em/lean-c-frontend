/* expect: attr.ignored -std=c23 */
/* gcc: 'noreturn' attribute does not apply to types */
/* After the parameters, a C23 attribute appertains to the function type
   (#379). */
int g(void) [[gnu::noreturn]];
