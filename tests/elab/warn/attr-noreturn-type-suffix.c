/* expect: attr.ignored -std=c23 */
/* gcc: 'noreturn' attribute does not apply to types */
/* Before a function suffix with C23 attributes, noreturn appertains to a
   type (#379 review). */
int *__attribute__((noreturn)) g(void) [[gnu::unused]];
