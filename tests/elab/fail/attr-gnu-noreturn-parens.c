/* expect: attr.bad-argument -std=c23 */
/* In C23 syntax an attribute that takes no arguments has no parentheses
   (GCC 14: "'noreturn' attribute does not take any arguments"; #376). */
[[gnu::noreturn()]] void f(void);
