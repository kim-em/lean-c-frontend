/* expect: expr.undeclared at 5:35 count 1 */
/* GCC 14 types the arguments of every GNU attribute it knows on a null
   statement, which it then ignores without counting them: an undeclared
   name is an error (#548). */
void g(void) { __attribute__((hot(missing))); }
