/* expect: lex.bad-number at 4:24 count 3 */
/* A rejected constant is still an operand, so it gives no follow-on
   "expected an expression" (#583). GCC 14 gives the same three. */
void f(void) { int n = 08 + 09; switch (n) { case 08: break; } }
