/* expect: parse.expected at 5:40 count 1 */
/* GCC 14 parses `assume`'s argument as a conditional expression: an
   assignment there is a syntax error ("expected ')' before '=' token"),
   one in parentheses is not (#520). */
int f(int x) { __attribute__((assume(x = 3))); __attribute__((assume((x = 3)))); return x; }
