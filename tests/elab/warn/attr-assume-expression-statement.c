/* expect: attr.ignored -std=c23 */
/* gcc: 'assume' attribute ignored */
/* Before an expression statement GCC 14 types `assume`'s argument and
   ignores the attribute (#520). */
int f(int x) { [[gnu::assume(x > 0)]] x++; return x; }
