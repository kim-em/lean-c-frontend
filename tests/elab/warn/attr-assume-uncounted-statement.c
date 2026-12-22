/* expect: parse.ignored-attribute -std=c23 */
/* gcc: 'assume' attribute ignored */
/* Before a statement other than a null one, GCC 14 types every argument of
   `[[gnu::assume]]` and ignores it, without counting them (#520). */
int f(int x) {
  [[gnu::assume(x, x > 0)]] return x;
}
