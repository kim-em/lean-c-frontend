/* expect: expr.undeclared -std=c23 at 5:20 count 1 */
/* Every argument is typed, even where GCC 14 ignores the attribute without
   counting them (#520). */
int f(int x) {
  [[gnu::assume(x, missing)]] return x;
}
