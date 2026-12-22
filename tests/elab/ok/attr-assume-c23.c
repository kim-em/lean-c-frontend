/* lean-cfront: -std=c23 */
/* `[[gnu::assume (e)]]` and `[[__gnu__::__assume__ (e)]]` are GCC's
   `assume` (#520). */
int f(int x) {
  [[gnu::assume(x > 0)]];
  [[gnu::assume(x), __gnu__::__assume__(x < 10)]] [[gnu::assume(x != 5)]];
  return x;
}
