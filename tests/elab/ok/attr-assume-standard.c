/* lean-cfront: -std=c23 */
/* The standard `[[assume (e)]]` is not GCC 14's: it ignores it (with a
   warning, which -pedantic-errors makes an error, so GCC is not compared)
   and does not type its argument (#520). */
int f(int x) {
  [[assume(x > 0)]];
  [[assume(undeclared_y)]];
  return x;
}
