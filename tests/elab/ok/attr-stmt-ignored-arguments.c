/* lean-cfront: -std=c23 */
/* GCC does not count the arguments of the attributes of a statement it
   does not process (#376 review). */
void g(int x) {
  [[gnu::aligned(1, 2)]];
  [[gnu::section]];
  [[gnu::assume(x > 0)]];
}
