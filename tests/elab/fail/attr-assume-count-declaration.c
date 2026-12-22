/* expect: attr.bad-argument at 4:18 count 1 */
/* GCC 14 counts `assume`'s arguments on a declaration (#520). */
int f(int x) {
  __attribute__((assume(x, x))) int y = x;
  return y;
}
