/* expect: attr.bad-argument at 4:36 count 1 */
/* And on a label (#520). */
int f(int x) {
  if (x) goto l; l: __attribute__((assume(x, x)));
  return x;
}
