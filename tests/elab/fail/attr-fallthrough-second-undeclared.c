/* expect: expr.undeclared at 4:62 count 1 */
/* Each argument of the GNU fallthrough attribute is typed (#544). */
int f(int x) {
  switch (x) { case 0: x++; __attribute__((fallthrough(1, x, missing))); default: ; }
  return x;
}
