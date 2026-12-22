/* expect: attr.bad-argument */
/* assume takes one argument, on a statement (#376 review). */
void g(int x) {
  __attribute__((assume(x, 1)));
}
