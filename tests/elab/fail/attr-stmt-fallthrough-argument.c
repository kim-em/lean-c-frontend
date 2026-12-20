/* expect: attr.bad-argument -std=c23 */
/* So on an expression statement (#376 review). */
void f(void);
void g(void) {
  [[fallthrough(1)]] f();
}
