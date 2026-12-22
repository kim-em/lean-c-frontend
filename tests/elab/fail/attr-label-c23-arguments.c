/* expect: attr.bad-argument -std=c23 */
/* So for those before the label (#376 review). */
void g(void) {
  [[gnu::section]] l: ;
}
