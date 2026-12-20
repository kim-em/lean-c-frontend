/* GNU attributes in a block before a ';' are an attribute statement, and
   after a label they are the label's, before a statement (#389). */
void g(void);
void h(int c) {
  switch (c) {
  case 1:
    g();
    __attribute__((fallthrough));
  default:
    break;
  }
L: __attribute__((unused)) g();
}
