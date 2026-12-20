/* expect: attr.bad-argument */
/* GNU attributes start a declaration in a block, as in GCC 14, whatever
   follows them but a ';': here of 'f', with implicit int, whose attribute
   has an argument too many (#389). */
void h(void) {
  __attribute__((unused(1))) f();
}
