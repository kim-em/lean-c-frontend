/* expect: parse.expected */
/* GNU attributes before a label in a block start a declaration, as in
   GCC 14 (#389). */
void h(void) {
  __attribute__((unused)) L: ;
}
