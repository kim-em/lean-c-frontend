/* expect: parse.expected */
/* GNU attributes cannot start a statement in a block other than a null
   statement: GCC 14 takes them for a declaration's (#389). */
int h(void) {
  __attribute__((hot)) return 0;
}
