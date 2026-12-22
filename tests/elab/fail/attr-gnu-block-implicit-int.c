/* expect: decl.implicit-int */
/* After GNU attributes, 'x = 1' in a block declares an int 'x', with
   implicit int, as in GCC 14, rather than assign to the global (#389). */
int x;
void h(void) {
  __attribute__((unused)) x = 1;
}
