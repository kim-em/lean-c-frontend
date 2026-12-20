/* expect: decl.implicit-int -fpermissive */
/* gcc: type defaults to 'int' in declaration of 'x' */
/* With -fpermissive, GNU attributes before 'x = 1' in a block declare an
   int 'x', which hides the global, as in GCC 14 (#389). */
int x;
int h(void) {
  __attribute__((unused)) x = 1;
  return x;
}
