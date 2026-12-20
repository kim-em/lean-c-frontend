/* expect: init.array */
/* An array with automatic storage is not initialised from a compound
   literal, whatever the literal, as in GCC 14 (#444). */
void f(void) {
  __extension__ struct S { int a[2]; } s = { (int[2]){7, 8} };
  (void)s;
}
