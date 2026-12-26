/* expect: init.array at 5:45 */
/* A GNU range's braced list for an array in an automatic initialiser must
   be constant, as in GCC 14 ("array initialized from non-constant array
   expression", at the brace, #349). */
void f(int x) { int a[2][2] = { [0 ... 1] = { x, 0 } }; (void)a; }
