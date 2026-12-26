/* expect: init.array at 5:44 */
/* A GNU range of arrays with automatic storage from a compound literal of
   the element's type: "array initialized from non-constant array
   expression", as in GCC 14 (#349). */
void f(void) { int a[2][3] = { [0 ... 1] = (int[3]){1, 2, 3} }; (void)a; }
