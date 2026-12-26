/* expect: init.range-array at 5:42 */
/* A compound literal of array type converted to a pointer is not a GNU
   range's value in an automatic initialiser, as in GCC 14 ("invalid use
   of non-lvalue array", #349). */
void f(void) { int *p[2] = { [0 ... 1] = (int[2]){1, 2} }; (void)p; }
