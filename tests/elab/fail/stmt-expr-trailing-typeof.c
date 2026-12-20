/* expect: unsupported.stmt-expr-trailing-typeof at 8:57 */
/* A declaration without declarators after the value of a statement
   expression, with a `typeof` of a variably modified expression that is not
   an identifier: GCC 14 makes a statement of `__typeof__(*pa);` (the
   statement expression has no value, `sizeof` gives 1) but not of
   `__typeof__(&a);` (8), which the frontend does not follow (#447). */
int f(int n) {
  int (*pa)[n] = 0; return sizeof (__extension__ ({ 1L; __typeof__(*pa); }));
}
