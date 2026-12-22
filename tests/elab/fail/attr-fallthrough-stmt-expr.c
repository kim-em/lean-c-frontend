/* expect: expr.undeclared at 4:63 count 1 */
/* Also on a statement after the value of a statement expression, under
   sizeof (#544). */
int f(void) { return sizeof(({ 1L; __attribute__((fallthrough(missing))); })); }
