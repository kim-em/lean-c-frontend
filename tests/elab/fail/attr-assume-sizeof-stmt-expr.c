/* expect: expr.undeclared at 3:61 count 1 */
/* As in #544, on a statement after a statement expression's value. */
int main(void) { return sizeof(({ 1L; __attribute__((assume(missing))); })); }
