/* expect: expr.undeclared at 3:40 count 1 */
/* As in #544 (fixed by #522). */
int main(void) { __attribute__((assume(missing))); return 0; }
