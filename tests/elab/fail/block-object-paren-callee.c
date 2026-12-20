/* expect: expr.undeclared -std=c17 at 4:23 */
/* Nor through parentheses, as GCC 14 (#398). */
void a(void) { extern int (*fp)(int); }
int k(void) { return (fp)(1); }
