/* expect: expr.undeclared -std=c23 at 4:30 count 1 */
/* `[[gnu::assume (e)]]` is GCC's `assume` too: its argument is typed
   (#520). */
int f(int x) { [[gnu::assume(undeclared_y > 0)]]; return x; }
