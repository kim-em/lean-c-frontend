/* expect: expr.read-only */
const _Atomic int x;
void f(void) { x = 1; }
