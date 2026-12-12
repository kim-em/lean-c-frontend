/* expect: expr.read-only -std=c23 */
constexpr int a = 1;
void f(void) { a = 2; }
