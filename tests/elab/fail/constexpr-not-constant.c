/* expect: decl.constexpr-not-constant -std=c23 */
void f(void) { int n = 2; constexpr int x = n; (void)x; }
