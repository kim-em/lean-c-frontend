/* expect: decl.constexpr-variably-modified -std=c23 */
void f(int n) { constexpr int (*p)[n] = 0; (void)p; }
