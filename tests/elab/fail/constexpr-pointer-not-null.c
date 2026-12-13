/* expect: decl.constexpr-value -std=c23 */
int g;
constexpr int *p = &g;
