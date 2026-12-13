/* expect: decl.constexpr-value -std=c23 */
int g;
struct S { int *p; };
constexpr struct S s = { &g };
