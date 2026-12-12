/* expect: decl.constexpr-qualifier -std=c23 */
struct S { volatile int v; };
constexpr struct S s = { 1 };
