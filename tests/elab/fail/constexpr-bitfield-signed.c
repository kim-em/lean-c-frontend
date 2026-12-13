/* expect: decl.constexpr-value -std=c23 */
struct S { signed b : 3; };
constexpr struct S s = {-5};
