/* expect: decl.constexpr-value -std=c23 */
/* 8 does not fit a 3-bit field. */
struct S { unsigned b : 3; };
constexpr struct S s = {8};
