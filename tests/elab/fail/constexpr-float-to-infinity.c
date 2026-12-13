/* expect: decl.constexpr-value -std=c23 */
/* A finite double that is an infinity as a float is not kept exactly. */
constexpr float f = 1e300;
