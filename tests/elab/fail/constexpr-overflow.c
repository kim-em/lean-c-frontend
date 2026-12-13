/* expect: decl.constexpr-value -std=c23 */
/* An overflow is an error for constexpr, not a warning. */
constexpr int n = 2147483647 + 1;
