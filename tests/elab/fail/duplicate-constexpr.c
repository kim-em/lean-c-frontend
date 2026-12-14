/* expect: decl.duplicate-specifier -std=c23 gcc13 */
constexpr constexpr int x = 1;
