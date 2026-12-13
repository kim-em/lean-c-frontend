/* expect: decl.constexpr-redeclared -std=c23 */
extern const int x;
constexpr int x = 1;
