/* expect: decl.constexpr-tag-definition -std=c23 */
/* A struct defined in a compound literal of the initialiser. */
constexpr int x = sizeof((struct X { int a; }){ 1 });
