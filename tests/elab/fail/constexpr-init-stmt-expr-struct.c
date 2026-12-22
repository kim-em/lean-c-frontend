/* expect: decl.constexpr-tag-definition -std=gnu23 */
/* Nor in a statement expression of its initialiser (GCC rejects it). */
int f(void) {
  constexpr int x = ({ struct U { int a; } u = { 1 }; 0; });
  return x;
}
