/* lean-cfront: -std=gnu23 */
/* constfold-min: 16 12 */
/* Integer constant expressions at the places the elaborator folds them,
   naming C23 constexpr objects: an enumerator, a bit-field width, an array
   size, a static assertion, an alignment, a designator and case labels;
   and in a function body. (Reads of the constexpr objects are themselves
   integer constants in the AST, so they are not counted separately.) */
constexpr int c = 21;
constexpr unsigned u = 7u;
enum { A = 3 << 2, B = A + (int)u };
struct S { int x : c - 16; };
int arr[c * 2 - B];
_Static_assert(sizeof(arr) == 23 * sizeof(int), "size");
_Alignas(c > 20 ? 8 : 4) int aligned;
int init[5] = {[c / 7] = 1};
int main(void) {
  switch (arr[0]) {
  case 1 + 2: return 1;
  case c - 0: break;
  case (int)u * 4 ... (int)u * 4 + 1: return 2;
  }
  return c + c - (int)(u << 2);
}
