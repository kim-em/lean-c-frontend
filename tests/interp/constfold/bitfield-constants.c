/* lean-cfront: -std=gnu23 */
/* constfold-min: 30 17 */
/* constexpr bit-field members in integer constant expressions (C23
   6.6p7). A member whose value promotes to int or unsigned int by its
   width, or that is as wide as its declared type, is replaced by its value,
   of the promoted type: unsigned a : 3 promotes to int, so cs.a - 6 is
   negative. A member wider than int whose declared type is wider computes
   in a type of exactly its width, which no constant has, so its read stays
   a read: cs.x + 1 wraps to 0 at 40 bits. */
struct S { unsigned a : 3; int b : 4; long full : 64; unsigned long ub : 32; unsigned long x : 40; long y : 33; };
constexpr struct S cs = { 5, -3, -9, 0xffffffffu, 0xffffffffffUL, -7 };
int arr[cs.a - 6 < 0 ? cs.a + cs.b : -1];
enum { A = cs.a - 6, B = cs.b * 2, C = (int)(cs.full + 10), D = (int)(cs.ub + 2u), X = (int)(cs.x + 1), Y = (int)(cs.y - 1) };
_Static_assert(sizeof(arr) == 2 * sizeof(int), "size");
_Static_assert(A == -1 && B == -6 && C == 1 && D == 1 && X == 0 && Y == -8, "values");
int main(void) {
  switch (cs.b) {
  case cs.a - 9: return 1;
  case cs.b: break;
  }
  return (int)(cs.x + 1) + A + 1 + (cs.y + 7 == 0 ? 0 : 1);
}
