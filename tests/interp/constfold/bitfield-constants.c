/* lean-cfront: -std=gnu23 */
/* constfold-min: 34 22 */
/* constexpr bit-field members in integer constant expressions (C23
   6.6p7). Every member is replaced by its value, of GCC's type of the
   field, which promotes by the field's width: unsigned a : 3 promotes to
   int, so cs.a - 6 is negative; a member wider than int whose declared
   type is wider has a type of exactly its width, in which arithmetic on it
   is done, so cs.x + 1 wraps to 0 at 40 bits. The type queries see the
   field's type: (0, cs.h) for a long of width 16 is a short. */
struct S { unsigned a : 3; int b : 4; long full : 64; unsigned long ub : 32; unsigned long x : 40; long y : 33;
           long h : 16; };
constexpr struct S cs = { 5, -3, -9, 0xffffffffu, 0xffffffffffUL, -7, -2 };
int arr[cs.a - 6 < 0 ? cs.a + cs.b : -1];
enum { A = cs.a - 6, B = cs.b * 2, C = (int)(cs.full + 10), D = (int)(cs.ub + 2u), X = (int)(cs.x + 1), Y = (int)(cs.y - 1) };
_Static_assert(sizeof(arr) == 2 * sizeof(int), "size");
_Static_assert(A == -1 && B == -6 && C == 1 && D == 1 && X == 0 && Y == -8, "values");
_Static_assert(_Generic((0, cs.h), short: 1, default: 0) && sizeof((0, cs.h)) == 2, "16-bit field");
_Static_assert(_Generic(cs.x + 0, unsigned long: 0, default: 1) && cs.x == -1, "40-bit field");
_Static_assert(sizeof((0, cs.a)) == 1 && cs.h + 2 == 0, "narrow fields");
int main(void) {
  switch (cs.b) {
  case cs.a - 9: return 1;
  case cs.b: break;
  }
  switch (cs.x) {
  case 0xffffffffffUL: break;
  default: return 2;
  }
  return (int)(cs.x + 1) + A + 1 + (cs.y + 7 == 0 ? 0 : 1);
}
