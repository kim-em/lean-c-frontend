/* lean-cfront: -std=gnu23 */
/* constfold-min: 19 11 */
/* Reads of named constants of every arithmetic type, which the elaborator
   replaces by their values (C23 6.6p7): a floating constexpr object cast
   to an integer type is an integer constant expression (6.6p8), as are a
   bit-field member (replaced by its value, of the type it promotes to:
   bitfield-constants.c) and a zero-initialised member, of a structure or
   the active member of a union. A comma operator may appear in an operand that is not evaluated
   (C11 6.6p3). */
struct S { unsigned a : 3; int b; double d; long z; };
constexpr struct S cs = {5, 7, 2.5};
constexpr double cd = 1.5;
constexpr float cf = 0.25f;
constexpr _Bool cb = 1;
union U { int a; float f; };
constexpr union U cu = {};
int arr[(int)cd + cs.b + (int)cs.d];
enum { E = -cs.a, F = (int)cf + cs.z + 2, G = (1 || (0, 0)) + cu.a, H = 0 ? (1, 2) : 4 };
_Static_assert(sizeof(arr) == 10 * sizeof(int), "size");
_Static_assert(E == -5 && F == 2 && G == 1 && H == 4, "values");
int skipped[(0 && (1, 0)) + 2];
int main(void) {
  switch (cs.b) {
  case (int)cd + cb + 5: break;
  case -cs.a: return 1;
  }
  return (int)cd + cs.a - 6 + (cb ? 0 : 1) + (int)(cd * 2) - 3 + E + 5 + G - 1 + (H - 4) + (int)sizeof skipped - 8;
}
