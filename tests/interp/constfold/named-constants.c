/* lean-cfront: -std=gnu23 */
/* constfold-min: 13 8 */
/* Reads of named constants of every arithmetic type, which the elaborator
   replaces by their values (C23 6.6p7): a floating constexpr object cast
   to an integer type is an integer constant expression (6.6p8), as are a
   bit-field member, which promotes to int, and a zero-initialised member. */
struct S { unsigned a : 3; int b; double d; long z; };
constexpr struct S cs = {5, 7, 2.5};
constexpr double cd = 1.5;
constexpr float cf = 0.25f;
constexpr _Bool cb = 1;
int arr[(int)cd + cs.b + (int)cs.d];
enum { E = -cs.a, F = (int)cf + cs.z + 2 };
_Static_assert(sizeof(arr) == 10 * sizeof(int), "size");
_Static_assert(E == -5 && F == 2, "values");
int main(void) {
  switch (cs.b) {
  case (int)cd + cb + 5: break;
  case -cs.a: return 1;
  }
  return (int)cd + cs.a - 6 + (cb ? 0 : 1) + (int)(cd * 2) - 3 + E + 5;
}
