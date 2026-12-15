/* lean-cfront: -std=gnu23 */
/* A bit-field of an enumerated type takes the types of its compatible
   type's bit-fields (GCC): one of 41 bits of an enumeration whose
   underlying type is unsigned long computes in a type of 41 bits, so
   doubling 2^40 wraps to 0; one of 8 bits is an unsigned char that
   promotes to int. */
#include <stdio.h>
enum big : unsigned long { B0, B1, BMAX = 0x10000000000 };
struct s { enum big e : 41; enum big f : 8; enum big full : 64; };
#define T(e) _Generic((e), int: "int", unsigned: "unsigned", long: "long", unsigned long: "ulong", \
  unsigned char: "uchar", default: "other")
int main(void) {
  struct s v = { BMAX, B1, BMAX };
  printf("%s %s %s %s %s\n", T(v.e), T(v.e + 0), T(v.f), T(v.f - 2), T(v.full + 0));
  printf("%lu %lu %d %lu\n", (unsigned long)(v.e * 2), (unsigned long)(v.e + 1), v.f - 2, v.full * 2);
  return (int)(v.e * 2);
}
