/* lean-cfront: -std=c23 */
/* An enum whose fixed underlying type is the type of a 40-bit bit-field
   (`IntKind.bits`): its compatible type is written as the carrier,
   "ulong", with "compatibleWidth":40 (#276). Before, it decoded as
   `unsigned long`, and the round trip failed. */
struct S { unsigned long b : 40; signed long c : 33; } s;
enum E : __typeof__(s.b + 0) { A = 1 };
enum F : __typeof__(s.c + 0) { B = -1 };
int main(void) { return A + B; }
