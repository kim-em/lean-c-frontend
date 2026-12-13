/* lean-cfront: -std=gnu23 */
/* C23: nullptr, bool, true/false, fixed-underlying enums, digit separators, binary constants. */
#include <stdio.h>
enum small : unsigned char { S_A = 1, S_B = 200 };
enum wide : long long { W_BIG = 1'000'000'000'000 };
static bool flag = true;
static int *np = nullptr;
int main(void) {
  bool b = false;
  int bin = 0b1011;
  enum small s = S_B;
  printf("%d %d %d %d %zu %lld\n", flag, b, bin, s, sizeof(enum small), (long long)W_BIG);
  printf("%d %d\n", np == nullptr, 1'000 + 0x1'0);
  if (np) return 1;
  static_assert(sizeof(enum wide) == 8);
  return s - 190;
}
