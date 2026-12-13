/* lean-cfront: -std=c23 */
/* needs: gcc13 */
/* The C23 subset (PLAN.md, Dialects); constexpr is in constexpr.c, and
   thread_local and #embed come with milestones 9 and 11. */
bool b = true;
bool f0 = false;
alignas(8) int x;
static_assert(alignof(int) == 4);
static_assert(sizeof(long) == 8, "LP64");
typeof(nullptr) np = nullptr;
int *ip = nullptr;
[[deprecated]] int old(void);
[[nodiscard]] int nd(void);
[[maybe_unused]] static int mu;
[[noreturn]] void nr(void);
[[gnu::aligned(16)]] int ga;
int us(int) [[unsequenced]];
int rp(int) [[reproducible]];
typeof(x) y;
typeof_unqual(const int) z;
const int ci = 3;
typeof_unqual(ci) w;
int bin = 0b1010'1010;
long big = 1'000'000;
char u8c = u8'a';
int arr[3] = {};
struct S { int a; double d; } s0 = {};
int unnamed(int, int b2) { return b2; }
enum E : unsigned char { A, B };
enum W { BIG = 0x100000000, SMALL = 1 };
enum E e = B;
void ft(int k) {
  switch (k) {
  case 1: k++; [[fallthrough]];
  case 2: break;
  }
}
