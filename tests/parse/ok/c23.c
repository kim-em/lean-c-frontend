/* lean-cfront: -std=c23 */
[[nodiscard]] int fnd(void);
[[deprecated("old")]] int old;
[[maybe_unused]] static int mu;
[[gnu::aligned(16)]] int aligned16;
[[noreturn]] void stop(void);
bool b = true, c = false;
void *p = nullptr;
alignas(8) char buf[8];
static_assert(sizeof(int) == 4);
static_assert(1, "message");
thread_local int tl;
typeof(b) b2;
typeof_unqual(const int) unq;
int bin = 0b1010;
int sep = 1'000'000;
unsigned u8c = u8'x';
constexpr int ce = 3;
enum Small : unsigned char { S0, S1 };
int f(int) { return 0; }
void vf(...);
void g(int x) {
  switch (x) {
    case 1: x++;
      [[fallthrough]];
    case 2: break;
  }
  int a[3] = {};
  (void)a;
}
