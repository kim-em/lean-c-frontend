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
int fnd(int) { return 0; }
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
int f23 [[maybe_unused]] [[deprecated]] (void);
void p23(int ([[maybe_unused]] int));
enum E23 : unsigned { A23 };
struct S23 { enum E23 : 1; int x; };
[[vendor::x(L"\x1234\141")]] int o23;
[[]];
void for23(void) { for ([[]];;) break; }
