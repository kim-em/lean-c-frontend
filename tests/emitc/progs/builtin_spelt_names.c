/* Declarations named like builtins whose builtins the --emit=c output also
   prints (#477): a static function defined after the builtin's calls, a
   static function named like the builtin the output prints for an
   initialisation, block-scope objects declared after the builtin's call in
   their block or lifted to file scope, an enumeration constant, and a file-
   scope object defined after the builtin's call. The output must rename
   them (keeping their symbols) so that its builtin calls stay builtins. */
#include <stdio.h>

struct S { int a[40]; };
static int calls;
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) {
  (void)s; (void)n; calls++; return d;
}
static int g(unsigned x) { return (int)x + 40; }
static void bump(void) { calls += 100; }

static int counts(void) {
  volatile unsigned long v = 12;
  return __builtin_ctzl(v) * 100 + __builtin_clzl(v);
}
static int __builtin_ctzl(unsigned long n) { return (int)n + 1000; }
static int __builtin_clzll(unsigned long long n) { return (int)n + 2000; }

static int popcounts(void) {
  volatile unsigned v = 3;
  int r = __builtin_popcount(v);
  int (*__builtin_popcount)(unsigned) = g;
  r += __builtin_popcount(v);
  {
    static int (*__builtin_popcountl)(unsigned) = g;
    r += __builtin_popcountl(v);
  }
  return r + __builtin_popcountl(v);
}

static int popcount_before(void) { volatile unsigned v = 7; return __builtin_popcount(v); }
enum { __builtin_popcount = 30 };

static int bswap_before(void) { volatile unsigned short v = 0x0102; return __builtin_bswap16(v); }
void (*__builtin_bswap16)(void) = bump;

int main(void) {
  volatile int k = 5;
  struct S s = { .a[3] = k };
  char a = 1, b = 0;
  __builtin_memcpy(&b, &a, 1);
  printf("init %d %d memcpy %d calls %d\n", s.a[3], s.a[10], b, calls);
  printf("counts %d %d\n", counts(), __builtin_ctzl(5));
  printf("popcounts %d\n", popcounts());
  printf("popcount %d %d\n", popcount_before(), __builtin_popcount);
  printf("bswap %d\n", bswap_before());
  __builtin_bswap16();
  printf("calls %d\n", calls);
  return 0;
}
