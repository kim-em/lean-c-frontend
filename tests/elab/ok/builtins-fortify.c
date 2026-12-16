/* The builtins of #100, #104 and #110. */
#include <stddef.h>
typedef __builtin_va_list va_list;
int printf(const char *, ...);
struct S { int b : 3; unsigned long long w : 40; } s;
_Static_assert(__builtin_popcount(0xffu) == 8, "popcount");
_Static_assert(__builtin_add_overflow_p(1, 7, s.b), "add_p");
enum { C = __builtin_clzl(1ul) };
int sat(int a, int b) {
  int r;
  return __builtin_sadd_overflow(a, b, &r) ? (a < 0 ? -2147483647 - 1 : 2147483647) : r;
}
int pred(int a, long long b) { return __builtin_mul_overflow_p(a, b, s.w); }
size_t size(char *p) { return __builtin_object_size(p, 0) + __builtin_object_size(p + 1, 3) + __builtin_object_size(p, 1.0); }
char *copy(char *d, const char *s) { return __builtin___strcpy_chk(d, s, __builtin_object_size(d, 1)); }
extern inline __attribute__((gnu_inline, always_inline)) int say(const char *f, ...) {
  return printf(f, __builtin_va_arg_pack()) + __builtin_va_arg_pack_len();
}
int call(void) { return say("%d\n", 1); }
int vp(const char *f, va_list ap) { return __builtin___vprintf_chk(1, f, ap); }
int sp(char *d, int x) { return __builtin___sprintf_chk(d, 0, (size_t)-1, "%d", x); }
