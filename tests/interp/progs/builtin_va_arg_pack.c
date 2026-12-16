/* __builtin_va_arg_pack and __builtin_va_arg_pack_len in an inline
   definition only (#100), as glibc's fortification wrappers use them. */
#include <stdio.h>
extern inline __attribute__((gnu_inline, always_inline)) int
say(const char *f, ...) {
  return printf(f, __builtin_va_arg_pack()) + 100 * __builtin_va_arg_pack_len();
}
extern inline __attribute__((gnu_inline, always_inline)) int
count(int a, ...) {
  return a + __builtin_va_arg_pack_len();
}
int main(void) {
  int r = say("%d %s %c %.1f\n", 1, "two", '3', 4.0f);
  printf("%d %d %d\n", r, count(10), count(10, 1, 2.0, "x"));
  return say("done\n");
}
