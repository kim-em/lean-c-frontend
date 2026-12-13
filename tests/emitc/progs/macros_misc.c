/* do-while(0) macros, __extension__, __typeof__, __alignof__, offsetof, static_assert. */
#include <stdio.h>
#include <stddef.h>
#include <assert.h>
#define SWAP(a, b) do { __typeof__(a) _t = (a); (a) = (b); (b) = _t; } while (0)
struct layout { char c; long l; short s[3]; };
_Static_assert(sizeof(struct layout) == 24, "layout");
int main(void) {
  int x = 1, y = 2;
  SWAP(x, y);
  double p = 1.5, q = 2.5;
  SWAP(p, q);
  __extension__ long long e = 5;
  __typeof__(e) f = e * 2;
  printf("%d %d %g %g %lld %zu\n", x, y, p, q, f, __alignof__(e));
  printf("%zu %zu %zu\n", offsetof(struct layout, l), offsetof(struct layout, s[2]), sizeof(__typeof__(p)));
  static_assert(offsetof(struct layout, s) == 16, "s");
  return x * 10 + y;
}
