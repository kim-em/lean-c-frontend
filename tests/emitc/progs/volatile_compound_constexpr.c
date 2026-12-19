/* lean-cfront: -std=gnu23 */
/* needs-gcc: 13 emitc-needs-gcc: 13 */
/* The initialiser of a `constexpr` object is constant, like a static one,
   whatever the object's storage: a compound literal with a volatile part
   of its type is the braced list it holds there, as in GCC (#342). */
#include <stdio.h>
struct S { int a, b; };
constexpr struct S x = (volatile struct S){1, 2};
int main(void) {
  constexpr struct S l = (volatile struct S){4, 5};
  static constexpr struct S z = (volatile struct S){6, 7};
  printf("%d %d %d %d %d %d\n", x.a, x.b, l.a, l.b, z.a, z.b);
  return 0;
}
