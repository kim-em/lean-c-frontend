/* expect: profile.nested-tag-body at 6:39 count 1 */
/* #347: the attribute's argument is resolved after the tag body. */
#include <stddef.h>
enum { N = 1 };
int f(void) {
  typedef __attribute__((aligned(N))) enum { N = 16 } T;
  struct { char c; T t; } s;
  return offsetof(__typeof__(s), t);
}
