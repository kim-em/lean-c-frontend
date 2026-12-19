/* expect: profile.nested-tag-body plain=expr.incomplete at 5:45 */
/* #344: the structure declared in an unselected association is lost. */
#include <stddef.h>
int f(void) {
  (void)_Generic(0, int: 0, default: sizeof(struct S { int pad; int m; }));
  return offsetof(struct S, m);
}
