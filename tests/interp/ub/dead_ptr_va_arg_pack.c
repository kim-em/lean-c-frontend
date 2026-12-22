/* expect-ub: use-after-free */
/* A variadic argument forwarded by __builtin_va_arg_pack() after what it
   points to was freed: it is passed again. */
#include <stdlib.h>
static void *alias;
static int sink(int n, ...) { return n; }
inline int wrap(int n, ...) {
  free(alias);
  return sink(n, __builtin_va_arg_pack());
}
int main(void) { int *p = malloc(sizeof *p); alias = p; return wrap(0, p); }
