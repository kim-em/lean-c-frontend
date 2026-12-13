/* expect-ub: effective-type */
/* Assigning a structure into allocated storage gives its bytes the
   effective types of its members (C11 6.5p6): reading the float member
   through an int lvalue is undefined. */
#include <stdlib.h>
struct S { float x; };
int main(void) {
  struct S *p = malloc(sizeof *p);
  struct S v = {1.0f};
  *p = v;
  int r = *(int *)p;
  free(p);
  return r != 0;
}
