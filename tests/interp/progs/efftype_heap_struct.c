/* After a structure is stored into allocated storage, its members are read
   through lvalues of their own types, and a store of another type
   changes the effective type again (C11 6.5p6). */
#include <stdio.h>
#include <stdlib.h>
struct S { float x; int n; };
int main(void) {
  struct S *p = malloc(sizeof *p);
  struct S v = {1.5f, 7};
  *p = v;
  float f = p->x;
  int n = p->n;
  *(int *)p = 3;
  printf("%g %d %d\n", f, n, *(int *)p);
  free(p);
  return 0;
}
