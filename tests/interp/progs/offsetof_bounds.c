/* offsetof subscripts within bounds (#336): one past the end of the last
   designator's array, nested designators, rows, flexible array members and
   a trailing zero-length array (GNU), also through an alternative of a
   union that ends the structure, through the macro and the builtin;
   the values are used at run time and in static initialisers. */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct s { char c; int a[2]; struct { short b[3]; } n[2]; long m[2][3]; };
struct f { int k; double fl[]; };
struct z { short k; int z[0]; };
struct u { int k; union { struct { int n; char z[0]; } inner; int i; } u; };

static unsigned long table[] = {
  offsetof(struct s, a[0]), offsetof(struct s, a[2]), offsetof(struct s, n[1].b[3]),
  offsetof(struct s, n[2]), offsetof(struct s, m[1][3]), offsetof(struct s, m[2]),
  __builtin_offsetof(struct s, m[0][3]), offsetof(struct f, fl[0]),
  offsetof(struct f, fl[100]), offsetof(struct z, z[5]), offsetof(struct u, u.inner.z[3]),
};
_Static_assert(offsetof(struct s, a[2]) == offsetof(struct s, n), "one past a");
enum { E = (int)offsetof(struct s, n[1].b[2]) };

int main(void) {
  for (unsigned i = 0; i < sizeof table / sizeof table[0]; i++) printf("%lu ", table[i]);
  printf("%d\n", E);
  /* The idiom the unbounded flexible array subscripts are for. */
  struct f *p = malloc(offsetof(struct f, fl[4]));
  if (!p) return 1;
  p->k = 4;
  for (int i = 0; i < 4; i++) p->fl[i] = i * 0.5;
  printf("%zu %g\n", offsetof(struct f, fl[4]) - offsetof(struct f, fl[1]), p->fl[3]);
  free(p);
  struct s t;
  memset(&t, 0, sizeof t);
  return offsetof(struct s, m[2]) == offsetof(struct s, m) + sizeof t.m ? 0 : 2;
}
