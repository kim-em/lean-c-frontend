/* Unsequenced accesses to distinct overlapping members of a union are not
   to the same scalar object, so they are defined (C17 6.5p2, 6.2.5p20;
   docs/INTERP.md, Sequencing: the rule of lean-verified-c-compiler's
   semantics, Touch.Same). A byte member accessed by its name, or as an
   element of a named member array, is not a representation access. Each
   store writes the value already there, so every order gives the same
   result. */
#include <stdio.h>
union u { unsigned i; unsigned char b[4]; char c; };
int main(void) {
  union u g;
  g.i = 2;
  /* A byte member read with a store to a wider member, and the reverse. */
  int r1 = ((g.i = 2) != 0) + g.c;
  int r2 = ((g.i = 2) != 0) + g.b[1];
  int r3 = (g.c = 2) + (int)g.i;
  g.i = (g.c = 2);
  int r4 = (int)g.i;
  /* A byte member reached through `*&` and `&x[0] + 1`. */
  int r5 = ((g.i = 2) != 0) + *&g.c;
  int r6 = ((g.i = 2) != 0) + *(&g.b[0] + 1);
  printf("%d %d %d %d %d %d\n", r1, r2, r3, r4, r5, r6);
  return 0;
}
