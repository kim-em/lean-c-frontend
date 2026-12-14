/* An _Atomic pointer to a structure, shared by two units in which the
   structure has different numbers (state.c declares another one first). */
#include <stdio.h>
struct A { int x; };
extern struct A *_Atomic ap;
void advance(void);
int main(void) {
  printf("%d\n", ap->x);
  advance();
  printf("%d\n", ap->x);
  return ap->x;
}
