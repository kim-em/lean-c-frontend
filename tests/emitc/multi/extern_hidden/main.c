/* Block-scope extern declarations of objects and functions defined in the
   other unit, whose earlier declarations here a local object hides (C11
   6.2.2p4, p2; #363), and one with no declaration at file scope here. */
#include <stdio.h>
extern int count;
int twice(int);
int bump(void) { int count = 1; { extern int count; count += 10; return count; } }
int call(void) { int twice = 2; { extern int twice(int); return twice(4); } }
int only(void) { int table = 0; { extern int table[3]; return table[1]; } }
int main(void) {
  int b = bump();
  printf("%d %d %d %d\n", b, count, call(), only());
  return 0;
}
