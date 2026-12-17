/* An initialiser value that writes another subobject of the object it
   initialises (issue #166, Codex's review of PR #174): the values are
   evaluated before the stores (C11 6.7.9p23 allows it; the interpreter
   does so), so the store of `[1] = 1` comes after `a[1] = 9` and a[1] ends
   as 1. The steps are in list order (`[1]` first), and the value naming
   `a` is evaluated into a temporary first (`__initv.N`), so that the
   --emit=c output, whose assignments evaluate each value at its store,
   does the same. */
#include <stdio.h>
struct P { int x, y; };
int main(void) {
  int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) };
  struct P p = { .y = 3, .x = (p.y = 8, 4) };
  int r = 0;
  for (int b[2] = { [1] = 1, [0] = (b[1] = 7, 2) }; b[1] == 1; b[1] = 0) r = b[0];
  printf("%d %d %d %d %d\n", a[0], a[1], p.x, p.y, r);
  return a[1];
}
