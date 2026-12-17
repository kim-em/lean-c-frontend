/* `++` on a pointer to a variable length array is one evaluation with
   respect to an indeterminately sequenced call (C17 6.5.2.4p2, #142): put
   runs before or after the increment, never between its read and its
   store, so p ends at a + 3 or a + 2, not a + 1. */
#include <stdio.h>
static int n = 4;
static int a[4][4];
static void put(int (**q)[4]) { *q = a + 2; }
int main(void) {
  int (*p)[n] = a;
  int r = (p++, 0) + (put(&p), 0);
  int (*s)[n] = a;
  r += (s += 1, 0) + (put(&s), 0);
  printf("%d %d\n", (int)(p - a), (int)(s - a));
  return r;
}
