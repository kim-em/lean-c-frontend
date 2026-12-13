/* Character arrays initialised by a string literal in braces (C11 6.7.9p14),
   at file scope and block scope, with and without a length. */
#include <stdio.h>
#include <string.h>
char g1[10] = { "hi" };
char g2[] = { "abc" };
struct S { char name[6]; int n; } gs = { { "xyz" }, 3 };
int main(void) {
  char l1[8] = { "local" };
  char l2[] = { "four" };
  struct S ls = { { "ab" }, 5 };
  printf("%s %zu %s %zu %s %d\n", g1, sizeof g1, g2, sizeof g2, gs.name, gs.n);
  printf("%s %zu %s %zu %s %d %d\n", l1, sizeof l1, l2, sizeof l2, ls.name, ls.n, (int)strlen(l1));
  printf("%d %d\n", g1[9], l1[7]);
  return 0;
}
