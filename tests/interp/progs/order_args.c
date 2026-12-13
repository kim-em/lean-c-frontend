/* Unspecified (but defined) order of argument evaluation. */
#include <stdio.h>
static int f(void) { printf("f "); return 1; }
static int g(void) { printf("g "); return 2; }
int main(void) {
  printf("%d %d\n", f(), g());
  return 0;
}
