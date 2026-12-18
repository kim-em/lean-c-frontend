/* GNU labels as values: the address of either of two labels on the same
   statement jumps to that statement. GNU C does not promise that the two
   addresses compare equal, and GCC's choice varies with version and flags,
   so this program does not compare them; the interpreter's choice, one
   address, is a unit test (LeanCFrontendTests/Bodies.lean, labelTests). */
#include <stdio.h>

static int run(int k) {
  static void *const tab[] = { &&A, &&B, &&C };
  int r = 0;
  goto *tab[k];
A: B:
  r += 1;
C:
  return r + 10;
}

int main(void) {
  printf("%d %d %d\n", run(0), run(1), run(2));
  return 0;
}
