/* GNU labels as values: the outer call of a recursive function saves the
   address of one of its labels, and an inner call jumps to it, continuing
   in the inner call's own frame. */
#include <stdio.h>

static void *saved;

static int f(int depth) {
  if (depth == 0) saved = &&tail;
  if (depth < 3) {
    int r = f(depth + 1);
    printf("depth %d: inner returned %d\n", depth, r);
    if (depth > 0) return r + depth;
    goto *saved;
  }
  goto *saved;
tail:
  return 100 * depth;
}

int main(void) {
  printf("%d\n", f(0));
  return 0;
}
