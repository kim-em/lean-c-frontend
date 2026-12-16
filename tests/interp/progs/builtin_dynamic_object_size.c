/* needs-gcc: 12 emitc-needs-gcc: 12 */
/* __builtin_dynamic_object_size (#100): a bound or the unknown answer, and
   the operand is not evaluated. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  (void)argv;
  char *p = malloc(8 + argc);
  size_t s1 = __builtin_dynamic_object_size(p, 1), s3 = __builtin_dynamic_object_size(p++, 3);
  printf("%d %d\n", s1 == 9 || s1 == (size_t)-1, s3 == 9 || s3 == 0);
  free(p);
  return 0;
}
