/* A call of __builtin_alloca is a call: its argument's side effects come
   before the enclosing assignment's store, so this is defined, as in GCC,
   which leaves n equal to 1 (#365). */
#include <stdio.h>

int main(void) {
  unsigned long n = 4;
  n = (__builtin_alloca(n++) != 0);
  unsigned long m = 2;
  char *p = __builtin_alloca(m++ + 3);
  p[4] = 'x';
  printf("%lu %lu %c\n", n, m, p[4]);
  return 0;
}
