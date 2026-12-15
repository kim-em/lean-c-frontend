/* Old-style declarations of libc functions: the builtins still call them
   with their prototypes, so that `size_t` arguments are passed as such. */
#include <stdio.h>
unsigned long strlen();
int strncmp();
static const char *volatile ap = "abc", *volatile bp = "abd";
int main(void) {
  const char *a = ap, *b = bp;
  printf("%lu %d %d\n", __builtin_strlen(a), __builtin_strncmp(a, b, 2),
         __builtin_strncmp(a, b, 3) < 0);
  return 0;
}
