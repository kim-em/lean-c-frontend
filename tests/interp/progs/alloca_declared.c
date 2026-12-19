/* In the GNU dialects, a call of alloca declared as glibc declares it
   (without <alloca.h>'s macro) is GCC's builtin (#365); also through
   parentheses, from a block-scope declaration, and from a declaration
   without a prototype. */
#include <stddef.h>
#include <stdio.h>
#include <string.h>

void *alloca(size_t);

static int fill(int n) {
  int *a = alloca(n * sizeof *a);
  int *b = (alloca)(n * sizeof *b);
  for (int i = 0; i < n; i++) { a[i] = i; b[i] = 2 * i; }
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i] + b[i];
  return s;
}

static int block_scope(void) {
  void *alloca();
  char *p = alloca(6);
  strcpy(p, "hello");
  return (int)strlen(p);
}

int main(void) {
  int total = 0;
  for (int i = 1; i <= 8; i++) total += fill(i);
  int len = block_scope();
  printf("%d %d\n", total, len);
  return 0;
}
