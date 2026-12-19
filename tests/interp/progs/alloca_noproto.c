/* alloca declared without a prototype, and never with one: GCC compiles a
   call with one integer argument as its builtin, the argument converted
   to size_t (#365). */
#include <stdio.h>

void *alloca();

static int sum(int n) {
  int *a = alloca(n * sizeof(int));
  char *c = alloca('c');
  short k = 3;
  long *l = alloca(k * sizeof(long));
  for (int i = 0; i < n; i++) a[i] = i + 1;
  c[98] = 1;
  l[2] = 10;
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s + c[98] + (int)l[2];
}

int main(void) {
  int t = 0;
  for (int i = 1; i <= 5; i++) t += sum(i);
  printf("%d\n", t);
  return 0;
}
