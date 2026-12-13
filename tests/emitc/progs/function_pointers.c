/* Function pointers: arrays, parameters, returns, typedefs. */
#include <stdio.h>
#include <stdlib.h>
typedef int (*binop)(int, int);
static int add(int a, int b) { return a + b; }
static int mul(int a, int b) { return a * b; }
static int sub(int a, int b) { return a - b; }
static binop table[] = { add, mul, &sub };
binop pick(int i) { return table[i]; }
int apply(int (*f)(int, int), int x, int y) { return f(x, y); }
int (*pick2(int i))(int, int) { return i ? mul : add; }
int cmp(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
struct ops { binop op; const char *name; };
int main(void) {
  for (int i = 0; i < 3; i++) printf("%d ", table[i](6, 3));
  printf("\n%d %d %d\n", pick(1)(4, 5), apply(sub, 9, 4), (*pick2(0))(1, 2));
  int v[] = { 5, 1, 4, 2, 3 };
  qsort(v, 5, sizeof v[0], cmp);
  for (int i = 0; i < 5; i++) printf("%d", v[i]);
  struct ops o = { mul, "mul" };
  printf("\n%s %d\n", o.name, o.op(7, 6));
  void (*vp)(void) = 0;
  printf("%d %d\n", vp == 0, add == table[0]);
  return (**pick2(1))(2, 3);
}
