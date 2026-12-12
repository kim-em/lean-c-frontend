/* Function pointers, arrays of them, and callbacks. */
#include <stdio.h>
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
typedef int (*binop)(int, int);
static int apply(binop f, int a, int b) { return f(a, b); }
static binop pick(int i) { static binop t[] = { add, sub, mul }; return t[i % 3]; }
struct ops { const char *name; int (*fn)(int, int); };
static const struct ops table[] = { {"add", add}, {"sub", sub}, {"mul", &mul} };
int main(void) {
  binop ops[3] = { add, sub, mul };
  for (int i = 0; i < 3; i++) printf("%d ", ops[i](7, 3));
  printf("\n%d %d %d\n", apply(mul, 6, 7), pick(4)(10, 4), (*pick(2))(3, 3));
  for (unsigned i = 0; i < sizeof table / sizeof table[0]; i++) printf("%s=%d\n", table[i].name, table[i].fn(5, 2));
  printf("%d\n", ops[0] == add && ops[1] != add);
  return 0;
}
