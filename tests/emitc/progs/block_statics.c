/* Block-scope statics, shadowing and lifetimes. */
#include <stdio.h>
int counter(void) { static int n; return ++n; }
int counter2(void) { static int n = 10; { static int n = 100; n++; } return n++; }
const char *label(int i) { static const char *names[] = { "zero", "one", "two" }; return names[i]; }
int x = 1;
int shadow(void) {
  int r = x;
  int x = 2;
  { int x = 3; r = r * 10 + x; }
  r = r * 10 + x;
  return r;
}
int *addr(void) { static int keep = 7; return &keep; }
int main(void) {
  counter(); counter();
  int c1 = counter(), c2 = counter2(), c3 = counter2();
  printf("%d %d %d\n", c1, c2, c3);
  printf("%s %s %d\n", label(1), label(2), shadow());
  *addr() += 1;
  printf("%d\n", *addr());
  for (int i = 0; i < 2; i++) { static int s; s += i + 1; printf("%d ", s); }
  extern int x;
  printf("%d\n", x);
  return counter();
}
