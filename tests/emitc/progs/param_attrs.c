/* GNU attributes after a parameter's declarator (issues #108, #118): `mode`
   there gives the parameter its type, so arguments convert to it. */
#include <stdio.h>
static int narrow(int x __attribute__((mode(QI)))) { return x; }
static long wide(int x __attribute__((unused)), int y __attribute__((mode(DI)))) { return y; }
static int keep(int p __attribute__((unused)), int (*cb)(int v __attribute__((mode(HI)))) __attribute__((unused))) {
  return cb(p);
}
static int id(short v) { return v; }
int main(void) {
  volatile int a = 300, b = 257;
  printf("%d %ld %d %d\n", narrow(a), wide(1, 7), keep(70000, id), (int)sizeof(narrow(1)));
  return narrow(b);
}
