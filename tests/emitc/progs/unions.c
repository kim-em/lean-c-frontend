/* Unions: type punning through members, nested, initialised. */
#include <stdio.h>
union num { int i; float f; unsigned char bytes[4]; };
struct tagged { int kind; union { long l; double d; } u; };
static union num gn = { .f = 1.0f };
static struct tagged gt = { 2, { .d = 2.5 } };
int main(void) {
  union num n;
  n.f = 1.0f;
  printf("%08x %d\n", n.i, n.bytes[3]);
  printf("%08x %g\n", gn.i, gt.u.d);
  struct tagged t = { 1, { 99 } };
  printf("%d %ld %zu\n", t.kind, t.u.l, sizeof(union num));
  union num m = { 0x41424344 };
  printf("%c%c\n", m.bytes[0], m.bytes[3]);
  return n.bytes[3] & 0x3f;
}
