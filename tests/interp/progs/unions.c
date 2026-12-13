/* Unions, including type punning through a union. */
#include <stdio.h>
union u { unsigned int i; float f; unsigned char b[4]; };
struct tagged { int kind; union { long l; double d; } v; };
static void show(struct tagged t) { if (t.kind) printf("d=%g\n", t.v.d); else printf("l=%ld\n", t.v.l); }
int main(void) {
  union u x; x.f = 1.0f;
  printf("%08x %d %d %d %d\n", x.i, x.b[0], x.b[1], x.b[2], x.b[3]);
  x.i = 0x40490fdb; printf("%.5f\n", x.f);
  union u y = x; y.b[3] = 0xc0; printf("%.5f\n", y.f);
  struct tagged a = {0, {.l = 77}}, b = {1, {.d = 2.5}};
  show(a); show(b);
  union u z = { 0x01020304 }; printf("%d %zu\n", z.b[0], sizeof z);
  return 0;
}
