/* Automatic objects with const subobjects are initialised, never assigned:
   const scalars and arrays, structures with const members copied and
   listed, const bit-fields, const unions and const compound literals. */
#include <stdio.h>
struct S { const int a; int b; };
struct B { const unsigned f : 3; unsigned g : 5; const signed h : 4; };
union U { const int i; char c; };
struct N { struct S s; const char name[4]; int tail[2]; };
static struct S make(int a, int b) { struct S s = { a, b }; return s; }
static int sum(struct S t, int k) {
  const int x = 5 + k;
  struct S s = t;
  struct S s2 = { 1, 2 };
  const struct B b = { 3, 4, -2 };
  struct B b2 = { 5 };
  const char str[] = "hi";
  const int arr[3] = { [1] = 7 };
  const struct S *p = &(const struct S){ 9, 10 };
  const int *q = (const int[]){ 11, 12, 13 };
  union U u = { 4 };
  struct N n = { { 20, 21 }, "abc", { [1] = 22 } };
  const struct S m = make(30, 31);
  printf("%d %d %d %d %d %d %u %u %d %u %s %d %d %d %d %d %d %d %d %s %d %d %d\n",
         x, s.a, s.b, s2.a, s2.b, b.f, b.g, b.h, b2.f, b2.g, str, arr[0], arr[1],
         p->a, p->b, q[2], u.i, n.s.a, n.s.b, n.name, n.tail[1], m.a, m.b);
  return x + s.a + b.f + n.tail[0];
}
int main(void) {
  int r = 0;
  for (int i = 0; i < 2; i++) {
    const int twice = i * 2;
    r += sum(make(i, i + 1), twice);
  }
  return r;
}
