/* Initialising const objects and structures with const members. */
#include <stdio.h>
struct rec { const int id; int count; const char tag[4]; };
int main(void) {
  struct rec r = { 7, 1, "ab" };
  r.count += 2;
  const struct rec cr = { .id = 3, .tag = { 'x' } };
  const double cd = 2.5;
  const int arr[4] = { 4, 3 };
  const char str[] = "const";
  const union { int i; float f; } cu = { .f = 1.0f };
  printf("%d %d %s %d %d %c %g\n", r.id, r.count, r.tag, cr.id, cr.count, cr.tag[0], cd);
  printf("%d %d %d %s %08x\n", arr[0], arr[1], arr[3], str, cu.i);
  const struct { unsigned a : 3, b : 5; int c; } cb = { 5, 17, -1 };
  printf("%u %u %d\n", cb.a, cb.b, cb.c);
  return r.id + arr[1];
}
