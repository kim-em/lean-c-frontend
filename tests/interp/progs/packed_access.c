/* Members of packed structures, and members with their own packed
   attribute, are accessed unaligned (GCC), through every subobject path:
   member access, initialisation, and subscripts of a packed member array. */
#include <stdio.h>
struct P { char c; int a[2]; } __attribute__((packed));
struct F { char c; int x __attribute__((packed)); short s; };
struct Q { char c; struct P p; } __attribute__((packed));
int main(void) {
  struct P p = {1, {2, 3}};
  p.a[1] += 10;
  struct F f = {4, 5, 6};
  f.x *= 3;
  struct Q q = {7, {8, {9, 10}}};
  q.p.a[0]++;
  struct P arr[2] = {{1, {2, 3}}, {4, {5, 6}}};
  arr[1].a[1] = 60;
  printf("%d %d %d %d %d %d %d %d\n", p.c, p.a[0], p.a[1], f.x, f.s, q.p.a[0], q.p.a[1],
         arr[1].a[1] + arr[0].a[0]);
  return 0;
}
