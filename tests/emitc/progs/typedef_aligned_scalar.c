/* aligned on a typedef of a non-structure type and at a pointer declarator:
   objects, members, parameters and compound literals of the type are
   aligned as it is, its size unchanged. The output spells no typedef, so
   it gives each object and member its alignment. */
#include <stdio.h>
#include <stddef.h>
typedef int T __attribute__((aligned(16)));
typedef int A4[4] __attribute__((aligned(16)));
typedef long *P __attribute__((aligned(32)));
struct M { char c; T t; char d; A4 a; };
struct B { char a; T b : 3; char c; };
T g = 5;
char pad = 1;
T h = 6;
A4 arr[2] = { { 1, 2, 3, 4 }, { 5, 6, 7, 8 } };
struct M m = { 'm', 7, 'd', { 9 } };
P gp = 0;
static int al(const void *p, unsigned long n) { return (unsigned long)p % n == 0; }
static int f(T a, T *p) {
  T l = a;
  char c = 'c';
  T k = *p;
  int *ip = &l;
  (void)c;
  return al(&a, 16) + al(&l, 16) + al(&k, 16) + *ip + k;
}
static int knr(a, b) T a; long b; { return al(&a, 16) + (int)b; }
int main(void) {
  T *tp = &g;
  struct B b = { 1, 2, 3 };
  printf("%zu %zu %zu %zu\n", sizeof(T), _Alignof(T), sizeof(struct M), offsetof(struct M, d));
  printf("%zu %zu %zu\n", sizeof(struct B), offsetof(struct B, c), sizeof(arr));
  printf("%d %d %d %d %d\n", al(&g, 16), al(&h, 16), al(&arr[1], 16), al(&m.t, 16), al(&gp, 32));
  printf("%d %d %d %d\n", f(1, tp), al(&(T){4}, 16), b.b + b.c + m.a[0] + arr[1][3], knr(1, 2L));
  return 0;
}
