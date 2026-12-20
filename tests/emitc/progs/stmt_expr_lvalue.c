/* The --emit=c round trip of statement expressions that are lvalues
   (#392): the output writes the lvalue itself, and the values of the
   others as GCC 14 computes them. */
#include <stdio.h>
#define REF(x) ({ x; })
struct B { unsigned u3 : 3; int s5 : 5; unsigned long long w40 : 40; };
struct S { int a; struct B b; int arr[2]; };
volatile int vx = 2;
_Atomic int ax = 3;
const int cx = 4;
static struct S gs;
static struct S *get(void) { return &gs; }
int main(void) {
  int x = 1, *p = &x;
  REF(x) = 10;
  REF(*p) += 5;
  REF(REF(x))++;
  int *q = &REF(x);
  REF(get()->a) = 7;
  REF(*get()).arr[1] = 8;
  REF(gs.b.u3) = 6;
  REF(gs.b.s5) -= 20;
  REF(gs.b.w40) = 0xFFFFFFFFFFull;
  REF(gs.b.w40)++;
  unsigned long long w = REF(gs.b.w40) + 0xFFFFFFFFFFull;
  int sum = REF(vx) + REF(ax) + REF(cx);
  __typeof__(REF(cx)) m = 1;
  m += REF(cx);
  int n = 2;
  int arr[2] = {0, 0};
  void *vp = arr;
  REF((*(int (*)[n])vp)[1]) = 9;
  printf("%d %d %d %d %u %d %llu %llu %d %d %d\n", x, *q, gs.a, gs.arr[1], gs.b.u3, gs.b.s5,
         (unsigned long long)gs.b.w40, w, sum, m, arr[1]);
  return x == 16 ? 0 : 1;
}
