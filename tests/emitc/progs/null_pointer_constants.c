/* emitc-cflags: -O1 -Werror=uninitialized */
/* Null pointer constants compared with, cast to, or an arm of a
   conditional with another pointer convert by nullToPointer (#327). The
   output prints the implicit conversion as the bare constant: a cast would
   read the bound of `int (*)[n++]`, which only the other operand sets,
   unsequenced with it; and would name `int (*)[]`, which the output
   completes before the comparison (`a` is defined later). */
#include <stdio.h>
typedef int (*F)(int);
static int twice(int x) { return 2 * x; }
F p, q = twice;
int *ip;
const void *cvp;
extern int a[];
int vla_left(int n) { return (void *)0 != (int (*)[n++])0; }
int vla_right(int n) { return (int (*)[n++])0 == (void *)0; }
int incomplete_left(void) { return (void *)0 == &a; }
int incomplete_right(void) { return &a != (void *)0; }
int incomplete_int(void) { return &a != 0; }
int incomplete_cond(int c) { return (c ? &a : (void *)0) != 0; }
int a[2] = { 5, 6 };
static F sf = (F)(void *)0;
int main(void) {
  int n = 3;
  int r = vla_left(n) + vla_right(n);
  r += incomplete_left() + incomplete_right() + incomplete_int() + incomplete_cond(1) + incomplete_cond(0);
  r += (p == (void *)0) + ((void *)0 != q) + ((F)(void *)0 == p);
  r += ((1 ? q : (void *)0) == q) + ((0 ? (void *)0 : p) == 0) + (sf == 0);
  r += (ip == (void *)0) + ((void *)0 == ip) + !(int *)(void *)0 + !(n ? cvp : (void *)0);
  printf("%d %d\n", r, (n ? q : (void *)0)(21));
  return r - 14;
}
