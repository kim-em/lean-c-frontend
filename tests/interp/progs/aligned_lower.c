/* `aligned` on an object may lower its alignment below its type's, as GCC
   14 does on x86-64 and AArch64 (#350): not `_Alignas`, nor on a member.
   Several `aligned` attributes and `_Alignas` give the largest; a
   declaration without one gives the type's, and so does one where the
   type is incomplete. */
#include <stdio.h>
long a1 __attribute__((aligned(4)));
long a2 __attribute__((aligned(4))) __attribute__((aligned(2)));
__attribute__((aligned(4))) long a3;
__attribute__((aligned(16))) long a4 __attribute__((aligned(4)));
_Alignas(8) long a5 __attribute__((aligned(4)));
long double ld __attribute__((aligned(4))) = 1.5L;
long arr[10] __attribute__((aligned(4))) = {1, 2};
long arr2[3][2] __attribute__((aligned(1)));
struct S { long x; } s __attribute__((aligned(2))) = {3};
struct T { char c; long m __attribute__((aligned(2))); } t;
long *pp __attribute__((aligned(2)));
_Atomic long at __attribute__((aligned(4)));
extern long r1; long r1 __attribute__((aligned(4)));
long r2 __attribute__((aligned(4))); extern long r2;
long r3 __attribute__((aligned(4))); extern long r3 __attribute__((aligned(2)));
static long st __attribute__((aligned(1))) = 7;
_Thread_local long tl __attribute__((aligned(2)));
struct I inc __attribute__((aligned(2)));
struct I { double d; };
long inca[] __attribute__((aligned(2)));
#define P(x) printf("%s %zu\n", #x, (size_t)__alignof__(x))
int main(void) {
  long l1 __attribute__((aligned(4))) = 5;
  static long l2 __attribute__((aligned(2)));
  long l3[10] __attribute__((aligned(4)));
  extern long r1;
  l3[0] = 1;
  P(a1); P(a2); P(a3); P(a4); P(a5); P(ld); P(arr); P(arr2); P(s); P(t.m); P(pp); P(at);
  P(r1); P(r2); P(r3); P(st); P(tl); P(inc); P(inca); P(l1); P(l2); P(l3);
  P(arr[0]); P(s.x);
  printf("%zu %zu %zu\n", sizeof a1, sizeof ld, sizeof arr);
  return (int)(a1 + ld + arr[1] + s.x + st + l1 + l2 + l3[0] + r1);
}
