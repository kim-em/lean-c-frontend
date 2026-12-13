/* Thread-local objects (C11 6.2.4p4): _Thread_local and __thread, at file
   and block scope, with initialisers and their addresses. */
#include <stdio.h>
_Thread_local int tcount = 3;
static _Thread_local long tsum;
__thread int tarr[3] = { 1, 2, 3 };
static __thread struct { int a; char b; } tst = { 4, 'x' };
extern _Thread_local int tcount;
static int bump(void) {
  static _Thread_local int calls;
  return ++calls;
}
int main(void) {
  for (int i = 0; i < 3; i++) tsum += tarr[i] * bump();
  int *pc = &tcount;
  *pc += 10;
  tst.a++;
  printf("%d %ld %d %d %c\n", tcount, tsum, bump(), tst.a, tst.b);
  return (int)tsum;
}
