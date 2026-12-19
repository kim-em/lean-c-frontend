/* Static initialisers whose conditionals have a constant condition keep it
   (#367), and --emit=c prints it: a pointer condition (`&f`, `(void *)f`,
   `(F)1`, `(F)&obj`, `(F)(void *)0`), an arithmetic one as its value, with
   the arm not evaluated a null pointer, also when the selected arm is a
   null pointer too (`(F)1 ? 0 : f`, printed with one arm cast). */
#include <stdio.h>
typedef void (*F)(void);
void f(void) {}
void f2(void) {}
int obj, arr[4];

static F p1 = &f ? f : 0;
static F p2 = (void *)f ? f : 0;
static F p3 = (F)1 ? f : 0;
static F p4 = (F)&obj ? f : 0;
static F p5 = (F)(void *)0 ? 0 : f;
static F p6 = (F)1 ? 0 : f;
static F p7 = f ? f2 : 0;
static int *q1 = (&f ? (int *)0 : &obj) ? &obj : &arr[2];
static int *q2 = !f ? 0 : &obj;
static int *q3 = (&obj ? arr : 0) + 3;
static _Bool b1 = (_Bool)((F)1 ? 0 : f);
static long l1 = (long)(&obj ? &arr[1] : 0);
F fa[] = { &f ? f : 0, (F)&obj ? 0 : f2 };

F blk(int k) {
  static F k1 = &f ? f : 0;
  static F k2 = (F)1 ? 0 : f;
  static F k3 = (F)(void *)0 ? 0 : f2;
  return k == 1 ? k1 : k == 2 ? k2 : k3;
}

int main(void) {
  printf("%d %d %d %d %d %d %d\n", p1 == f, p2 == f, p3 == f, p4 == f, p5 == f, p6 == 0, p7 == f2);
  printf("%d %d %d %d %d\n", q1 == &arr[2], q2 == &obj, q3 == &arr[3], b1, l1 == (long)&arr[1]);
  printf("%d %d %d %d %d\n", fa[0] == f, fa[1] == 0, blk(1) == f, blk(2) == 0, blk(3) == f2);
  return 0;
}
