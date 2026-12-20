/* needs-gcc: 14 emitc-needs-gcc: 14 */
/* __builtin_constant_p of the truths and comparisons of addresses, as GCC 14
   at -O0 (#382): in a static initialiser, a block-scope static's, at run
   time and as an if's condition. Two declarations sharing an asm label are
   distinct objects: a static initialiser folds their comparison to unequal,
   but __builtin_constant_p does not count it, nor any comparison of two
   objects with static storage. */
#include <stdio.h>

int a __asm__("shared");
extern int b __asm__("shared");
int x, y, arr[4];
struct S { int m, n; } s;
extern int later;
extern int w __attribute__((weak));
void fd(void) {}
void f(void);
void wf(void) __attribute__((weak));
void wfd(void) __attribute__((weak));
void wfd(void) {}
int wi __attribute__((weak)) = 1;

#define CP(e) __builtin_constant_p(e)
/* Before any other comparison of `later` and `b` (GCC's folding of an
   address the unit has not defined depends on what it compared before). */
static int first[] = { CP(&later == 0), CP(&b == 0), CP(f == 0), CP(&w == 0) };
static int fs[] = {
  CP(&a == &b), CP((&a == &b) ? (double)x : 1.0), CP(&x == &y), CP(&x != &y), CP(&x < &y),
  CP(&a == &a), CP(&arr[1] == &arr[2]), CP(&s.m < &s.n), CP(&x == 0), CP(!&x), CP(&a == 0),
  CP(fd == 0), CP((void *)fd == (void *)&x), CP((void *)f == (void *)&x), CP("a" == (char *)&x),
  CP((unsigned long)&x == 0), CP((unsigned long)&a == (unsigned long)&b), CP(&arr[3] - &arr[1]),
  CP(&x == &x ? (double)x : 1.0), CP(&x != &x ? (double)x : 1.0), CP((&x == &y) && x),
  CP((&x == 0) && x), CP((&x != 0) || x), CP(&x), CP(&x + 1 == &y), CP(&arr[4] == &y),
  CP((void *)&w == (void *)wf), CP((void *)wf == (void *)&x), CP(wfd == 0), CP(&wi == 0),
  CP((1 ? &x : &y) == &x), CP((unsigned long)&x > 0), CP("ab" + 1 == "cd" + 1), CP(!&later),
};
/* The static initialisers of #382: the addresses of a and b are unequal. */
static struct T { int n; } st = { &a == &b };
static int x2;
static int *p = &a == &b ? &x2 : &y;
static unsigned long u[] = { (unsigned long)&a == (unsigned long)&b, &a != &b };
int later;

int main(void) {
  int l1 = 0, l2 = 0, la[4] = {0};
  static int bs[] = { CP(&a == &b), CP(&x == &y), CP(&x == &x), CP(&x == 0) };
  int rt[] = {
    CP(&a == &b), CP((&a == &b) ? (double)x : 1.0), CP(&x == &y), CP(&x == &x), CP(&l1 == &l2),
    CP(&l1 == &x), CP(&l1 == 0), CP(&la[4] == &l2), CP(&l1 + 1 == &l2), CP(&l1 < &l2),
    CP(&la[l1] == 0), CP(&la[l1] == &l2), CP(&la[2] - &la[0]), CP(&later == 0), CP(main == 0),
    CP(&la[l1++] == 0), CP(!(la + l2)), CP((la + 1) - 1 == &l2), CP(&bs ? 1 : 2),
  };
  for (unsigned i = 0; i < sizeof first / sizeof *first; i++) printf("%d", first[i]);
  printf("\n");
  for (unsigned i = 0; i < sizeof fs / sizeof *fs; i++) printf("%d", fs[i]);
  printf("\n");
  for (unsigned i = 0; i < sizeof bs / sizeof *bs; i++) printf("%d", bs[i]);
  printf("\n");
  for (unsigned i = 0; i < sizeof rt / sizeof *rt; i++) printf("%d", rt[i]);
  printf("\n");
  if (__builtin_constant_p((&a == &b) ? (double)x : 1.0)) printf("constant\n");
  else printf("not constant\n");
  if (__builtin_constant_p(&l1 == &l2)) printf("constant\n");
  else printf("not constant\n");
  printf("%d %d %d %lu %lu\n", st.n, p == &y, p == &x2, u[0], u[1]);
  return 0;
}

/* f is used (C11 6.9p5) where no reference to it remains: defined for
   the link check (#335). */
void f(void) { }
