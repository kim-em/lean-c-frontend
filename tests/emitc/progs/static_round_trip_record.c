/* Static initialisers that convert an address to an integer and back are
   folded to the address's pointer constant, which records the source's
   conversions (#451): the reproducers of the issue, conversions between
   integers on the way, an offset, and kept conditions inside and around
   the round trip. --emit=c prints the folded pointer constants. */
#include <stdio.h>
typedef int (*F)(int);
static int impl(int x) { return x + 1; }
int obj = 7, g = 3, a[4] = { 10, 11, 12, 13 };

static F p = (F)(unsigned long)impl;
static void *q = (void *)(unsigned long)impl;
static F r = (F)(unsigned long)&obj;
static int *s = (int *)((long)a + 4);
static int *t = (int *)(long)(unsigned long)&obj;
static int *u = (int *)(long)(&g ? &g : 0);
static int *v = ((int *)(long)((int *)(long)&g ? &g : 0) ? &g : 0);
static int *w = (int *)(long)&g ? (int *)(long)&a[2] : 0;
static int *x = (int *)((long)&g + 1UL - 1);
static long n = (long)(int *)(long)&g;
static int *arr[2] = { (int *)(unsigned long)&a[3], (int *)((unsigned long)a + 2 * sizeof(int)) };

int main(void) {
  printf("%d %d %d\n", p(1), q == (void *)impl, r == (F)&obj);
  printf("%d %d %d %d %d\n", *s, *t, *u, *v, *w);
  printf("%d %d %d %d\n", *x, n == (long)&g, *arr[0], *arr[1]);
  return 0;
}
