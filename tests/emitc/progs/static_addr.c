/* Address constants: into nested arrays, into members, self references, casts. */
#include <stdio.h>
struct node { int a; int b[3]; struct node *self; int *pb; };
static int m[3][4] = { { 1, 2, 3, 4 }, { 5, 6, 7, 8 }, { 9, 10, 11, 12 } };
static int *pm = &m[1][2];
static int (*prow)[4] = &m[2];
static int *pend = *m + 12;
static struct node g = { 1, { 2, 3, 4 }, &g, &g.b[2] };
static char *gc = (char *)&g + 4;
static const char *chars = &"abcdef"[2];
static void *vp = &m;
static unsigned long ul = (unsigned long)&g;
static struct node *arr[2] = { &g, (struct node *)0 };
static int fn(void) { return 3; }
static int (*fns[])(void) = { fn, 0, &fn };
union pun { int *ip; char *cp; };
static union pun pu = { .cp = (char *)&m[0][1] };
int main(void) {
  printf("%d %d %ld %d\n", *pm, (*prow)[3], pend - &m[0][0], g.self->b[1]);
  printf("%d %d %s %d\n", *g.pb, *(int *)gc, chars, vp == (void *)m);
  printf("%d %d %d %d\n", ul == (unsigned long)&g, arr[0]->a, fns[2](), fns[1] == 0);
  printf("%d\n", *(int *)pu.cp);
  return *pm;
}
