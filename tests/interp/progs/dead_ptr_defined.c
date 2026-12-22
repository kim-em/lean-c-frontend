/* Defined uses around objects whose lifetime ends (docs/INTERP.md, Pointers
   to dead objects): none of these uses the value of a pointer to a dead
   object. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct S { int *p; int v; };
struct T { int a[2]; };
typedef union { int *ip; const void *vp; } __attribute__((transparent_union)) TU;
static int take(TU u) { (void)u; return 1; }

static int *dangle(void) { int x = 3; return &x; }
static int *keep_static(void) { static int s = 5; return &s; }
static struct T mk(void) { struct T t = { { 7, 8 } }; return t; }
static int first(int *p) { return p ? *p : -1; }

int main(void) {
  int y = 1, *p = 0;
  /* Reassigned before use. */
  { int x = 2; p = &x; }
  p = &y;
  if (p) printf("reassigned %d\n", *p);
  /* A null pointer. */
  p = 0;
  { int x = 2; (void)x; }
  printf("null %d %d\n", !p, p == 0);
  /* One past the end of a live array. */
  int a[2] = { 4, 5 };
  int *end = a + 2;
  printf("one past %d %d %d\n", end != a, end > a, (int)(end - a));
  /* Static and allocated objects that are still live. */
  int *s = keep_static();
  int *h = malloc(2 * sizeof *h);
  if (!h) return 1;
  h[0] = 6;
  printf("live %d %d %d\n", *s, s != h, h[0]);
  free(h);
  h = 0;
  printf("freed then reset %d\n", h == 0);
  /* A dangling result discarded, or cast to void. */
  dangle();
  (void)dangle();
  (void)(y ? dangle() : 0);
  (void)(y ? dangle() : (const int *)0);
  (void)(dangle(), 0);
  /* &*e is e, neither operator evaluated: discarded, the value is unused. */
  (void)&*dangle();
  /* A union holding a dead pointer, passed whole: its representation. */
  TU tu;
  { int x = 1; tu.ip = &x; }
  printf("union %d\n", take(tu));
  /* A pointer into a temporary, used within its full expression. */
  if (mk().a) printf("temp %d\n", mk().a[1]);
  printf("temp arg %d\n", first(mk().a));
  /* Whole-structure and character copies of a dead pointer's bytes. */
  struct S u, w;
  { int x = 9; u.p = &x; }
  u.v = 10;
  w = u;
  unsigned char bytes[sizeof u.p];
  memcpy(bytes, &u.p, sizeof u.p);
  unsigned char c0 = ((unsigned char *)&w.p)[0];
  printf("copies %d %d\n", w.v, c0 == bytes[0]);
  /* A pointer to a block's object, used before the block ends. */
  for (int i = 0; i < 3; i++) {
    int x = i;
    int *q = &x;
    if (q && *q == i) printf("iter %d\n", *q);
  }
  /* A variable length array, used within its scope. */
  int n = 3;
  {
    int v[n];
    int *vp = v;
    v[2] = 11;
    if (vp != 0 && vp + 3 > vp) printf("vla %d\n", vp[2]);
  }
  /* A pointer to a dead object overwritten through memcpy with a live one. */
  int *z;
  { int x = 1; z = &x; }
  int *live = &y;
  memcpy(&z, &live, sizeof z);
  printf("memcpy over %d\n", *z);
  return 0;
}
