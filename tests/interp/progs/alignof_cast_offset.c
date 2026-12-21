/* GNU __alignof__ of an indirection through conversions over a pointer
   addition whose pointer is itself converted (#462): GCC 14 moves each
   conversion over the addition into it, onto the pointer the conversions
   below convert, until one converts to that pointer's type, where the
   addition becomes one to it: `*(char *)(long *)((char *)p + 8)` is 8
   for `long *p`, through other conversions too, whatever the offset;
   otherwise the addition has the type of the topmost conversion
   (`*(char *)(int *)((char *)p + 8)` is 1). The type must be the same for
   GCC, typedef names and qualifiers included (`(LP)` is `long *` for
   `typedef long *LP`, `(L *)` is not, and `long *restrict rp` is not a
   `long *`, whose value GCC converts, so that `*(char *)(rp + 1)` is 1). An
   array `a` decayed is `&a` converted (`(long (*)[4])((char *)a + 8)` is
   8), the address of a subscript of a pointer is the pointer stepped
   (`*(char *)(int *)&((char *)p)[0]` is 8), and conversions above a comma
   expression without side effects go onto its right operand
   (`*(char *)(long *)(0, (char *)p + 8)` is 8). Also offsets that are
   comma expressions, an addition of 0 under a conversion, and additions to
   an assignment (`*(char *)(long *)((char *)(p = q) + 8)` is 8). The
   operands are not evaluated. */
#include <stdio.h>
typedef long L;
typedef long *LP;
typedef long A16 __attribute__((aligned(16)));
long x, a[4], a2[3][2], *p = a, **pp = &p, (*pa)[2];
L *pL;
const long *cpl;
short *sp;
int *ip;
char *cp;
_Alignas(32) long w32;
A16 *p16;
long double *ld;
void *vp;
long *restrict rp;
struct S { long m; long *q; long arr[2]; } s, *ps = &s;
int i = 3;
long *f(void) { return p; }
#define P(e) printf("%-52s %zu\n", #e, __alignof__(e))
void body(long *restrict r, long arr[], long *const cr) {
  long *ploc = p;
  long al[3];
  (void)r; (void)arr; (void)cr; (void)ploc; (void)al;
  P(*(char *)(long *)((char *)p + 8));
  P(*(char *)(long *)((char *)p + 1));
  P(*(char *)(long *)((char *)p + 0));
  P(*(char *)(long *)((char *)p + i));
  P(*(char *)(long *)((char *)p + -8));
  P(*(char *)(long *)((char *)p - 8));
  P(*(char *)(long *)((char *)p + 16));
  P(*(char *)(int *)((char *)p + 8));
  P(*(char *)(short *)((char *)p + 8));
  P(*(char *)(char *)((char *)p + 8));
  P(*(char *)(long *)((short *)p + 1));
  P(*(char *)(int *)((short *)p + 1));
  P(*(char *)(int *)((char *)ip + 4));
  P(*(char *)(short *)((char *)sp + 2));
  P(*(char *)(long *)((char *)ip + 4));
  P(*(char *)(long *)((char *)cp + 8));
  P(*(short *)(long *)((char *)p + 1));
  P(*(int *)(long *)((char *)p + 8));
  P(*(short *)(int *)((char *)p + 8));
  P(*(long *)(int *)((char *)p + 8));
  P(*(char *)(short *)(long *)((char *)p + 8));
  P(*(char *)(long *)(short *)((char *)p + 8));
  P(*(char *)(int *)(short *)((char *)p + 8));
  P(*(char *)(long *)(int *)(short *)((char *)p + 8));
  P(*(char *)(char *)(char *)(long *)((char *)p + 8));
  P(*(char *)(long *)(void *)((char *)p + 8));
  P(*(char *)(void *)(long *)((char *)p + i));
  P(*(char *)(long *)(long)((char *)p + 8));
  P(*(char *)(long *)(unsigned long)((char *)p + 8));
  P(*(char *)(long *)(int)(long)((char *)p + 8));
  P(*(char *)(const long *)((char *)p + 8));
  P(*(char *)(const long *)((char *)cpl + 8));
  P(*(char *)(long *)((char *)cpl + 8));
  P(*(char *)(long *)((const char *)p + 8));
  P(*(char *)(volatile long *)((char *)p + 8));
  P(*(char *)(LP)((char *)p + 8));
  P(*(char *)(L *)((char *)p + 8));
  P(*(char *)(long *)((char *)pL + 8));
  P(*(char *)(long *)((char *)rp + 8));
  P(*(char *)(rp + 1));
  P(*(char *)&rp[1]);
  P(*(char *)(long *)((char *)&x + 8));
  P(*(char *)(long *)((char *)&w32 + 8));
  P(*(char *)(long *)((char *)ps->q + 8));
  P(*(char *)(long *)((char *)&ps->m + 8));
  P(*(char *)(long *)((char *)f() + 8));
  P(*(char *)(long *)((char *)pp[0] + 8));
  P(*(char *)(long *)((char *)a + 8));
  P(*(char *)(long (*)[4])((char *)a + 8));
  P(*(char *)(long (*)[4])(a + 1));
  P(*(char *)(long (*)[2])((char *)a2 + 8));
  P(*(char *)(long (*)[3][2])((char *)a2 + 8));
  P(*(char *)(long (*)[2])((char *)pa + 8));
  P(*(char *)(long (*)[2])(*pa + 1));
  P(*(char *)(long *)(*pa + 1));
  P(*(char *)(long *)((char *)s.arr + 8));
  P(*(char *)(long *)((char *)ld + 8));
  P(*(char *)(long double *)((char *)ld + 8));
  P(*(char *)(A16 *)((char *)p16 + 0));
  P(*(char *)(long *)((char *)vp + 8));
  P(*(char *)(long *)&((char *)p)[8]);
  P(*(char *)(int *)&((char *)p)[0]);
  P(*(char *)(int *)&((char *)p)[8]);
  P(*(short *)&((char *)p)[0]);
  P(*(short *)&((char *)p)[1]);
  P(*&((char *)p)[0]);
  P(*&((short *)p)[0]);
  P(*(char *)(long *)&((short *)p)[1]);
  P(*(char *)(int *)&((char *)a)[0]);
  P(*(char *)(long (*)[4])&((char *)a)[8]);
  P(*(int *)(&((long *)(a))[1]));
  P(*(char *)(long *)(0, (char *)p + 8));
  P(*(char *)(long *)(0, (char *)p));
  P(*(char *)(int *)(0, (char *)p + 8));
  P(*(char *)(0, (short *)p + 4));
  P(*(char *)(long *)(0, (short *)p + 4));
  P(*(char *)(0, &p[1]));
  P(*(char *)(0, &((char *)p)[8]));
  P(*(char *)(0, &((char *)p)[0]));
  P(*(char *)(long *)(0, &((char *)p)[0]));
  P(*(char *)(0, (char *)(p + 1) + 1));
  P(*(char *)(long *)((char *)p + (i++, 8)));
  P(*(char *)(long *)((char *)(f(), p) + 8));
  P(*(char *)((long *)((char *)p + 8) - 1));
  P(*(char *)((long *)((char *)p + 0) + 1));
  P(*((short *)p + 4));
  P(*((char *)(p + 1) + 1));
  P(*(char *)((char *)(p + 0) + 1));
  P(*(char *)(long *)((char *)(p + 0) + 1));
  P(*(char *)(long *)((char *)(pa + 0) + 8));
  P(*(char *)(long (*)[2])((char *)(pa + 0) + 8));
  P(*(char *)(&x + (i, 0)));
  P(*(char *)(a + (i, 1)));
  P(*(char *)(p + (i, 1)));
  P(((char *)(long *)((char *)p + 1))[1]);
  P(*(char *)(long *)((char *)p + i + i));
  P(*(char *)(long *)((char *)p + (i & 0)));
  P(*(char *)(long *)((char *)p + i * 0));
  P(*(char *)(long *)((char *)arr + 8));
  P(*(char *)(long *)((char *)r + 8));
  P(*(char *)(long *)((char *)cr + 8));
  P(*(char *)(long *)((char *)ploc + 8));
  P(*(char *)(long *)((char *)al + 8));
  P(*(char *)(long (*)[3])((char *)al + 8));
  P((&((0, &p[1]))[i])[-8]);
  P(((char *)&((0, &p[1]))[1])[-8]);
  P((&((char *)(0, &x))[1])[1]);
  P((&((char *)(0, (char *)p + 8))[i])[1]);
  P(*(char *)(long *)((char *)(p = *pp) + 8));
  P(*(char *)(int *)((char *)(p = *pp) + 8));
  P(*(char *)(long *)((char *)(p += 1) + i));
  P(*(char *)(long *)((short *)(p++) + i));
  P(*(char *)((p = &x) + 1 - 1));
  P(*(char *)((char *)((char *)(p = a) + 1) - 1));
}
int main(void) {
  body(0, 0, 0);
  return 0;
}
