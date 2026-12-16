/* Declarations without initialisers reached again (C17 6.8p3, 6.7.9p10),
   each object stored before it is read; and static _Bool objects
   initialised from pointer constants (issues #60, #68). */
#include <stdio.h>
struct P { int a, b; };
int arr[4];
static _Bool b1 = (_Bool)&arr[1], b0 = (int *)0;
struct BB { _Bool f : 1; _Bool g; } bb = { (_Bool)(arr + 2), (void *)0 };
int main(void) {
  int s = 0, n = 0;
again:;
  int x;
  x = n;
  s += x;
  if (++n < 3) goto again;
  for (int i = 0; i < 3; i++) {
    struct P p;
    const int k;
    p.a = i;
    p.b = p.a + 1;
    s += p.a + p.b + (int)sizeof k;
  }
  for (int j;;) { j = 1; s += j; break; }
  int m = 3;
  int (*q)[m];
  int a2[2][3];
  q = a2;
  q[1][2] = 5;
  s += ({ int y; y = 2; y; });
  switch (m) { int z; case 3: z = 4; s += z + q[1][2]; }
  printf("%d %d %d %d %d\n", s, b1, b0, bb.f, bb.g);
  return 0;
}
