/* Variably modified types (milestone 10): block-scope static pointers to
   variable length arrays whose declarations set no bounds (a typedef set
   them), to two-dimensional ones, to functions returning them, and objects
   whose initialisers take their addresses; old-style definitions with
   parameters of such types; variable length array type names in the size
   expressions of parameter declarators (sizeof, a cast, typeof), evaluated
   on entry; and arithmetic on atomic pointers to variable length arrays. */
#include <stdio.h>

int a3[2][3][4];
int arr[24];

int (*row2(void))[2] { return (int (*)[2])arr; }

int statics(int n, int m) {
  typedef int M[n][m];
  static M *q = a3;
  static void *r = &q;
  static void **rr = &r;
  static int (*(*fp)(void))[n];
  typedef int R[m];
  static R *p2;
  static int (*p3)[n][2][m];
  static _Thread_local int (*t)[n][2];
  if (!fp) fp = row2;
  p2 = (R *)arr;
  p3 = (int (*)[n][2][m])arr;
  t = (int (*)[n][2])a3;
  q++;
  int s = (int)((char *)q - (char *)a3);
  s += (*(M **)r == q) + (*rr == r) * 2;
  s += fp()[1][0] * 1000;
  s += (int)sizeof *p2 * 10000 + (int)sizeof *t * 100000 + (int)sizeof *p3 * 1000000;
  p2++;
  s += (int)((char *)p2 - (char *)arr) * 10;
  return s;
}

int knr2(a, n, m) int n, m; int a[][n][m]; { return a[1][0][1] + (int)sizeof *a + (int)sizeof **a * 100; }
int knrfp(n, fp) int n; int (*(*fp)(void))[n]; { return fp()[1][1] + (int)sizeof *fp() * 10; }
int knrpp(n, pp) int n; int (**pp)[n][n]; { return (**pp)[1][1] + (int)sizeof **pp * 10; }

int p1(int n, int (*a)[sizeof (int[n])]) { return (int)sizeof *a; }
int p2(int n, int (*a)[sizeof (int[n++])], int m) { return (int)sizeof *a + n * 100 + m; }
int p3(int n, int (*a)[sizeof *(int (*)[n])0]) { return (int)sizeof *a; }
int p4(int n, int m, int (*a)[sizeof (int[n][3][m])]) { return (int)sizeof *a; }
int p5(int n, int a[n][sizeof (char[n])], int (*q)[sizeof (short[n])]) { return (int)sizeof *a * 100 + (int)sizeof *q; }
int p6(int n, void (*fp)(int (*)[sizeof (int[n])]), int (*b)[n]) { return (int)sizeof *b + (fp != 0); }
int p7(int n, int (*a)[sizeof (__typeof__ (int[n]))]) { return (int)sizeof *a; }

int atomics(int n) {
  int (*_Atomic p)[n] = (int (*)[n])arr;
  p++;
  p += 3;
  --p;
  p -= 1;
  int (*o)[n] = p--;
  int (*o2)[n] = ++p;
  int (*_Atomic qs[2])[n][2] = { 0, (int (*)[n][2])arr };
  qs[1] += 2;
  qs[1]--;
  return (int)(p - (int (*)[n])arr) * 100 + (int)(o - (int (*)[n])arr) * 10 +
    (int)(o2 - (int (*)[n])arr) + (int)((char *)qs[1] - (char *)arr) * 1000;
}

/* Casts to variably modified types in static initialisers: constant, their
   bounds (even with side effects) not evaluated. */
int castsrc[6] = {1, 2, 3, 4, 5, 6};
int static_casts(int n) {
  static int (*p)[n] = (int (*)[n])castsrc;
  static int (*q)[n] = (int (*)[n])&castsrc[2];
  static void *v = (void *)(int (*)[n++])(castsrc + 1);
  static int (*z)[n] = (int (*)[n])0;
  static long l = (long)(int (*)[n])castsrc;
  static int (*r)[2][n] = (int (*)[2][n])castsrc;
  static void *w = (int (*)[n][n])(castsrc + 2);
  return p[1][0] * 1000 + q[0][1] * 100 + (int)((int *)v - castsrc) * 10 + (z == 0) +
         (l == (long)castsrc) * 10000 + n * 100000 + r[0][1][0] * 1000000 + (w == castsrc + 2) * 100000000;
}

int main(void) {
  for (int i = 0; i < 24; i++) { arr[i] = i + 1; ((int *)a3)[i] = 100 + i; }
  int s1 = statics(3, 4);
  int s2 = statics(3, 4);
  printf("statics %d %d\n", s1, s2);
  int (*bp)[2][2] = (int (*)[2][2])a3;
  printf("knr %d %d %d\n", knr2(a3, 3, 4), knrfp(2, row2), knrpp(2, &bp));
  static int buf[1000];
  printf("params %d %d %d %d\n", p1(3, (void *)buf), p2(3, (void *)buf, 7), p3(5, (void *)buf),
         p4(2, 5, (void *)buf));
  printf("params %d %d %d\n", p5(5, (void *)buf, (void *)buf), p6(7, 0, (void *)buf), p7(2, (void *)buf));
  printf("atomics %d\n", atomics(4));
  printf("casts %d %d\n", static_casts(2), static_casts(3));
  return 0;
}
