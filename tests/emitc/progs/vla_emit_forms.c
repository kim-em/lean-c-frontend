/* Variably modified forms --emit=c prints faithfully (PR #55 review): a
   comma in a parameter bound that is not a `sizeof`; evaluated `typeof`
   operands in parameter bounds; K&R parameters read by later bounds;
   lifted statics that refer to several block statics; integer-to-pointer
   casts and `_Atomic` pointers among lifted statics; and casts to
   variably modified types in file-scope static initialisers. */
#include <stdio.h>

int fa[10][10];
int fn = 3;
void *fp = (int (*)[fn])fa;
int (*fq)[] = (int (*)[fn])fa;
void *fr = (int (*)[fn][fn])fa;

/* A comma bound with the value 3 (not `sizeof (n++)`), and a `sizeof`. */
int comma(int n, int (*a)[((void)n++, 3)]) { return n * 100 + (int)sizeof *a; }
int sz(int n, int (*a)[n], int (*b)[sizeof(a[n++])]) { return n * 100 + (int)sizeof *b; }

/* `typeof` operands evaluated in parameter bounds. */
int ty1(int n, void *p, int (*b)[sizeof (__typeof__ (*(int (*)[n++])p))]) {
  return n * 1000 + (int)sizeof *b;
}
int ty2(int n, void *p, int (*b)[sizeof (__typeof__ (*(int (*)[n++][2])p)[3])]) {
  return n * 1000 + (int)sizeof *b;
}

/* A K&R parameter that a later parameter's bound reads. */
int knr(n, a, b) int n; int (*a)[n][n]; int (*b)[(a != 0) + 1]; {
  return (int)sizeof *a * 10 + (int)sizeof *b;
}

/* The same with a prototype: a null pointer constant compared with a
   parameter of variably modified type in a later declarator (#216). */
int pknr(int n, int (*a)[n][n], int (*b)[(a != 0) + 1]) {
  return (int)sizeof *a * 10 + (int)sizeof *b;
}

/* Statics referring to two block statics, and to one that refers to them. */
int both(int n, int m) {
  static int (*p)[n][m];
  static int (*q)[m][n];
  static void *pq[] = { &p, &q };
  static void **second = &pq[1];
  return (pq[0] == &p) + (*second == &q);
}

/* Integer-to-pointer casts, and `_Atomic` pointers. */
int ints(int n, int m) {
  static int (*q)[n][m] = (int (*)[n][m])16;
  static int (*r)[n] = (int (*)[n])32;
  static int (*z)[n][m] = (int (*)[n][m])0;
  static int (*_Atomic ap)[n][m];
  static int (*_Atomic ar)[n] = (int (*)[n])fa;
  if (!ap) ap = (int (*)[n][m])fa;
  return (int)(long)q + (int)(long)r + (z == 0) + (int)sizeof **ap + (ar == (void *)fa);
}

int main(void) {
  int x[3];
  int y[5][5];
  int z[40];
  int w[3][5];
  printf("comma %d %d\n", comma(5, &x), sz(5, y, &z));
  printf("typeof %d %d\n", ty1(2, w, &z), ty2(2, w, &z));
  int k[2][2], kb[2];
  printf("knr %d %d\n", knr(2, &k, &kb), pknr(2, &k, &kb));
  printf("statics %d %d\n", both(2, 3), ints(2, 3));
  printf("file %d %d %d\n", fp == fa, fq == (void *)fa, fr == fa);
  return 0;
}
