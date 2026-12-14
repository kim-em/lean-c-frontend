/* Variably modified types (milestone 10): block-scope statics of types
   without a compatible type of known shape (two-dimensional variable length
   arrays, functions returning pointers to them) or whose declarations set
   no bounds of their own; old-style parameters of such types; variable
   length array type names in parameter declarators; and atomic pointer
   arithmetic on pointers to variable length arrays; casts to variably
   modified types in static initialisers. */
int a[2][3][4];

int statics(int n, int m) {
  typedef int A[n];
  static A *p;
  static int (*q)[n][m] = a;
  static int (*(*fp)(void))[n][m];
  static void *r = &q;
  return (p != 0) + (q != 0) + (fp != 0) + (r != 0);
}

int casts(int n) {
  static int (*p)[n] = (int (*)[n])a;
  static int (*q)[2][n] = (int (*)[2][n])a;
  static void *l = (int (*)[n][n])a;
  return (p != 0) + (q != 0) + (l != 0);
}

int knr(n, m, p) int n, m; int (*p)[n][m]; { return (int)sizeof *p; }

int params(int n, int (*a)[sizeof (int[n])], int (*b)[sizeof *(int (*)[n])0]) {
  return (int)(sizeof *a + sizeof *b);
}

void atomics(int n) {
  _Atomic(int (*)[n]) p = 0;
  p++;
  p += 2;
  --p;
  p -= n;
}
