/* Compound literals in the size expressions of parameter declarators
   outside a function (#510): automatic objects, which only a definition's
   entry evaluates, as GCC 14 takes them (it accepts all of these with
   -pedantic-errors); before, typed as file-scope literals, whose
   initialisers must be constant (init.not-constant). */
struct S { int x, y; };
int n0;
void h(int n, int a[(int){n}]);
void h(int n, int a[(int){n + 1}]);
void h2(int n, int (*a)[(int){n}][(struct S){n, 1}.y]);
void h3(int a[(int){n0}]);
int (*hp)(int n, int a[(int){n}]);
typedef void T(int n, int (*a)[(int[]){n, n}[1]]);
T *tp;
int x = sizeof (void (*)(int n, int a[(int){n}]));
_Static_assert(sizeof (void (*)(int n, int (*a)[(int){n}])) == sizeof (void (*)(void)), "pointer");
/* Definitions: the literals are the function's objects, made on entry. */
int g(int n, int (*a)[(int){n}]) { return sizeof *a; }
int g2(int n, int (*a)[(int){n}], int m, int (*b)[(int){m} + (int){n}]) { return sizeof *a + sizeof *b; }
int g3(int n, int a[(int){n}]) { return a[0]; }
int g4(int n, int (*a)[(int (*)[n]){0} == 0 ? n : 1]) { return sizeof *a; }
/* Not evaluated: the bound is n + sizeof (int). */
int g5(int n, int (*a)[n + sizeof ((int){n})]) { return sizeof *a; }
/* A nested prototype's, not evaluated. */
int g6(int n, void (*fp)(int m, int a[(int){m}])) { return fp != 0; }
/* K&R definitions, whose declarations are typed in the function. */
int k(n, a) int n; int (*a)[(int){n}]; { return sizeof *a; }
int k2(a, n) int n; int a[(int){n}]; { return a[0]; }
