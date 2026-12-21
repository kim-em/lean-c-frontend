/* The integer constant expressions whose values the AST holds folded are
   kept as written in the typed source tree, with their spans, beside the
   folded values (`constExprs`, #487): enumerator values, array bounds (a
   typedef's, a parameter's, an old-style parameter's, a type name's),
   bit-field widths, `_Alignas`, the `aligned` attribute, `_Static_assert`
   and `case` labels, in source order, at file scope and in bodies. */
enum { N = sizeof(1 + 2) }; int a[sizeof(3 + 4)];
typedef int T[2 + 1];
T x;
struct S { int f : 1 + 2; unsigned : 0; _Alignas(2 * 4) int g; _Static_assert(sizeof(int) == 4, "i"); };
int f(int p[sizeof(char[3])]) { return p[0]; }
int g(q) int q[4]; { return q[0]; }
_Static_assert(1, "x");
int h(int n) {
  enum E { A = 5, B, C = A + 1 };
  struct L { long q : sizeof(short) * 4; } l = { 1 };
  _Static_assert(sizeof l == 8, "l");
  int arr[3 * 2] __attribute__((aligned(2 * 8)));
  int k = _Generic(1, int: 0, default: sizeof(int[5])) + __builtin_constant_p(sizeof(int[7]));
  int *p = (int[3]){1, 2, 3};
  switch (n) { case 1 + 1: return 2; case 3 ... 4 + 1: return 3; default: break; }
  return k + p[0] + arr[0] + (int)l.q + C + (int)sizeof(int[n][2]) + B;
}
