/* A GNU range in an automatic initialiser, as GCC 14 accepts it (#349): a
   braced list for an array that is constant (constants, the address of
   a static object, string literals, a cast of a compound literal, the
   operand of `sizeof`), one for a structure or a union that is not, an
   expression that brace elision takes to the first scalar (also a
   non-constant one), a compound literal converted inside an expression,
   and an array object. The rejected forms are in
   tests/elab/fail/init-range-array-*.c. */
struct P { int a; int b[2]; };
union U { int a[2]; long l; };
static int sy, sa[4];
int g(void);
int f(int x) {
  int b[2] = { 0, 0 };
  __extension__ int a1[2][2] = { [0 ... 1] = { 1, (int)sizeof x } };
  __extension__ int *a2[2][2] = { [0 ... 1] = { &sy, &sa[2] } };
  __extension__ const char *a3[2][2] = { [0 ... 1] = { "ab", 0 } };
  __extension__ char a4[2][2][3] = { [0 ... 1] = { "ab", "cd" } };
  __extension__ struct P a5[2] = { [0 ... 1] = { x, { g(), x } } };
  __extension__ union U a6[2] = { [0 ... 1] = { { x } } };
  __extension__ int a7[2][2] = { [0 ... 1] = x, [1][1] = g() };
  __extension__ int *a8[2] = { [0 ... 1] = (int[2]){1, 2} + 1 };
  __extension__ int *a9[2] = { [0 ... 1] = b };
  __extension__ int a10[2][2] = { [0 ... 0] = { x } };
  __extension__ int *a11[2] = { [0 ... 1] = (int *)(int[2]){3, 4} };
  return a1[1][1] + *a2[1][0] + a3[1][0][0] + a4[1][1][0] + a5[1].b[0] + a6[1].a[0]
      + a7[1][1] + *a8[1] + *a9[0] + a10[0][0] + *a11[1];
}
