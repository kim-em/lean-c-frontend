/* A GNU range initialiser in a block-scope static object's initialiser
   (#439): a constant, which GCC 14 accepts; the arm of a constant
   conditional that is not taken is never evaluated, so its call is no
   reason to evaluate the value into an automatic temporary, which would
   make the initialiser not constant. */
int f(void);
struct P { int a, b; };
int *g(void) {
  __extension__ static int a[3] = { [0 ... 2] = 1 ? 7 : f() };
  __extension__ static struct P ps[2] = { [0 ... 1] = { 0 ? f() : 2, 1 ? 3 : f() } };
  __extension__ static int b[2][2] = { [0 ... 1] = { [0 ... 1] = 0 ? f() : 9 } };
  (void)ps; (void)b;
  return a;
}
