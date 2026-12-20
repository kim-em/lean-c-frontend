/* lean-cfront: -std=gnu23 */ /* gcc-since: 13 */
/* A GNU range initialiser of a block-scope constexpr object (#439): a
   constant, evaluated at translation time, so the arm of a constant
   conditional that is not taken, which GCC 14 accepts in an arithmetic
   constant expression of a floating type, needs no automatic temporary. */
int f(void);
double g(void) {
  __extension__ constexpr double d[2] = { [0 ... 1] = 1 ? 2.0 : f() };
  return d[1];
}
