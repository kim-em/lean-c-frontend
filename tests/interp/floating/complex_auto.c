/* expect-floating: free 5:50 */
/* An automatic initialiser: the constructor is not folded away, so the
   run evaluates the division. */
int main(void) {
  double _Complex z = __builtin_complex(1.0, 0.0 / 0.0);
  return __imag__ z == __imag__ z;
}
