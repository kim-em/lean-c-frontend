/* expect-floating: free 5:28 */
/* sqrt of a negative number is a NaN. */
int main(void) {
  volatile double x = -1.0;
  double r = __builtin_sqrt(x);
  return r == r;
}
