/* expect-floating: forced */
/* A quiet NaN operand of the exact operations (-x, fabs, a same-format
   conversion) and of comparisons: every result is determined. */
int main(void) {
  double n = __builtin_nan("");
  double m = -n;
  double a = __builtin_fabs(m);
  double c = (double)a;
  return (c == c) + (n < 1) + (a < 0);
}
