/* expect: profile.machine-constraint at 4:17 */
/* An SSE register (x). */
double f(double x) {
  __asm__ ("" : "+x"(x));
  return x;
}
