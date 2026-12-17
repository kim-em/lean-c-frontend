/* expect-ub: static-array */
/* An array of 2 elements passed for a [static n] parameter with n = 3,
   a variable bound, which the entry sets (C11 6.7.6.3p7). */
static int f(int n, int a[static n]) { return a[0]; }
int main(void) {
  int x[2] = {1, 2};
  return f(3, x);
}
