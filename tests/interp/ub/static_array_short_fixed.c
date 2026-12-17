/* expect-ub: static-array */
/* An array of 3 elements passed for a [static 4] parameter that only reads
   the first (C11 6.7.6.3p7). */
static int f(int a[static 4]) { return a[0]; }
int main(void) {
  int x[3] = {1, 2, 3};
  return f(x);
}
