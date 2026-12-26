/* expect: init.array at 4:23 */
/* Nor from a conditional expression of compound literals (#349). */
int *f(void) {
  static int a[3] = 1 ? (int[3]){1, 2, 3} : (int[3]){4, 5, 6};
  return a;
}
