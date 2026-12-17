/* expect-ub: static-array */
/* Fewer rows from the pointer than a [static n] parameter of variable
   length array rows requires (C11 6.7.6.3p7): 3 ints from y[1], where 2
   rows of 2 need 4. The rows' size is known once the entry has set n. */
static int f(int n, int a[static 2][n]) { return a[0][0]; }
int main(void) {
  int y[4] = {1, 2, 3, 4};
  return f(2, (int (*)[2])&y[1]);
}
