/* expect-ub: division-by-zero */
/* `sizeof *p / sizeof (*p)[0]` for elements of size 0 (a GNU zero-length
   array) divides by zero when the parameter's size is evaluated on entry,
   even though it has the form of an earlier parameter's dimension. */
int f(int n, int (*p)[n][0], int q[sizeof *p / sizeof (*p)[0]]) { return n; }
int main(void) { int a[3][0]; return f(3, &a, 0) - 3; }
