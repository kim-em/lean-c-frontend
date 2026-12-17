/* expect-ub: static-array */
/* A [static] outer bound whose size computes an earlier parameter's bound
   from its type keeps its own minimum (C11 6.7.6.3p7): here 3 elements,
   and the argument has 1. */
int f(int n, int (*p)[n], int q[static sizeof *p / sizeof (*p)[0]]) { return n; }
int main(void) { int a[3], b[1]; return f(3, &a, b) - 3; }
