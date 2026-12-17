/* expect-ub: static-array */
/* A null pointer passed for a [static n] parameter (C11 6.7.6.3p7): the call
   is undefined even though the function never reads the parameter. */
static int f(int a[static 4]) { (void)a; return 0; }
int main(void) { return f(0); }
