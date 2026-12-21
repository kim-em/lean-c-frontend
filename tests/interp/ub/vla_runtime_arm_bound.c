/* expect-ub: indeterminate-read */
/* sizeof of an indirection through a conditional whose condition is not
   constant, and whose type has the bound of an arm it does not evaluate:
   nothing sets the bound (GCC 14 reads an unset size, 24 at -O0 and 16 at
   -O2, as a black box; the constant condition is refused,
   unsupported.vla-dead-arm; #400). */
int k;
int main(void) { int n = 3; unsigned long s = sizeof *(k ? (int (*)[++n])0 : 0); return (int)s + n; }
