/* expect: init.not-constant */
/* Pointer arms of the same value whose condition is not known (#631) are
   folded when they are written the same way, as GCC compares them:
   `&a[1]` is not `a + 1` (GCC: not constant). */
int a[4];
extern int w __attribute__((weak));
int *q = &w ? &a[1] : a + 1;
