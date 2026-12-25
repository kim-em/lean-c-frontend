/* expect: init.not-constant */
/* A subscript and a dereference of the same address are not the same
   operand (#638), as GCC compares them (GCC: not constant). */
int a[4];
int q = a[1] - *(a + 1);
