/* expect: init.not-constant */
/* The difference of the addresses of two objects is not a constant
   (GCC: not computable at load time). */
int x, y;
long g = (unsigned long)&x - (unsigned long)&y;
