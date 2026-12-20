/* expect-ub: dead-object */
/* A compound literal in a statement expression is an object of the
   statement expression's block (C11 6.5.2.5p5), so the pointer
   `({ (int[]){5, 6}; })` decays to dies with it (#392). */
#include <stdio.h>
int main(void) { int *p = ({ (int[]){5, 6}; }); printf("%d\n", p[1]); return 0; }
