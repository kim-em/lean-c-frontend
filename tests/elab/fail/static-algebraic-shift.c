/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor shifts by more than
   the width, which C does not define (6.5.7p3; GCC folds it to 0, as if C
   defined it). */
int g;
int q = (g << 40) * 0;
