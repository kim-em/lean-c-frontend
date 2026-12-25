/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor divides by 0, which C
   does not define (6.5.5p5; GCC folds it to 0, as if C defined it). */
int g;
int q = (g / 0) * 0;
