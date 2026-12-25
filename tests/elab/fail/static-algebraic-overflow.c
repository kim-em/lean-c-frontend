/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor is signed arithmetic
   on an object's value, which C does not define where it overflows
   (6.5p5: for g == INT_MAX; GCC folds it to 0, as if C defined it). */
int g;
int q = (g + 1) * 0;
