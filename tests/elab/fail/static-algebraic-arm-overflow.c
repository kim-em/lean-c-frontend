/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor is a conditional
   with an arm that overflows (6.5p5), evaluated where g is not 0 (GCC
   folds it to 0, as if C defined it). */
int g;
int q = (g ? 2147483647 + 1 : 5) * 0;
