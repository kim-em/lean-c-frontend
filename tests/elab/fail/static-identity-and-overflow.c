/* expect: init.not-constant ub */
/* A left operand of && that does not decide it, with a right one that
   does (#638), whose evaluation C does not define where it overflows
   (6.5p5: for g == INT_MAX; GCC folds it to 0, as if C defined it). */
int g;
int q = (g + 1) && 0;
