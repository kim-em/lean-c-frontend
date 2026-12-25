/* expect: init.not-constant ub */
/* x == x (#638) of an operand whose evaluation C does not define where it
   overflows (6.5p5: for g == INT_MAX; GCC folds it to 1, as if C defined
   it). */
int g;
int q = (g + 1) == (g + 1);
