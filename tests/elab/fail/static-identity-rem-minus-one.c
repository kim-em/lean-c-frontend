/* expect: init.not-constant ub */
/* A remainder by -1 of an object's value (#638) is not folded to 0: C does
   not define it where the quotient overflows (6.5.5p6: for g == INT_MIN;
   GCC folds it to 0, as if C defined it). */
int g;
int q = g % -1;
