/* expect: init.not-constant ub */
/* A difference of an operand and itself (#638) whose operand reads one
   element past the end of an array, which C does not define (6.5.6p8;
   GCC folds it to 0, as if C defined it). */
int a[4];
int q = a[4] - a[4];
