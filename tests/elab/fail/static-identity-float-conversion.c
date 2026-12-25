/* expect: init.not-constant ub */
/* A difference of an operand and itself (#638) whose operand converts a
   floating value to an integer, which C does not define out of range
   (6.3.1.4p1; GCC folds it to 0, as if C defined it). */
double d;
int q = (int)d - (int)d;
