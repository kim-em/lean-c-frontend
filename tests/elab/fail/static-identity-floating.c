/* expect: init.not-constant */
/* A difference of a floating operand and itself (#638) is not 0 for every
   value (an infinity or a NaN gives a NaN), which GCC does not fold
   either. */
double d;
int q = d - d;
