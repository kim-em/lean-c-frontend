/* expect: init.not-constant */
/* Only an integer product with a factor 0 is 0 whatever the other factor
   (#631): a floating one depends on it (an infinity or a NaN times 0 is a
   NaN, and the sign of a zero), which GCC does not fold either. */
double d;
double q = d * 0;
