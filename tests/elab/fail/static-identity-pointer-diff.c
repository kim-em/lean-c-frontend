/* expect: init.not-constant ub */
/* A difference of a pointer object's value and itself (#638) is not
   folded to 0: C defines it only for a pointer into an array object
   (6.5.6p9), which a null pointer is not (GCC folds it to 0, as if C
   defined it). */
int *p;
long q = p - p;
