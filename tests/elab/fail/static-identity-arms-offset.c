/* expect: init.not-constant */
/* Pointer arms of a conditional whose condition is not known (#638) are
   folded only when they are the same after GCC's folds: an element and an
   element plus an offset are not, though their values are (GCC: not
   constant). */
int g, a[4];
int *q = g ? &a[1] : &a[0] + 1;
