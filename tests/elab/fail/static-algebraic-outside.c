/* expect: init.not-constant ub */
/* A conditional whose condition is not known (#631) between arms of the
   same value, whose condition reads outside its array, which C does not
   define (6.5.6p8; GCC folds it to 1, as if C defined it). */
int a[4];
long q = a[5] ? 1 : 1;
