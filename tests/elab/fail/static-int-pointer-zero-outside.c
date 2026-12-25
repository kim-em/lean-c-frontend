/* expect: init.not-constant ub */
/* Addresses that cancel out (#629) must be known: `a + 5` is outside its
   array (6.5.6p8), so the integer-valued pointer computed from it is not
   folded (GCC folds it to a null pointer, as if C defined it). */
int a[4];
int q = (int *)((long)(a + 5) - (long)(a + 5)) == 0;
