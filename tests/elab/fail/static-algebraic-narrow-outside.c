/* expect: init.not-constant ub */
/* An address converted to a narrower integer (#631) must be computed as C
   defines it: `a + 5` is outside its array (6.5.6p8; GCC folds the product
   to 0, as if C defined it). */
int a[4];
long q = (int)(long)(a + 5) * 0;
