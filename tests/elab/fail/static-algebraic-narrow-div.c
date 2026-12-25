/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor divides an address
   converted to int by -1, which C does not define where the low bits of
   the address are INT_MIN (6.5.5p6; GCC folds it to 0, as if C defined
   it). */
int g;
int q = ((int)(long)&g / -1) * 0;
