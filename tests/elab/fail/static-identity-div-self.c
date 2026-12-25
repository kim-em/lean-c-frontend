/* expect: init.not-constant ub */
/* A quotient of an object's value by itself (#638) is not folded to 1: C
   does not define it where the value is 0 (6.5.5p5; GCC folds it to 1, as
   if C defined it). */
int g;
int q = g / g;
