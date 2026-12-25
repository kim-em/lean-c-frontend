/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor reads through a
   pointer whose value is not known, which C does not define where it does
   not point to an object (6.5.3.2p4; GCC folds it to 0, as if C defined
   it). */
int g;
int *p = &g;
int q = *p * 0;
